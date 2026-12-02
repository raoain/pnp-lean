import Select

/-!
第四页（对手下界）。用查询记录约束候选路径，刻画何时无法唯一确定真实路径。
-/

namespace Pnp

open Branch

/-- 一个"世界"＝一条真实的路 -/
abbrev World := List Branch

/-- 读取真实路径的第 i 位。下标越界时返回 none。 -/
def answer (w : World) (i : Nat) : Option Branch := at? w i

/-- 已问过的位：位置 → 答案 -/
abbrev Seen := List (Nat × Branch)

def seenGet (s : Seen) (i : Nat) : Option Branch :=
  (s.find? (fun p => p.1 == i)).map (fun p => p.2)

/-- 候选路径在已查位置上的值须与记录一致。 -/
def Consistent (w : World) (s : Seen) : Prop :=
  ∀ i a, seenGet s i = some a → at? w i = some a

/-- 根据已有记录选择下一查询位置。none 表示停止查询。 -/
abbrev Strategy := Seen → Option Nat

private theorem seenGet_append_one (s : Seen) (i j : Nat) (a : Branch) :
    seenGet (s ++ [(i, a)]) j =
      match seenGet s j with
      | some b => some b
      | none => if i = j then some a else none := by
  unfold seenGet
  rw [List.find?_append]
  cases s.find? (fun p => p.1 == j) with
  | none =>
    by_cases hij : i = j
    · simp [List.find?, hij]
    · have hTest : (i == j) = false :=
        Bool.eq_false_iff.mpr (fun h => hij (by simpa using h))
      simp [List.find?, hTest, hij]
  | some p => simp

/-- 没有查询记录时，每条路径都与记录相容。 -/
theorem consistent_nil (w : World) : Consistent w [] := by
  simp [Consistent, seenGet]

/-- 新回答与已有记录相容时，从旧候选中保留符合新回答的路径。 -/
theorem consistent_append_answer (w : World) (s : Seen) (i : Nat) (a : Branch)
    (hCompatible : seenGet s i = none ∨ seenGet s i = some a) :
    Consistent w (s ++ [(i, a)]) ↔ Consistent w s ∧ answer w i = some a := by
  have hAdded : seenGet (s ++ [(i, a)]) i = some a := by
    rcases hCompatible with hNone | hSame
    · simp [seenGet_append_one, hNone]
    · simp [seenGet_append_one, hSame]
  constructor
  · intro h
    refine ⟨?_, h i a hAdded⟩
    intro j b hSeen
    exact h j b (by simp [seenGet_append_one, hSeen])
  · rintro ⟨hOld, hNew⟩ j b hSeen
    by_cases hji : j = i
    · subst j
      rw [hAdded] at hSeen
      cases hSeen
      exact hNew
    · have hOther : seenGet (s ++ [(i, a)]) j = seenGet s j := by
        rw [seenGet_append_one]
        cases seenGet s j <;> simp [Ne.symm hji]
      exact hOld j b (hOther.symm.trans hSeen)

private theorem exists_unseen (n : Nat) (s : Seen) (hshort : s.length < n) :
    ∃ i, i < n ∧ seenGet s i = none := by
  by_cases hMissing : ∃ i, i < n ∧ i ∉ s.map Prod.fst
  · obtain ⟨i, hi, hNotMem⟩ := hMissing
    have hFind : s.find? (fun p => p.1 == i) = none := by
      apply List.find?_eq_none.mpr
      intro p hp hEq
      have hPosition : p.1 = i := by simpa using hEq
      exact hNotMem (hPosition ▸ List.mem_map_of_mem hp)
    exact ⟨i, hi, by simp [seenGet, hFind]⟩
  · exfalso
    have hSubset : List.range n ⊆ s.map Prod.fst := by
      intro i hi
      by_cases hMem : i ∈ s.map Prod.fst
      · exact hMem
      · exact (hMissing ⟨i, List.mem_range.mp hi, hMem⟩).elim
    have hLength : n ≤ s.length := by
      simpa only [List.length_range, List.length_map] using
        List.nodup_range.length_le_of_subset hSubset
    exact (Nat.not_le_of_gt hshort) hLength

private theorem at?_eq_getElem? (w : World) (i : Nat) : at? w i = w[i]? := by
  induction w generalizing i with
  | nil => simp [at?]
  | cons b tail ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [at?] using ih i

private def flipBranch : Branch → Branch
  | left => right
  | right => left

private theorem ne_flipBranch (b : Branch) : b ≠ flipBranch b := by
  cases b <;> decide

/-- 若至少有一条长度为 n 的路径符合记录，而查询次数少于 n，
    就能翻转其中一个未查位，得到第二条同样符合记录的路径。 -/
theorem adversary_needs_all_bits
    (n : Nat) (s : Seen) (hshort : s.length < n)
    (hvalid : ∃ w : World, w.length = n ∧ Consistent w s) :
    ∃ w w' : World, w.length = n ∧ w'.length = n ∧ w ≠ w' ∧
      Consistent w s ∧ Consistent w' s := by
  obtain ⟨w, hLength, hConsistent⟩ := hvalid
  obtain ⟨i, hi, hUnseen⟩ := exists_unseen n s hshort
  have hIndex : i < w.length := by simpa only [hLength] using hi
  let b := w[i]'hIndex
  let w' := w.set i (flipBranch b)
  refine ⟨w, w', hLength, by simpa [w'] using hLength, ?_, hConsistent, ?_⟩
  · intro hEqual
    have hBefore : at? w i = some b := by
      rw [at?_eq_getElem?]
      exact getElem?_pos w i hIndex
    have hAfter : at? w' i = some (flipBranch b) := by
      rw [at?_eq_getElem?]
      exact List.getElem?_set_self hIndex
    rw [← hEqual, hBefore] at hAfter
    exact ne_flipBranch b (Option.some.inj hAfter)
  · intro j a hSeen
    have hDifferent : i ≠ j := by
      intro hEqual
      subst j
      simp [hUnseen] at hSeen
    simpa only [at?_eq_getElem?, w', List.getElem?_set_ne hDifferent] using
      hConsistent j a hSeen

end Pnp
