import Std

/- 只讨论可辨识性。候选固定，回答确定，询问不会消耗或改变被测对象。
   如有状态变化，可把一次问题改为从同一初态开始的一整套可复现实验。 -/
namespace Questions

variable {H Q Y : Type}

def Agree (observe : H → Q → Y) (a b : H) : Prop :=
  ∀ q, observe a q = observe b q

-- 每步可按已收到的全部记录选择下一问，也可随时停。
def run (observe : H → Q → Y) (ask : List (Q × Y) → Option Q)
    (h : H) (past : List (Q × Y)) : Nat → List (Q × Y)
  | 0 => past
  | n+1 => match ask past with
    | none => past
    | some q => run observe ask h (past ++ [(q, observe h q)]) n

theorem adaptive_iff (observe : H → Q → Y) (a b : H) :
    Agree observe a b ↔
    ∀ ask n, run observe ask a [] n = run observe ask b [] n := by
  constructor
  · intro same ask n
    suffices ∀ past, run observe ask a past n = run observe ask b past n from this []
    induction n with
    | zero => intro past; rfl
    | succ n ih =>
      intro past
      cases e : ask past with
      | none => simp [run,e]
      | some q => simp only [run,e,same q]; apply ih
  · intro same q
    have e := same (fun _ => some q) 1
    simpa [run] using e

-- 原有证据相同，若实际所求不同，就没有一个仅看记录的判定器能对两者全对。
theorem no_decider {D : Type} (observe : H → Q → Y) (a b : H)
    (same : Agree observe a b) (goal : H → D) (diff : goal a ≠ goal b)
    (ask : List (Q × Y) → Option Q) (n : Nat) (judge : List (Q × Y) → D) :
    ¬ (judge (run observe ask a [] n) = goal a ∧
       judge (run observe ask b [] n) = goal b) := by
  rintro ⟨ha,hb⟩
  apply diff
  rw [← ha, ← hb, (adaptive_iff _ _ _).mp same ask n]

-- 多开放一类观测，恰好把原先等价的候选再按新回答细分。
theorem refine_iff {R Z : Type} (old : H → Q → Y) (extra : H → R → Z) (a b : H) :
    Agree (fun h (q : Sum Q R) => Sum.elim
       (fun u => Sum.inl (old h u)) (fun v => Sum.inr (extra h v)) q) a b ↔
       Agree old a b ∧ Agree extra a b := by
  constructor
  · intro same
    exact ⟨fun u => Sum.inl.inj (same (.inl u)), fun v => Sum.inr.inj (same (.inr v))⟩
  · rintro ⟨ho,he⟩ (u|v)
    · exact congrArg Sum.inl (ho u)
    · exact congrArg Sum.inr (he v)

-- 符号表生物进项的受限情形，效率为一，另两路合并为固定上限 h。
def income (k h : Nat) (s : Fin (k+1)) : Nat := min h s.val

theorem ceiling (k a b : Nat) :
    Agree (income k) a b ↔ min a k = min b k := by
  constructor
  · intro h
    exact h ⟨k, by omega⟩
  · intro h s
    unfold income
    omega

theorem new_question :
    (∀ ask n, run (income 2) ask 2 [] n = run (income 2) ask 3 [] n) ∧
    income 3 2 ⟨3,by decide⟩ = 2 ∧ income 3 3 ⟨3,by decide⟩ = 3 := by
  constructor
  · exact (adaptive_iff _ _ _).mp ((ceiling 2 2 3).mpr rfl)
  · decide

-- 只动外部供给时，输运与转化的身份仍然不可辨。
theorem swapped_limits (t m s : Nat) :
    min (min t m) s = min (min m t) s := by omega

-- 换成能单独改变输运的实验，两条分支同看供给 3，转化仍分别为 3 与 2。
theorem intervene :
    min (min 3 3) 3 = (3 : Nat) ∧ min (min 3 2) 3 = (2 : Nat) := by decide

end Questions
