import CommonTree
import Era
import Origin
import OriginBoundary

/- 这些命题核对研究中用过的推理步骤。史料定位另外核验。
   不把一次运行、选择的收益或记忆读回直接等同于意识。 -/
namespace Retrace
open AIOrigin
variable {M I X A C S E Q H Y : Type}

-- 10 月：固定读数、当拍规则和下一问，只改变回执。
def reply (l : Loop C M X I A E) (s : State C M X) (a : A)
    (x : X) (j : I) (e : E) :=
  l.judge (l.revise s) (l.write s.memory a e) x j

-- 回执对下次行动有区分力，必经不同的记忆写回。反向不保证。
theorem different_write (l : Loop C M X I A E) (s : State C M X)
    (a : A) (x : X) (j : I) (e f : E)
    (h : reply l s a x j e ≠ reply l s a x j f) :
    l.write s.memory a e ≠ l.write s.memory a f := by
  intro same
  apply h
  unfold reply
  rw [same]

def passive : Loop Unit Bool Unit (Option Bool) Bool Bool :=
  { receiptLoop with judge := fun _ _ _ _ => false }

theorem logs_not_choices :
    passive.write false false true ≠ passive.write false false false ∧
    reply passive start false () none true = reply passive start false () none false ∧
    reply receiptLoop start false () none true ≠ reply receiptLoop start false () none false := by
  decide

-- 11 月：规则读取前态。本拍写入的回执能在下一次规则更新中出现。
-- 冻结其余分量，可以查明一次差异究竟归于当下记忆还是后来修订的规则。
def delayed : Loop Bool Bool Unit Bool Bool Bool where
  judge := fun c _ _ _ => c
  execute := fun _ _ i => some (i,())
  write := fun _ _ e => e
  revise := fun s => s.memory

def seed : State Bool Bool Unit := ⟨false,false,()⟩
def afterTwo (b : Bool) := (turn delayed seed b).bind fun s => turn delayed s false

theorem delayed_effect (b : Bool) :
    (turn delayed seed b).map State.rule = some false ∧
    (afterTwo b).map State.memory = some false ∧
    (afterTwo b).map (fun s => delayed.judge s.rule s.memory s.reading false) = some b := by
  exact ⟨rfl,rfl,rfl⟩

-- 换路继续的后果按实际共同起点、同一观察范围计算，允许有些情形无解。
-- 固定动作在每个状态都通过，蕴含能依读数选择。反向取决于是否有共同动作。
def uniform (ok : S → A → Prop) := ∃ a, ∀ s, ok s a

theorem fixed_suffices (see : S → X) (ok : S → A → Prop)
    (h : uniform ok) : Adequate see ok := by
  obtain ⟨a,ha⟩ := h
  exact ⟨fun _ => a,ha⟩

theorem no_common_action (ok : S → A → Prop) :
    ¬uniform ok ↔ ∀ a, ∃ s, ¬ ok s a := by
  simp [uniform]

-- 仅观察一个常量与固定策略在“所有情形过关”这一问题上等价，含空域时需有动作。
theorem blind_iff [Nonempty A] (ok : S → A → Prop) :
    Adequate (fun _ : S => ()) ok ↔ uniform ok := by
  constructor
  · intro h
    by_cases hs : Nonempty S
    · obtain ⟨s⟩ := hs
      obtain ⟨a,ha⟩ := (sufficient_observation _ _).mp h ⟨(),s,rfl⟩
      exact ⟨a,fun t => ha t rfl⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,fun s => (hs ⟨s⟩).elim⟩
  · exact fixed_suffices _ _

theorem choice_needed : ¬ uniform (fun s (a : Bool) => s = a) ∧
    Adequate (fun s : Bool => s) (fun s (a : Bool) => s = a) :=
  ⟨fun h => receipt_required.1 (fixed_suffices _ _ h),receipt_required.2⟩

-- 用净额比较「看见情形后选」与「先固定一个动作」。两情形各一次，费用已扣。
-- 相等表示至少有一个动作在两种处境下都不差；严格获益恰在排序严格翻转。
def extra (a b c d : Rat) := max a b + max c d - max (a+c) (b+d)

theorem choice_gain (a b c d : Rat) :
    0 < extra a b c d ↔ (a > b ∧ c < d) ∨ (a < b ∧ c > d) := by
  unfold extra
  have mx (x y : Rat) : max x y = if x ≤ y then y else x := by grind
  simp only [mx]
  split <;> split <;> split <;> grind

theorem decision_cost (a b c d k : Rat) :
    max (a+c) (b+d) < max a b + max c d - k ↔ k < extra a b c d := by
  unfold extra
  grind

-- 允许分支附加条件。只有在给定案例上都必要，才可上提为共同条件。
def shared (seen : S → Prop) (condition : S → Prop) := ∀ s, seen s → condition s

theorem demote (seen keep split : S → Prop) (k : shared seen keep)
    (s : S) (occurs : seen s) (alone : ¬split s) :
    ¬ shared seen (fun t => keep t ∧ split t) ∧
    shared (fun t => seen t ∧ split t) (fun t => keep t ∧ split t) := by
  exact ⟨fun h => alone (h s occurs).2,fun t h => ⟨k t h.1,h.2⟩⟩

-- 12 月：给定旧题集和扩展后的题集。旧压缩是否仍能保住每一道新题？
def retains (save : H → S) (ask : H → Q → Y) (scope : Q → Prop) :=
  ∀ h k, save h = save k → ∀ q, scope q → ask h q = ask k q

theorem added_questions (save : H → S) (ask : H → Q → Y) (old more : Q → Prop)
    (prior : retains save ask old) :
    retains save ask (fun q => old q ∨ more q) ↔ retains save ask more := by
  constructor
  · exact fun h x y e q m => h x y e q (.inr m)
  · intro h x y e q m
    exact m.elim (prior x y e q) (h x y e q)

-- 候选不断扩大时，若允许后来加任意一个确定性读数规则，
-- 保留足够信息的准确要求是每个候选的相容性都相同。
theorem future_rules (save : List (Q × Bool) → S) (see : H → Q → Bool) :
    (∀ hs : List H, CommonTree.enough (fun log (_ : Unit) => save log)
      (CommonTree.pool see hs)) ↔
    ∀ x y, save x = save y → ∀ h, CommonTree.verify see x h = CommonTree.verify see y h := by
  constructor
  · intro sufficient x y eq h
    have same := (CommonTree.reuse_iff save see [h]).mp (sufficient [h]) x y eq
    unfold CommonTree.pool at same
    cases hx : CommonTree.verify see x h <;> cases hy : CommonTree.verify see y h <;>
      simp [hx, hy] at same ⊢
  · intro same hs
    apply (CommonTree.reuse_iff save see hs).mpr
    intro x y eq
    exact List.filter_congr (fun h _ => same x y eq h)

-- 在给定的有限修订史上，允许有两条独立的先行路线。
-- 时间更早只是必要前提的筛选条件，具体是否必经要再查所有允许的图。
theorem bypass (books : List Pedigree.Book) (a d : Nat)
    (b : Pedigree.Book) (member : b ∈ books)
    (absent : Pedigree.ancestor b a d = false) :
    Pedigree.required books a d ≠ true := by
  intro yes
  simp only [Pedigree.required,Bool.and_eq_true,List.all_eq_true] at yes
  exact Bool.false_ne_true (absent.symm.trans (yes.2 b member))
end Retrace
