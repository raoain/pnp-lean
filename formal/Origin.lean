import Init

namespace Origin
-- A 枚举候选项，P 标记哪些成立。候选项并不因此在对象层存在。
variable {A : Type} (P : A → Prop)
def Has := ∃ x, P x
def Bare := ∀ x, ¬ P x

theorem exclusive : Bare P → ¬ Has P :=
  fun b ⟨x,h⟩ => b x h

-- 若一次生成必须借助已经成立的条件，空前件就不允许这种生成。
theorem no_prior_start (start : Prop) (needs : start → Has P)
    (empty : Bare P) : ¬ start :=
  fun h => exclusive P empty (needs h)

-- 不预设前件时，同样的空输入可配两种相反规则。
theorem two_rules :
    ∃ f g : Option Unit → Option Unit, f none = none ∧ g none = some () :=
  ⟨id, fun _ => some (), rfl, rfl⟩

-- 全称约束若只管已有项，空实例也满足它。
theorem vacuous (R : A → Prop) (b : Bare P) :
    ∀ x, P x → R x := fun x h => False.elim (b x h)

-- 同一观测若对应两种存在判定，不能由它唯一还原判定。
theorem blind {S O : Type} (obs : S → O) (existsHere : S → Prop)
    (a b : S) (same : obs a = obs b) (yes : existsHere a) (no : ¬ existsHere b) :
    ¬ ∃ read : O → Prop, ∀ s, read (obs s) ↔ existsHere s := by
  rintro ⟨read, correct⟩
  have h := (correct a).mpr yes
  rw [same] at h
  exact no ((correct b).mp h)

-- 一个对象足够给出自同一，但不足以推出两个不同对象。
theorem one : (∃ x : Unit, x = x) ∧ ¬ (∃ x y : Unit, x ≠ y) := by
  refine ⟨⟨(), rfl⟩, ?_⟩
  rintro ⟨⟨⟩, ⟨⟩, h⟩
  exact h rfl

-- 自我引用的等式同时容许空解与非空解。
theorem circular : ∃ a b : Bool, a = id a ∧ b = id b ∧ a ≠ b :=
  ⟨false, true, rfl, rfl, by decide⟩

#print axioms no_prior_start
#print axioms two_rules
#print axioms vacuous
#print axioms blind
#print axioms one
#print axioms circular
end Origin
