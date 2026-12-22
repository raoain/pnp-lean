import Maintenance

/- 同窗、同单位、效率为一。供给按互不重叠的份额记。
   联合情形允许每个环节完整共享，费用在产出端扣一次。 -/
namespace Cooperation

structure UnitCaps where
  transport : Rat
  convert : Rat
  supply : Rat

def output (x : UnitCaps) := min x.transport (min x.convert x.supply)

def total (xs : List UnitCaps) (f : UnitCaps → Rat) := (xs.map f).sum

def group (xs : List UnitCaps) : UnitCaps :=
  ⟨total xs UnitCaps.transport, total xs UnitCaps.convert, total xs UnitCaps.supply⟩

def spare (xs : List UnitCaps) (f : UnitCaps → Rat) :=
  total xs (fun x => f x - output x)

def gain (xs : List UnitCaps) (cost : Rat) :=
  output (group xs) - total xs output - cost

theorem subtract_once (xs : List UnitCaps) (f : UnitCaps → Rat) :
    spare xs f = total xs f - total xs output := by
  unfold spare total
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem pooled_gain (xs : List UnitCaps) (cost : Rat) :
    gain xs cost = min (spare xs UnitCaps.transport)
      (min (spare xs UnitCaps.convert) (spare xs UnitCaps.supply)) - cost := by
  rw [subtract_once, subtract_once, subtract_once]
  unfold gain
  simp only [output,group]
  grind

theorem profitable (xs : List UnitCaps) (cost : Rat) :
    0 < gain xs cost ↔ cost < spare xs UnitCaps.transport ∧
      cost < spare xs UnitCaps.convert ∧ cost < spare xs UnitCaps.supply := by
  rw [pooled_gain]
  grind

theorem spare_iff (xs : List UnitCaps) (f : UnitCaps → Rat)
    (h : ∀ x, output x ≤ f x) :
    0 < spare xs f ↔ ∃ x ∈ xs, output x < f x := by
  have aux (ys : List UnitCaps) : 0 ≤ spare ys f := by
    unfold spare total
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons,List.sum_cons]; have := h y; grind
  induction xs with
  | nil => simp [spare,total]
  | cons x xs ih =>
    have e : spare (x::xs) f = f x - output x + spare xs f := rfl
    have split : (∃ y ∈ x :: xs, output y < f y) ↔
        output x < f x ∨ (∃ y ∈ xs, output y < f y) := by
      constructor
      · rintro ⟨y,hy,hlt⟩
        rcases List.mem_cons.mp hy with he|hm
        · subst y; exact .inl hlt
        · exact .inr ⟨y,hm,hlt⟩
      · rintro (hx|⟨y,hy,hl⟩)
        · exact ⟨x,by simp,hx⟩
        · exact ⟨y,List.mem_cons.mpr (.inr hy),hl⟩
    rw [e,split]
    apply Iff.trans _ (or_congr Iff.rfl ih)
    have hx := h x
    have hs := aux xs
    clear aux h ih split
    grind

-- 任意多人，零协作成本时，有增益恰好要求每一关都有人留有余量。
theorem witnesses (xs : List UnitCaps) :
    0 < gain xs 0 ↔ (∃ x ∈ xs, output x < x.transport) ∧
      (∃ x ∈ xs, output x < x.convert) ∧ (∃ x ∈ xs, output x < x.supply) := by
  rw [profitable, spare_iff _ _ (by intro x; unfold output; grind),
      spare_iff _ _ (by intro x; unfold output; grind),
      spare_iff _ _ (by intro x; unfold output; grind)]

def a : UnitCaps := ⟨1,1,4⟩
def b : UnitCaps := ⟨1,4,1⟩
def c : UnitCaps := ⟨4,1,1⟩

theorem triple :
    gain [a,b] 0 = 0 ∧ gain [b,c] 0 = 0 ∧ gain [a,c] 0 = 0 ∧
    total [a,b,c] output = 3 ∧ output (group [a,b,c]) = 6 ∧
    gain [a,b,c] 0 = 3 := by decide +kernel

theorem threshold (cost : Rat) : 0 < gain [a,b,c] cost ↔ cost < 3 := by
  have h : output (group [a,b,c]) - total [a,b,c] output = 3 := by decide +kernel
  unfold gain
  rw [h]
  grind

-- 比独立行动多一份，先付两份再多得三份。比较的是相对增量储备。
theorem entry_cost :
    ([-2,3] : List Rat).sum = 1 ∧ Maintenance.need [-2,3] = 2 ∧
    Maintenance.need [3,-2] = 0 := by decide +kernel
end Cooperation
