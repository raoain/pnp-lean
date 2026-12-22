import Maintenance

/- 仅检验储备这一个关口。输入是已扣费的、同口径的有理数净变化。 -/
namespace History
open Maintenance

theorem nonneg (a : List Rat) : 0 ≤ need a := by
  cases a <;> simp [need] <;> grind

theorem join (a b : List Rat) (r : Rat) :
    feasible r (a ++ b) ↔ feasible r a ∧ feasible (r + a.sum) b := by
  induction a generalizing r with
  | nil => simp only [List.nil_append, List.sum_nil, feasible, reserve_iff]; have := nonneg b; grind
  | cons d a ih =>
    simp only [List.cons_append, feasible, ih, List.sum_cons]
    rw [Rat.add_assoc]
    exact and_assoc.symm

-- 从头算与分段算得到相同的起步门槛。
theorem merge (a b : List Rat) :
    need (a ++ b) = max (need a) (need b - a.sum) := by
  have h (r : Rat) := join a b r
  simp only [reserve_iff] at h
  have h₁ := h (need (a ++ b))
  have h₂ := h (max (need a) (need b - a.sum))
  grind

-- 如果两段给所有起点和任意后续都留下相同许可，它们必有同样的摘要。
-- 反向识别只需停在这里，或再接一笔定制的支出。
def SameTests (a b : List Rat) : Prop :=
  ∀ (r : Rat) (t : List Rat), feasible r (a ++ t) ↔ feasible r (b ++ t)

theorem drain (a b : List Rat) (h : SameTests a b) : a.sum ≤ b.sum := by
  let r := need a
  have ha : feasible r a := minimum_works a
  have z := (prefix_iff r a).mp ha a.length
  simp only [List.take_length] at z
  have k : feasible (r+a.sum) [-(r+a.sum)] := by
    simp only [feasible]; grind
  have t := (h r [-(r+a.sum)]).mp ((join _ _ _).mpr ⟨ha,k⟩)
  have u := ((join _ _ _).mp t).2
  simp only [feasible] at u
  grind

theorem exact_summary (a b : List Rat) :
    SameTests a b ↔ need a = need b ∧ a.sum = b.sum := by
  constructor
  · intro h
    have ha := h (need a) []
    have hb := h (need b) []
    simp only [List.append_nil, reserve_iff] at ha hb
    have ab := drain a b h
    have ba := drain b a (fun r t => (h r t).symm)
    grind
  · rintro ⟨hn,hd⟩ r t
    rw [join, join, reserve_iff r a, reserve_iff r b, hn, hd]

-- 只新增有限容量。每窗末多出的量立即溢出。透支则失败。
def fits (c r : Rat) : List Rat → Prop
  | [] => 0 ≤ r ∧ r ≤ c
  | d :: ds => 0 ≤ r ∧ r ≤ c ∧ fits c (min c (r+d)) ds

def worst : List Rat → Rat
  | [] => 0
  | d :: ds => max (need (d :: ds)) (worst ds)

theorem bounds (ds : List Rat) (c r : Rat) :
    fits c r ds ↔ r ≤ c ∧ need ds ≤ r ∧ worst ds ≤ c := by
  induction ds generalizing r with
  | nil => simp only [fits, need, worst]; grind
  | cons d ds ih =>
    have hw : need ds ≤ worst ds := by
      cases ds <;> simp [worst, need] <;> grind
    rw [fits, ih, worst, need]
    clear ih
    grind

-- 即使不要求中间非负，也可计算算术延长，只有通过 fits 才使用输出。
def finish (c r : Rat) : List Rat → Rat
  | [] => r
  | d :: ds => finish c (min c (r+d)) ds

def tailLoss : List Rat → Rat
  | [] => 0
  | d :: ds => max (-(d + ds.sum)) (tailLoss ds)

theorem final_balance (ds : List Rat) (c r : Rat) (hr : r ≤ c) :
    finish c r ds = min (r + ds.sum) (c - tailLoss ds) := by
  induction ds generalizing r with
  | nil => simp [finish, tailLoss]; grind
  | cons d ds ih =>
    have ht : -ds.sum ≤ tailLoss ds := by
      cases ds <;> simp [tailLoss] <;> grind
    rw [finish, ih _ (by grind), List.sum_cons, tailLoss]
    grind

theorem capacity_breaks_merge :
    SameTests [1,-1] [2,-2] ∧ fits 1 0 [1,-1] ∧ ¬ fits 1 0 [2,-2] := by
  rw [exact_summary, bounds, bounds]
  decide +kernel

-- 两条历史的总量、必要起步和容量门槛都相同，末值仍能不同。
theorem ending_matters :
    let a : List Rat := [1,-1,1]
    let b : List Rat := [2,-1]
    SameTests a b ∧ worst a = worst b ∧ fits 1 0 a ∧ fits 1 0 b ∧
    finish 1 0 a = 1 ∧ finish 1 0 b = 0 := by
  dsimp only
  rw [exact_summary, bounds, bounds]
  decide +kernel
theorem need_le_worst (a : List Rat) : need a ≤ worst a := by
  cases a <;> simp [worst,need] <;> grind

theorem fits_join (a b : List Rat) (c r : Rat) :
    fits c r (a ++ b) ↔ fits c r a ∧ fits c (finish c r a) b := by
  induction a generalizing r with
  | nil =>
    simp only [List.nil_append, finish, fits, bounds]
    have := nonneg b
    grind
  | cons d ds ih =>
    simp only [List.cons_append, fits, finish, ih]
    simp only [and_assoc]

def SameBounded (a b : List Rat) : Prop :=
  ∀ (c r : Rat) (t : List Rat), fits c r (a ++ t) ↔ fits c r (b ++ t)

theorem final_le {a b : List Rat} (h : SameBounded a b) {c r : Rat}
    (ha : fits c r a) : finish c r a ≤ finish c r b := by
  have good := ((fits_join a [] c r).mp (by simpa using ha)).2
  rw [fits] at good
  let t := [-finish c r a]
  have ht : fits c (finish c r a) t := by
    simp only [t, fits]
    grind
  have u := ((fits_join b t c r).mp ((h c r t).mp
    ((fits_join a t c r).mpr ⟨ha,ht⟩))).2
  simp only [t, fits] at u
  grind

-- 可独立更换起步储量、容量和后续支出时，四个量全部可以由许可恢复。
theorem recover {a b : List Rat} (h : SameBounded a b) :
    need b ≤ need a ∧ worst b ≤ worst a ∧ a.sum ≤ b.sum ∧ tailLoss b ≤ tailLoss a := by
  have hw := need_le_worst a
  have hpass : fits (worst a) (need a) a := (bounds _ _ _).mpr (by grind)
  have hb : fits (worst a) (need a) b := by
    simpa using (h _ _ []).mp (by simpa using hpass : fits (worst a) (need a) (a ++ []))
  rw [bounds] at hb
  refine ⟨hb.2.1,hb.2.2,?_,?_⟩
  · let c := max (worst a) (need a + a.sum + tailLoss a)
    have hc : worst a ≤ c := by unfold c; grind
    have hr : need a ≤ c := by grind
    have he : need a + a.sum + tailLoss a ≤ c := by unfold c; grind
    have hh : fits c (need a) a := (bounds _ _ _).mpr (by grind)
    have g := final_le h hh
    rw [final_balance a _ _ hr, final_balance b _ _ hr] at g
    grind
  · have ht : -a.sum ≤ tailLoss a := by cases a <;> simp [tailLoss] <;> grind
    have hh : fits (worst a) (worst a) a := (bounds _ _ _).mpr (by grind)
    have g := final_le h hh
    rw [final_balance a _ _ (by grind), final_balance b _ _ (by grind)] at g
    grind

theorem exact_bounded (a b : List Rat) :
    SameBounded a b ↔ need a = need b ∧ a.sum = b.sum ∧
      worst a = worst b ∧ tailLoss a = tailLoss b := by
  constructor
  · intro h
    have x := recover h
    have y := recover (a:=b) (b:=a) (fun c r t => (h c r t).symm)
    grind
  · rintro ⟨hn,hd,hw,ht⟩ c r t
    rw [fits_join, fits_join, bounds a, bounds b, hn, hw]
    by_cases hr : r ≤ c
    · rw [final_balance a _ _ hr, final_balance b _ _ hr, hd, ht]
    · simp [hr]

-- 四项也能直接拼接。跨接缝的最坏一段为左尾加右头。
theorem tail_join (a b : List Rat) :
    tailLoss (a ++ b) = max (tailLoss b) (tailLoss a - b.sum) := by
  induction a with
  | nil =>
    have ht : -b.sum ≤ tailLoss b := by cases b <;> simp [tailLoss] <;> grind
    rw [List.nil_append, tailLoss]
    grind
  | cons d ds ih =>
    rw [List.cons_append, tailLoss, ih, List.sum_append, tailLoss]
    grind

theorem worst_join (a b : List Rat) :
    worst (a ++ b) = max (max (worst a) (worst b)) (tailLoss a + need b) := by
  induction a with
  | nil =>
    have ht := need_le_worst b
    have hb := nonneg b
    rw [List.nil_append, tailLoss, worst]
    grind
  | cons d ds ih =>
    have first := merge (d :: ds) b
    rw [List.cons_append, List.sum_cons] at first
    rw [List.cons_append, worst, first, ih, worst, tailLoss]
    grind (splits := 20)
-- 不丢失任何净额，等价于从未越过上边界。
def inside (c r : Rat) : List Rat → Prop
  | [] => 0 ≤ r ∧ r ≤ c
  | d :: ds => 0 ≤ r ∧ r ≤ c ∧ inside c (r+d) ds

theorem finish_le (a : List Rat) (c r : Rat) :
    finish c r a ≤ r + a.sum := by
  induction a generalizing r with
  | nil => simp [finish]; grind
  | cons d ds ih =>
    rw [finish, List.sum_cons]
    have hh := ih (min c (r+d))
    grind

theorem no_spill (a : List Rat) (c r : Rat) :
    (fits c r a ∧ finish c r a = r + a.sum) ↔ inside c r a := by
  induction a generalizing r with
  | nil => simp [fits,finish,inside]; grind
  | cons d ds ih =>
    rw [fits, finish, List.sum_cons, inside, ← ih (r+d)]
    by_cases h : r+d ≤ c
    · rw [show min c (r+d) = r+d by grind]; grind
    · have hh := finish_le ds c (min c (r+d))
      have hl : fits c (r+d) ds → r+d ≤ c := fun e => ((bounds _ _ _).mp e).1
      clear ih
      grind

-- 下界查自己的亏空，上界等价于用剩余空位查反号账。
def opposite (a : List Rat) := a.map (fun d => -d)

theorem two_sides (a : List Rat) (c r : Rat) :
    inside c r a ↔ feasible r a ∧ feasible (c-r) (opposite a) := by
  induction a generalizing r with
  | nil => simp [opposite, inside, feasible]; grind
  | cons d ds ih =>
    rw [inside, ih, feasible, show opposite (d::ds) = -d :: opposite ds by rfl,
        feasible, show c-(r+d) = c-r + -d by grind]
    grind

def restored (c r : Rat) (a : List Rat) := fits c r a ∧ finish c r a = r

theorem both_return (a : List Rat) (c r : Rat) (zero : a.sum = 0) :
    (restored c r a ∧ restored c r (opposite a)) ↔
    max (need a) (need (opposite a)) ≤ min r (c-r) := by
  have inv : opposite (opposite a) = a := by
    unfold opposite
    clear zero
    induction a with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, ih]; congr 1; grind
  have neg (x : List Rat) : (opposite x).sum = -x.sum := by
    unfold opposite
    induction x with
    | nil => simp
    | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  have ha := no_spill a c r
  have hb := no_spill (opposite a) c r
  rw [zero, show r+0=r by grind] at ha
  rw [neg, zero, show r + -0 = r by grind] at hb
  unfold restored
  rw [ha, hb, two_sides, two_sides, inv]
  simp only [reserve_iff]
  grind
end History
