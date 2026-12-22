import Std

/- A finite ledger for the existing maintenance branch.
   Signed changes in ONE unit per settlement window; no borrowing.
   The data already include all costs and compatible initial conditions. -/
namespace Maintenance

def feasible (r : Rat) : List Rat → Prop
  | [] => 0 ≤ r
  | d :: ds => 0 ≤ r ∧ feasible (r+d) ds

-- Least initial reserve required for this fixed sequence of net changes.
def need : List Rat → Rat
  | [] => 0
  | d :: ds => max 0 (need ds - d)

theorem reserve_iff (r : Rat) (ds : List Rat) :
    feasible r ds ↔ need ds ≤ r := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    rw [feasible, need, ih]
    grind

theorem minimum_works (ds : List Rat) : feasible (need ds) ds :=
  (reserve_iff _ _).2 (by grind)

-- Every prefix, including the empty prefix, must stay solvent.
theorem prefix_iff (r : Rat) (ds : List Rat) :
    feasible r ds ↔ ∀ k : Nat, 0 ≤ r + (ds.take k).sum := by
  induction ds generalizing r with
  | nil => simp [feasible]; grind
  | cons d ds ih =>
    rw [feasible,ih]
    constructor
    · rintro ⟨a,b⟩ k
      cases k with
      | zero => simp; grind
      | succ k =>
        have h := b k
        simp only [List.take_succ_cons, List.sum_cons]
        grind
    · intro h
      constructor
      · have z := h 0; simp at z; grind
      · intro k
        have a := h (k+1)
        simp only [List.take_succ_cons,List.sum_cons] at a
        grind

theorem same_total :
    ([-2,3,-1] : List Rat).sum = ([3,-2,-1] : List Rat).sum ∧
    need [-2,3,-1] = 2 ∧ need [3,-2,-1] = 0 := by decide +kernel

-- The recovery threshold in the 20 December symbol table.
theorem damage_iff (net old eta damage : Rat) :
    (0 ≤ damage ∧ 0 ≤ net - ((1-eta)*old + damage)) ↔
    (0 ≤ damage ∧ damage ≤ net - (1-eta)*old) := by grind

theorem example_limit :
    (10-6-1 : Rat) - (1-1/2)*3 = 3/2 := by decide +kernel

end Maintenance
