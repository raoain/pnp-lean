import Std

/- Geometry and merging for the two-action tree.
   A state can be an entire history. No physical law is assumed. -/
namespace BranchTree

def pos (l r : Int) := (l + r, r - l)

theorem coordinates (l r : Int) :
    (pos l r).1 ^ 2 - (pos l r).2 ^ 2 = 4*l*r := by
  simp only [pos]
  grind

theorem recover_counts (l r : Int) :
    (pos l r).1 - (pos l r).2 = 2*l ∧
    (pos l r).1 + (pos l r).2 = 2*r := by
  simp only [pos]
  omega

theorem branch_steps (l r : Int) :
    pos (l+1) r = ((pos l r).1 + 1, (pos l r).2 - 1) ∧
    pos l (r+1) = ((pos l r).1 + 1, (pos l r).2 + 1) := by
  simp only [pos, Prod.mk.injEq]
  omega

variable {S I O Q : Type}
-- none means the attempted step is forbidden and terminates the path.
-- some (o,t) means the output is o and the next state is t.
def view (P : S → Q) (v : Option (O × S)) : Option (O × Q) :=
  v.map fun z => (z.1, P z.2)

def LocalRule (P : S → Q) (step : S → I → Option (O × S)) : Prop :=
  ∀ s t, P s = P t → ∀ i, view P (step s i) = view P (step t i)

-- An exact reduced rule on reachable summaries. No choice of representative needed.
theorem factor_iff (P : S → Q) (step : S → I → Option (O × S)) :
    LocalRule P step ↔
    ∃ f : Q → I → Option (O × Q), ∀ s i, f (P s) i = view P (step s i) := by
  classical
  constructor
  · intro h
    refine ⟨fun q i => if a : ∃ t, P t = q then view P (step a.choose i) else none, ?_⟩
    intro s i
    have a : ∃ t, P t = P s := ⟨s, rfl⟩
    simp only [dite_eq_left a]
    exact h a.choose s a.choose_spec i
  · rintro ⟨f,h⟩ s t e i
    rw [← h, ← h, e]

def trace (P : S → Q) (step : S → I → Option (O × S)) (s : S) :
    List I → List (Option (O × Q))
  | [] => []
  | i :: xs =>
    match step s i with
    | none => [none]
    | some (o,u) => some (o,P u) :: trace P step u xs

theorem trace_iff (P : S → Q) (step : S → I → Option (O × S)) :
    LocalRule P step ↔
    ∀ s t, P s = P t → ∀ xs, trace P step s xs = trace P step t xs := by
  constructor
  · intro h s t e xs
    induction xs generalizing s t with
    | nil => rfl
    | cons i xs ih =>
      have a := h s t e i
      cases hs : step s i with
      | none =>
        cases ht : step t i <;> simp [trace,hs,ht,view] at a ⊢
      | some z =>
        obtain ⟨o,u⟩ := z
        cases ht : step t i with
        | none => simp [view,hs,ht] at a
        | some w =>
          obtain ⟨p,v⟩ := w
          simp [view,hs,ht] at a
          simp [trace,hs,ht,a.1,a.2,ih u v a.2]
  · intro h s t e i
    have a := h s t e [i]
    cases hs : step s i <;> cases ht : step t i <;>
      simp [view,trace,hs,ht] at a ⊢ <;> exact a

-- Signed balance difference from the initial amount. Each step adds or removes one.
def paths (reserve : Nat) (x : Int) : Nat → Nat
  | 0 => if x = 0 then 1 else 0
  | n+1 => if x.natAbs > reserve then 0
           else paths reserve (x-1) n + paths reserve (x+1) n

theorem six_steps : [0,1,2,3].map (fun r => paths r 0 6) = [0,8,18,20] := by
  decide

-- Distinct real observations collapsed into one prediction z.
-- The next changes in units of 0.0001 are 961 and -650.
theorem merged_error (z : Int) :
    1611 ≤ 2 * max (961-z).natAbs (z+650).natAbs := by omega

-- When the same displayed cell permits different transitions, refine its label.
theorem must_split (P : S → Q) (step : S → I → Option (O × S))
    (s t : S) (i : I) (e : P s = P t)
    (bad : view P (step s i) ≠ view P (step t i)) :
    ¬ LocalRule P step := fun h => bad (h s t e i)

-- The same transition relation, written as labelled triangles (state,input,result).
def faces (step : S → I → Option (O × S)) (s : S) (i : I) (o : O) (u : S) :=
  step s i = some (o,u)

theorem faithful_faces (f g : S → I → Option (O × S)) :
    faces f = faces g ↔ f = g := by
  constructor
  · intro h
    funext s i
    cases a : f s i with
    | none =>
      cases b : g s i with
      | none => rfl
      | some p =>
        obtain ⟨o,u⟩ := p
        have k : faces g s i o u := b
        rw [← h] at k
        unfold faces at k
        simp [a] at k
    | some p =>
      obtain ⟨o,u⟩ := p
      have k : faces f s i o u := a
      rw [h] at k
      exact k.symm
  · intro h
    rw [h]
-- Rational predictions in the original sensor units.
theorem merged_error_rat (z : Rat) :
    (8055 : Rat)/100000 ≤ (961/10000-z) ∨
    (8055 : Rat)/100000 ≤ (z+650/10000) := by
  grind
end BranchTree
