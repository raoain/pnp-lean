import Init

/- 候选项的名字与它是否成立分开。全空赋值仍在给定的数学语言里。
   从此处起，“空”都指没有对象项成立，绝对的无没有被当成一拍。 -/
namespace OriginBoundary
abbrev State (A : Type) := A → Prop
variable {A : Type}
def blank : State A := fun _ => False
def full : State A := fun _ => True
def Has (s : State A) := ∃ x, s x
def Sub (s t : State A) := ∀ x, s x → t x
def Increasing (F : State A → State A) :=
  ∀ s t, Sub s t → Sub (F s) (F t)
-- Closed 要求已触发的结论都得到承认。Exact 还要求每个成立项都有支持。
def Closed (F : State A → State A) (s : State A) := Sub (F s) s
def Exact (F : State A → State A) (s : State A) := ∀ x, s x ↔ F s x
def Forces (F : State A → State A) := ∀ s, Closed F s → Has s

-- 即使不假定单调性，若所有闭合解都非空，则规则必须排除全空解。
theorem needs_output (F : State A → State A) (h : Forces F) : Has (F blank) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_, bad⟩ := h blank (fun x hx => no ⟨x, hx⟩)
  exact bad

-- 只问“有无任何一项”时，连单调性也不需要。
theorem boundary (F : State A → State A) :
    Forces F ↔ Has (F blank) := by
  refine ⟨needs_output F, ?_⟩
  rintro ⟨x, hx⟩ s closed
  apply Classical.byContradiction
  intro no
  have eq : s = blank := by
    funext y
    exact propext ⟨fun hy => no ⟨y,hy⟩, fun h => False.elim h⟩
  rw [eq] at closed
  exact closed x hx

-- 若要求同一个具体项出现在所有解里，则单调性给出充分条件。
theorem common_item (F : State A → State A) (inc : Increasing F)
    (x : A) (hx : F blank x) (s : State A) (h : Closed F s) : s x :=
  h x (inc blank s (fun _ z => False.elim z) x hx)

-- 有向规则：同一产物可有多条通道，同一通道的前件须全部满足。
abbrev Rules (A : Type) := List A → A → Prop
def fire (r : Rules A) (s : State A) : State A :=
  fun x => ∃ ps, r ps x ∧ ∀ p, p ∈ ps → s p

theorem fire_inc (r : Rules A) : Increasing (fire r) := by
  rintro s t sub x ⟨ps, hr, ok⟩
  exact ⟨ps, hr, fun p hp => sub p (ok p hp)⟩

-- [] 必须显式登记为无对象前件的规则。“没查到前件”不能写成 r [] x。
theorem rule_boundary (r : Rules A) : Forces (fire r) ↔ ∃ x, r [] x := by
  rw [boundary]
  constructor
  · rintro ⟨x, ps, hr, ok⟩
    cases ps with
    | nil => exact ⟨x, hr⟩
    | cons p ps => exact False.elim (ok p (by simp))
  · rintro ⟨x, hr⟩
    exact ⟨x, [], hr, by simp⟩

-- 空输入无产出时，要求双向支持也排除不了空解。
theorem empty_exact (F : State A → State A) (h : ¬ Has (F blank)) :
    Exact F blank := fun x => ⟨fun hx => False.elim hx, fun hx => h ⟨x,hx⟩⟩

-- 任何单前件图：包含二元循环，也包含无限向上追溯且不重复的链。
def follow (parent : A → A) (s : State A) : State A := fun x => s (parent x)
theorem two_solutions (parent : A → A) (a : A) :
    Exact (follow parent) blank ∧ Exact (follow parent) full ∧
    ¬ Has (blank : State A) ∧ Has (full : State A) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun ⟨_, h⟩ => h, ⟨a, trivial⟩⟩

-- 每个 n 的前件为 n+1。编号是回溯深度，不是物理时间。
theorem endless : Exact (follow Nat.succ) full ∧
    (∀ n : Nat, full n → ∃ p, full p ∧ p = n + 1 ∧ n < p) :=
  ⟨(two_solutions Nat.succ 0).2.1, fun n _ => ⟨n+1, trivial, rfl, Nat.lt_succ_self n⟩⟩

-- 对照实验：在两点循环上增加一个明确的外部输入。它迫使整个环非空。
def loopWithInput (s : State Bool) : State Bool := fun x => x = false ∨ s (!x)
theorem driven (s : State Bool) (h : Closed loopWithInput s) : s false ∧ s true := by
  have a := h false (Or.inl rfl)
  exact ⟨a, h true (Or.inr a)⟩

-- 扩大边界，把输入本身也纳入追溯。none 是外源的名字，非“无”。
def extendedParent : Option Bool → Option Bool
  | none => none
  | some x => some (!x)
def extended (s : State (Option Bool)) : State (Option Bool) :=
  fun x => s (extendedParent x) ∨ (x = some false ∧ s none)
theorem extended_cases : Exact extended blank ∧ Exact extended full ∧
    (∀ s, Closed extended s → s none → s (some false) ∧ s (some true)) := by
  refine ⟨fun _ => ⟨fun h => False.elim h, ?_⟩, fun _ => ⟨fun _ => Or.inl trivial,
    fun _ => trivial⟩, ?_⟩
  · rintro (h | ⟨_, h⟩) <;> exact h
  · intro s h src
    have a := h (some false) (Or.inr ⟨rfl,src⟩)
    exact ⟨a, h (some true) (Or.inl a)⟩

-- 从任意实际节点逐次追溯。若每条已登记规则都需要前件且每个
-- 成立项有一条生效的规则，那么可以一直选取成立前件。允许重复。
theorem trace (r : Rules A) (s : State A) (supported : Exact (fire r) s)
    (noSeed : ¬ ∃ x, r [] x) (a : A) (ha : s a) :
    ∃ path : Nat → A, path 0 = a ∧ ∀ n, s (path n) ∧
      ∃ ps, r ps (path n) ∧ path (n+1) ∈ ps ∧ ∀ p, p ∈ ps → s p := by
  have prev (x : Subtype s) : ∃ y : Subtype s, ∃ ps,
      r ps x.val ∧ y.val ∈ ps ∧ ∀ p, p ∈ ps → s p := by
    obtain ⟨ps, rule, ok⟩ := (supported x.val).mp x.property
    cases ps with
    | nil => exact False.elim (noSeed ⟨x.val, rule⟩)
    | cons p ps => exact ⟨⟨p, ok p (by simp)⟩, p :: ps, rule, by simp, ok⟩
  let walk (n : Nat) : Subtype s :=
    Nat.rec ⟨a,ha⟩ (fun _ x => Classical.choose (prev x)) n
  exact ⟨fun n => (walk n).val, rfl, fun n =>
    ⟨(walk n).property, Classical.choose_spec (prev (walk n))⟩⟩

#print axioms trace
#print axioms fire_inc
#print axioms common_item
#print axioms boundary
#print axioms rule_boundary
#print axioms empty_exact
#print axioms two_solutions
#print axioms endless
#print axioms driven
#print axioms extended_cases
end OriginBoundary
