import Lineage

/- 研究过程的三种操作：留下痕迹并继续，寻找会分开的后续，
   再检查合成的单位能否继续被合成。独立的经验前提由各域负责。 -/
namespace Course
variable {S I O Q R : Type}

-- 一次更新可逐层抽取，前提是每层在共同输入与输出口径下都保持判定。
abbrev Step (S I O : Type) := S → I → Option (O × S)
def Pass (p : S → Q) (f : Step S I O) (g : Step Q I O) :=
  ∀ s i, g (p s) i = BranchTree.view p (f s i)

theorem compose {p : S → Q} {q : Q → R}
    {f : Step S I O} {g : Step Q I O} {h : Step R I O}
    (first : Pass p f g) (second : Pass q g h) :
    Pass (q ∘ p) f h := by
  intro s i
  rw [Function.comp_apply,second (p s) i, first s i]
  cases f s i <;> simp [BranchTree.view]

theorem next_unit {p : S → Q} {q : Q → R}
    {f : Step S I O} {g : Step Q I O} {h : Step R I O}
    (first : Pass p f g) (second : Pass q g h)
    (s t : S) (eq : q (p s) = q (p t)) (xs : List I) :
    BranchTree.trace (q ∘ p) f s xs = BranchTree.trace (q ∘ p) f t xs :=
  (Lineage.extract (q ∘ p) f).mp ⟨h,compose first second⟩ s t eq xs

-- 若同一摘要的两个来源在某个后续分开，则任何只依赖该摘要的规则都不够。
theorem countertest (p : S → Q) (f : Step S I O) (s t : S) (eq : p s = p t)
    (xs : List I) (split : BranchTree.trace p f s xs ≠ BranchTree.trace p f t xs) :
    ¬ ∃ g, Pass p f g := by
  intro claim
  exact split ((Lineage.extract p f).mp claim s t eq xs)

-- 记忆环的原例。只读传感器，两次相同；还要读回执才能重建下一次判断。
def receiptStep := Lineage.labelled AIOrigin.receiptLoop
def prior (b : Bool) : AIOrigin.State Unit Bool Unit := ⟨(),b,()⟩

theorem lost_receipt :
    ¬ ∃ g, Pass (fun s => s.reading) receiptStep g := by
  apply countertest _ _ (prior false) (prior true) rfl [none]
  decide +kernel

-- 同一检验用于 12 月原表的一个具体分支。余额、旧恢复负担都以 J 计。
-- 费用与损耗已扣净，净日常固定为 3，旧负担消去一半；余额不设上限。
abbrev Ledger := Rat × Rat
def limit (s : Ledger) : Rat := s.1 + 3 - s.2/2
def pay (s : Ledger) (z : Rat) : Option Ledger :=
  if z ≤ limit s then some (limit s - z, s.2/2 + z) else none
def book : Step Ledger Rat Rat :=
  fun s z => (pay s z).map fun t => (t.1,t)

theorem one_question (s t : Ledger) (eq : limit s = limit t) (z : Rat) :
    (pay s z).map Prod.fst = (pay t z).map Prod.fst := by
  simp only [pay,eq]
  split <;> rfl

-- 结算结果就是旧恢复公式逐拍产生的净变化；任意长度均成立。
theorem ledger_iff (s : Ledger) (hr : 0 ≤ s.1) (zs : List Rat) :
    AIOrigin.may pay s zs ↔ Maintenance.need (Lineage.carry s.2 zs) ≤ s.1 := by
  induction zs generalizing s with
  | nil => exact iff_of_true trivial hr
  | cons z zs ih =>
    rw [AIOrigin.may, Lineage.carry, Maintenance.need]
    by_cases hz : z ≤ limit s
    · simp [pay,hz]
      rw [ih (limit s - z,s.2/2+z) (by change 0 ≤ limit s - z; grind)]
      rw [show (1-1/2)*s.2+z = s.2/2+z by grind]
      simp only [limit] at *
      grind
    · have hn := History.nonneg (Lineage.carry ((1-1/2)*s.2+z) zs)
      simp [pay,hz]
      simp only [limit] at *
      grind

def a : Ledger := (0,0)
def b : Ledger := (1,2)

theorem two_questions :
    limit a = limit b ∧ pay a 2 = some (1,2) ∧ pay b 2 = some (1,3) ∧
    (pay a 2).bind (fun s => pay s 3) = some (0,4) ∧
    (pay b 2).bind (fun s => pay s 3) = none := by decide +kernel

theorem lost_history : ¬ ∃ g, Pass limit book g := by
  apply countertest _ _ a b two_questions.1 [2,3]
  decide +kernel

-- 当前余额加门槛即可反解旧负担，故本例也允许等价换码。
def saved (s : Ledger) := (s.1,limit s)
theorem restore_saved (s : Ledger) :
    ((saved s).1, 2*((saved s).1+3-(saved s).2)) = s := by
  rcases s with ⟨r,d⟩
  simp only [saved,limit,Prod.mk.injEq]
  grind
theorem repair : ∃ g, Pass saved book g := by
  apply (BranchTree.factor_iff saved book).mp
  intro s t e i
  have z := restore_saved s
  rw [e, restore_saved] at z
  rw [z]
end Course
