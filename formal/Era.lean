import Pedigree

namespace Era
variable {E P X R Q : Type}

-- 时代条件影响谁能接触什么、谁能提出什么。样本可以来自提出者本人。
def turn (see : E → P → X → Bool) (produce : E → P → X → Option R)
    (carry : E → R → E) : Course.Step E (P × X) R :=
  fun e i => if see e i.1 i.2 then
    (produce e i.1 i.2).map fun r => (r, carry e r)
  else none

-- 与同一未来时刻的无成果对照比较。若新路径打开，两个环境至少在此问上可区分。
theorem distinguish (allow : E → Q → Bool) (base next : E) (q : Q)
    (h : Pedigree.opens allow base next q = true) : next ≠ base := by
  obtain ⟨a,b⟩ := (Pedigree.reversal allow base next q).mp h
  intro eq
  rw [eq,b] at a
  contradiction

structure World where
  tool : Bool
  record : Bool
  deriving DecidableEq

-- 提出者和样本来源均用编号。例中只有来源本人能直接观察。
def run (shared : Bool) : Course.Step World (Nat × Nat) Unit :=
  turn (fun e p x => decide (p = x) || e.record)
    (fun e _ _ => if e.tool then some () else none)
    (fun e _ => { e with record := e.record || shared })

def feasible (e : World) (i : Nat × Nat) := (run false e i).isSome

def before : World := ⟨true,false⟩
def afterRecord : World := ⟨true,true⟩

theorem examples :
    run true ⟨false,false⟩ (1,1) = none ∧
    run true before (1,1) = some ((),afterRecord) ∧
    run false before (1,1) = some ((),before) ∧
    Pedigree.opens feasible before afterRecord (2,1) = true ∧
    Pedigree.opens feasible before afterRecord (1,1) = false ∧
    feasible ⟨false,true⟩ (2,1) = false := by decide
end Era
