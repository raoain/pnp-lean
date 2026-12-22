import Course

namespace Inheritance

-- 核心第一位是遇故障时是否换路，第二位是当前通道。输入为故障回执。
abbrev Core := Bool × Bool
def advance (c m alarm : Bool) := if alarm && c then !m else m
def tick := AIOrigin.pack advance (fun c _ => c)
def readout (s : Core) (alarm : Bool) := (tick s alarm).2
def bare : Course.Step Core Bool Bool :=
  fun s a => some (readout s a, tick s a)

-- 并联件可读核心，任意更新自身。比较时固定中枢给出的输入序列。
def attached {P : Type} (u : P → Core → Bool → P) :
    Course.Step (Core × P) Bool Bool :=
  fun s a => some (readout s.1 a, tick s.1 a, u s.2 s.1 a)

theorem parallel {P : Type} (u : P → Core → Bool → P) :
    Course.Pass Prod.fst (attached u) bare := by
  intro s a
  rfl

theorem unplug {P : Type} (u : P → Core → Bool → P) (s : Core)
    (x y : P) (xs : List Bool) :
    BranchTree.trace Prod.fst (attached u) (s,x) xs =
    BranchTree.trace Prod.fst (attached u) (s,y) xs :=
  (Lineage.extract Prod.fst (attached u)).mp ⟨bare,parallel u⟩ (s,x) (s,y) rfl xs

theorem state_only_fails : ¬ ∃ g, Course.Pass Prod.snd bare g :=
  Course.countertest Prod.snd bare (false,false) (true,false) rfl [false,true] (by decide)

theorem policy_only_fails : ¬ ∃ g, Course.Pass Prod.fst bare g :=
  Course.countertest Prod.fst bare (true,false) (true,true) rfl [false] (by decide)

-- 从同一起点分别做两次单拍试验，不让第一次试验改写第二次的起点。
def probe (s : Core) := (readout s false, readout s true)
def decode (p : Bool × Bool) : Core := (p.1 != p.2, p.1)

theorem recover (s : Core) : decode (probe s) = s := by
  obtain ⟨c,m⟩ := s
  cases c <;> cases m <;> rfl

-- 任意编码，连两种单拍结果都要复现，就必须能区分所有四种起点。
theorem necessary {Q : Type} (save : Core → Q) (predict : Q → Bool → Bool)
    (ok : ∀ s a, predict (save s) a = readout s a) : Function.Injective save := by
  intro s t h
  have e : probe s = probe t := by
    unfold probe
    simp only [← ok, h]
  exact (recover s).symm.trans ((congrArg decode e).trans (recover t))

def restored : Course.Step Core Bool Bool :=
  fun p a => some (readout (decode p) a, probe (tick (decode p) a))

theorem resume : Course.Pass probe bare restored := by
  intro s a
  simp [restored,recover,bare,BranchTree.view]

def display (s : Core) := [ (readout s false).toNat, (readout s true).toNat ]
end Inheritance
