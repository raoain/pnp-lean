import Pedigree

namespace CommonTree
variable {H Q D : Type}

-- 每条记录为指定的问题和读数。许可关系同时供正验、逆查和存在判定使用。
def verify (see : H → Q → Bool) (log : List (Q × Bool)) (h : H) :=
  log.all fun z => see h z.1 == z.2

def pool (see : H → Q → Bool) (hs : List H) (log : List (Q × Bool)) :=
  hs.filter (verify see log)

theorem reverse_iff (see : H → Q → Bool) (hs : List H) (log : List (Q × Bool)) (h : H) :
    h ∈ pool see hs log ↔ h ∈ hs ∧ ∀ z ∈ log, see h z.1 = z.2 := by
  simp [pool,verify,List.all_eq_true]

theorem witness_iff (see : H → Q → Bool) (hs : List H) (log : List (Q × Bool)) :
    hs.any (verify see log) = true ↔ ∃ h, h ∈ pool see hs log := by
  simp [pool,List.any_eq_true]

theorem integrate (see : H → Q → Bool) (hs : List H) (x y : List (Q × Bool)) :
    pool see hs (x ++ y) = pool see (pool see hs x) y := by
  unfold pool
  rw [List.filter_filter]
  apply List.filter_congr
  intro h _
  simp [verify,Bool.and_comm]

theorem swap (see : H → Q → Bool) (hs : List H) (x y : List (Q × Bool)) :
    pool see hs (x ++ y) = pool see hs (y ++ x) := by
  apply List.filter_congr
  intro h _
  simp [verify,Bool.and_comm]

def update (see : H → Q → Bool) : Course.Step (List H) (Q × Bool) Nat :=
  fun hs z => let out := pool see hs [z]; some (out.length,out)

-- 要求恢复的是目标值；相容候选可以不唯一。
def enough {Y : Type} (see : H → Q → Y) (goal : H → D) :=
  AIOrigin.Adequate see (fun h d => goal h = d)

theorem exact_goal {Y : Type} (see : H → Q → Y) (goal : H → D) :
    enough see goal ↔ ∀ a b, Questions.Agree see a b → goal a = goal b := by
  unfold enough
  rw [AIOrigin.sufficient_observation]
  constructor
  · intro f a b e
    obtain ⟨d,hd⟩ := f ⟨see a,a,rfl⟩
    exact (hd a rfl).trans (hd b (funext e).symm).symm
  · intro f x
    obtain ⟨a,ha⟩ := x.property
    exact ⟨goal a,fun b hb => f b a (congrFun (hb.trans ha.symm))⟩

theorem after_merge {Y : Type} (see : H → Q → Y) (goal : H → D) :
    enough see goal ↔ ∀ a b, (∀ ask n, Questions.run see ask a [] n =
      Questions.run see ask b [] n) → goal a = goal b := by
  simp only [exact_goal,Questions.adaptive_iff]

-- 每次询问只返回一位。树允许依据先前回答决定下一问。
inductive Tree (Q D : Type) where
  | done (answer : D)
  | ask (q : Q) (no yes : Tree Q D)

def run (see : H → Q → Bool) (h : H) : Tree Q D → D
  | .done d => d
  | .ask q l r => if see h q then run see h r else run see h l

def depth : Tree Q D → Nat
  | .done _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def leaves : Tree Q D → List D
  | .done d => [d]
  | .ask _ l r => leaves l ++ leaves r

theorem reachable (see : H → Q → Bool) (h : H) (t : Tree Q D) :
    run see h t ∈ leaves t := by
  induction t with
  | done => simp [leaves,run]
  | ask q l r il ir => cases e : see h q <;> simp [leaves,run,e,il,ir]

theorem capacity (t : Tree Q D) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | done => simp [leaves,depth]
  | ask q l r il ir =>
    simp only [leaves,List.length_append,depth,Nat.pow_succ]
    have hl := Nat.le_trans il (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left (depth l) (depth r)))
    have hr := Nat.le_trans ir (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right (depth l) (depth r)))
    omega

theorem count {xs ys : List D} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem : a ∈ ys := sub (by simp)
    have pos := List.length_pos_of_mem mem
    have le := ih (ys := ys.erase a) rest (by
      intro b hb
      have ne : b ≠ a := by intro e; exact fresh (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hb])))
    rw [List.length_erase_of_mem mem] at le
    simp only [List.length_cons]
    omega

theorem answer_bound (see : H → Q → Bool) (goal : H → D) (t : Tree Q D)
    (correct : ∀ h, run see h t = goal h) (answers : List D) (nd : answers.Nodup)
    (possible : ∀ d ∈ answers, ∃ h, goal h = d) :
    answers.length ≤ 2 ^ depth t := by
  apply Nat.le_trans _ (capacity t)
  apply count nd
  intro d hd
  obtain ⟨h,e⟩ := possible d hd
  rw [← e,← correct h]
  exact reachable see h t

theorem next_record (see : H → Q → Bool) (hs : List H) (log : List (Q × Bool)) (z : Q × Bool) :
    update see (pool see hs log) z =
      some ((pool see hs (log ++ [z])).length, pool see hs (log ++ [z])) := by
  rw [integrate]
  rfl

-- 实际起点没有被排除时，任何满足全部记录的候选都能用来回答同一目标的充要条件。
theorem safe_read (see : H → Q → Bool) (hs : List H) (log : List (Q × Bool))
    (goal : H → D) (real : H) (ok : real ∈ pool see hs log) :
    (∃ d, ∀ h ∈ pool see hs log, goal h = d) ↔
    ∀ h ∈ pool see hs log, goal h = goal real := by
  constructor
  · rintro ⟨d,hd⟩ h member
    exact (hd h member).trans (hd real ok).symm
  · intro e; exact ⟨_,e⟩

open Inheritance
def allC : List Core := [(false,false),(true,false),(false,true),(true,true)]
def normal : List (Bool × Bool) := [(false,false)]
def alarm : List (Bool × Bool) := [(true,true)]
def ordinary (s : Core) (_ : Unit) := readout s false
def saved := pool readout allC normal

theorem local_cases :
    saved = [(false,false),(true,false)] ∧
    pool readout allC (normal ++ alarm) = [(true,false)] ∧
    pool readout allC (normal ++ [(false,true)]) = [] := by decide

theorem current_only : enough ordinary Prod.snd ∧ ¬ enough ordinary Prod.fst := by
  constructor
  · rw [exact_goal]
    intro a b e
    exact e ()
  · intro e
    have bad := (exact_goal _ _).mp e (false,false) (true,false) (fun _ => rfl)
    contradiction

def identify : Tree Bool Core :=
  .ask false (.ask true (.done (false,false)) (.done (true,false)))
             (.ask true (.done (true,true)) (.done (false,true)))

theorem identify_ok (s : Core) : run readout s identify = s := by
  obtain ⟨c,m⟩ := s
  cases c <;> cases m <;> rfl

theorem optimum : depth identify = 2 ∧
    ∀ t : Tree Bool Core, (∀ s, run readout s t = s) → 2 ≤ depth t := by
  refine ⟨rfl,?_⟩
  intro t ok
  have h := answer_bound readout id t ok allC (by decide) (fun d _ => ⟨d,rfl⟩)
  change 4 ≤ 2 ^ depth t at h
  by_cases p : depth t ≤ 1
  · have k := Nat.pow_le_pow_right (by decide : 0 < 2) p
    omega
  · omega

-- 把谱系的观测交给相同判据。无需遍历所有频率。
def source (external : Bool) := if external then 7 else 5
def wave (external : Bool) (w : Nat) :=
  (Pedigree.step Pedigree.density Pedigree.propagates w 1 (source external)).map (fun v => v.1.2)
def registered (external : Bool) :=
  Pedigree.ancestor (Pedigree.sample false) 0 (source external)

theorem same_wave : ¬ enough wave registered := by
  intro h
  have bad := (exact_goal _ _).mp h false true (fun _ => rfl)
  exact (by decide : registered false ≠ registered true) bad

-- 改动曾被当成共同前提的限制。旧记录的输入与读数口径保持不变。
-- 仅在旧范围内缩小候选，无法救回已经全被排除的解释。
theorem narrowing_fails (see : H → Q → Bool) (old smaller : List H)
    (log : List (Q × Bool)) (sub : ∀ h ∈ smaller, h ∈ old)
    (failed : pool see old log = []) : pool see smaller log = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro h m
  obtain ⟨hs,ok⟩ := (reverse_iff _ _ _ _).mp m
  have bad := (reverse_iff see old log h).mpr ⟨sub h hs,ok⟩
  simp [failed] at bad

-- 新增一支时，旧支可续算；新支须核对旧记录，或用足以代替旧记录的摘要。
theorem reopen (see : H → Q → Bool) (old extra : List H)
    (past fresh : List (Q × Bool)) :
    pool see (old ++ extra) (past ++ fresh) =
      pool see (pool see old past) fresh ++ pool see (pool see extra past) fresh := by
  rw [integrate]
  simp only [pool, List.filter_append]

-- 固定新目标时，检查旧摘要能否直接转用。复用原来的可辨判据。
theorem reuse_iff {Y : Type} (save : List (Q × Bool) → Y)
    (see : H → Q → Bool) (revised : List H) :
    enough (fun log (_ : Unit) => save log) (pool see revised) ↔
    ∀ x y, save x = save y → pool see revised x = pool see revised y := by
  rw [exact_goal]
  constructor
  · intro ok x y eq
    exact ok x y (fun _ => eq)
  · intro ok x y eq
    exact ok x y (eq ())

-- 沿用上文的同起点独立试验。旧假设允许任选起始通道，但排除了故障换路。
def fixedRoutes : List Core := [(false,false),(false,true)]
def oldSave := pool readout fixedRoutes
def faultA : List (Bool × Bool) := [(true,false)]

theorem old_agreement :
    oldSave normal = [(false,false)] ∧ oldSave faultA = oldSave normal ∧
    oldSave (normal ++ alarm) = [] := by decide

-- 两份旧摘要相同且非空。补入完全相同的故障乙记录后，一份可改规则，另一份仍冲突。
theorem different_revision :
    pool readout allC (normal ++ alarm) = [(true,false)] ∧
    pool readout allC (faultA ++ alarm) = [] ∧
    pool readout allC alarm = [(true,false),(false,true)] := by decide

theorem old_summary_loss :
    ¬ enough (fun log (_ : Unit) => oldSave log)
      (fun log => pool readout allC (log ++ alarm)) := by
  intro ok
  have e := (exact_goal _ _).mp ok faultA normal (fun _ => old_agreement.2.1)
  change pool readout allC (faultA ++ alarm) = pool readout allC (normal ++ alarm) at e
  rw [different_revision.1,different_revision.2.1] at e
  contradiction

-- 再正推：每个相容的起点在连续两次故障时先到乙，再回甲。
theorem replay_forward (s : Core) (ok : s ∈ pool readout allC (normal ++ alarm)) :
    readout s true = true ∧ readout (tick s true) true = false := by
  rw [different_revision.1,List.mem_singleton] at ok
  subst s
  decide

end CommonTree
