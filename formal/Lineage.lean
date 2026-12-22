import AIOrigin
import Maintenance
import BranchTree
import History
import Questions
import Cooperation
import Division

/- 从原环推出通用的记录方式。各节调用原文件，未增设统一的物理常数。 -/
namespace Lineage
variable {S I O Q C M X A E : Type}

-- 先有实际的判断环和更新，才选定哪些输出要保留。
def labelled (l : AIOrigin.Loop C M X I A E) (s : AIOrigin.State C M X) (i : I) :=
  (AIOrigin.turn l s i).map fun t => (l.judge s.rule s.memory s.reading i,t)

theorem step_from_loop (l : AIOrigin.Loop C M X I A E) (s : AIOrigin.State C M X) (i : I) :
    (labelled l s i).map Prod.snd = AIOrigin.turn l s i := by
  unfold labelled
  cases AIOrigin.turn l s i <;> rfl

-- 抽掉具体名称和内部细节后，何时可得到自己能递归的分域规则？
theorem extract (p : S → Q) (step : S → I → Option (O × S)) :
    (∃ F : Q → I → Option (O × Q), ∀ s i,
      F (p s) i = BranchTree.view p (step s i)) ↔
    ∀ s t, p s = p t → ∀ xs,
      BranchTree.trace p step s xs = BranchTree.trace p step t xs :=
  (BranchTree.factor_iff p step).symm.trans (BranchTree.trace_iff p step)

-- 两段同格，恰好在允许的一切有限后续试验中给相同记录。
-- 即使可以根据每次实验结果选择下一种输入序列，也无法绕过此条件。
theorem adaptive_extract (p : S → Q) (step : S → I → Option (O × S)) :
    BranchTree.LocalRule p step ↔ ∀ s t, p s = p t → ∀ ask n,
      Questions.run (BranchTree.trace p step) ask s [] n =
      Questions.run (BranchTree.trace p step) ask t [] n := by
  rw [BranchTree.trace_iff]
  constructor
  · intro h s t e
    exact (Questions.adaptive_iff _ s t).mp (h s t e)
  · intro h s t e
    exact (Questions.adaptive_iff _ s t).mpr (h s t e)

-- 增加观测保留旧线：原来可选的动作仍可用，条件是观察免费且未改变可行性。
theorem keep_policy (p : S → Q) (extra : S → X) (ok : S → A → Prop)
    (h : AIOrigin.Adequate p ok) :
    AIOrigin.Adequate (fun s => (p s, extra s)) ok := by
  obtain ⟨d,hd⟩ := h
  let forget (x : AIOrigin.Seen (fun s => (p s, extra s))) : AIOrigin.Seen p :=
    ⟨x.val.1, by obtain ⟨s,e⟩ := x.property; exact ⟨s,congrArg Prod.fst e⟩⟩
  exact ⟨fun x => d (forget x),hd⟩

-- 把 AI 的接续要求写成分域的过关关系，再从实际所求反推需要的读数。
theorem choose_for_continuity (p : S → Q) (act : S → A → Option S) (safe : S → Prop) :
    AIOrigin.Adequate p (fun s a => ∃ t, act s a = some t ∧ safe t) ↔
    ∀ x : AIOrigin.Seen p, ∃ a, ∀ s, p s = x.val → ∃ t, act s a = some t ∧ safe t :=
  AIOrigin.sufficient_observation _ _

-- 单体配置与联合输出使用同一组输运、转化、供给上限。
def caps (x : Division.Profile) (s : Rat) : Cooperation.UnitCaps := ⟨x.t,x.m,s⟩

theorem output_link (x y : Division.Profile) (s k : Rat) :
    Division.pair x y s k =
    Cooperation.output (Cooperation.group [caps x s,caps y s]) - k := by
  simp only [Division.pair,Cooperation.output,Cooperation.group,Cooperation.total,caps,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

-- 03 是给定配置的共享收益，04 比较换过配置前后的产出，不能把两者相加。
theorem baseline (x y : Division.Profile) (s k : Rat) :
    Cooperation.gain [caps x s,caps y s] k =
      Division.pair x y s k - (Division.solo x s + Division.solo y s) := by
  rw [output_link]
  unfold Cooperation.gain
  have h : Cooperation.total [caps x s,caps y s] Cooperation.output =
      Division.solo x s + Division.solo y s := by
    simp only [Cooperation.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Rat.add_zero]
    rfl
  rw [h]
  grind

-- 社会分配或协作后每窗真正留下的净额，回到最初的储备问题。
def net (x y : Division.Profile) (s k bill : Rat) :=
  Division.pair x y s k - bill

theorem pass_to_next (r : Rat) (past future : List Rat) :
    Maintenance.feasible r (past ++ future) ↔
      Maintenance.need past ≤ r ∧ Maintenance.need future ≤ r + past.sum := by
  rw [History.join,Maintenance.reserve_iff,Maintenance.reserve_iff]

-- 上一稿的 8、3、9 串成一条历史，采用合计收支且可共用储备的假设。
def shift := net (Division.left 10) (Division.balanced 4) 6 1 8
def shared := net (Division.left 10) (Division.right 10) 6 1 8

theorem formation :
    let path := [shift,shared,shared,shared,shared,shared,shared]
    shift = -5 ∧ shared = 1 ∧ path.sum = 1 ∧ Maintenance.need path = 5 ∧
      Maintenance.need [shared,shared,shared,shared,shared,shared] = 0 := by
  decide +kernel

-- 已有原线保持，另设下一支要先付 h。只证明储备关，不预设新支一定诞生。
theorem surplus (r d h : Rat) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    Maintenance.feasible r [d,-h] ↔ h ≤ r+d := by
  simp only [Maintenance.feasible]
  grind
-- 给定可接续状态范围，读数足以选到保住下一拍的动作，则同一策略能递归接任意有限拍。
-- S 本身仅取合格状态。act 返回 none 表示原线此次未接回，some t 仍在范围内。
theorem recurrent_choice (p : S → Q) (act : S → A → Option S)
    (common : ∀ x : AIOrigin.Seen p, ∃ a, ∀ s, p s = x.val →
      ∃ t, act s a = some t) :
    ∃ d : AIOrigin.Seen p → A, ∀ s (is : List Unit),
      AIOrigin.may (fun t _ => act t (d ⟨p t,t,rfl⟩)) s is := by
  obtain ⟨d,hd⟩ := (AIOrigin.sufficient_observation p
    (fun s a => ∃ t, act s a = some t)).mpr common
  refine ⟨d,fun s is => AIOrigin.maintained _ (fun _ => True) ?_ s trivial is⟩
  intro t _ _
  obtain ⟨u,hu⟩ := hd t
  exact ⟨u,hu,trivial⟩

-- 在同一窗已经换算为可使用的供给量后，跨到三路取小和恢复支。
-- 不为物理或化学过程补造转换。未知转化仍是 none。
def available (amount : Option Rat) (toUsable : Rat → Option Rat) :=
  amount.bind toUsable

theorem missing (f : Rat → Option Rat) : available none f = none := rfl

def after (x : Cooperation.UnitCaps) (daily loss old eta damage : Rat) :=
  Cooperation.output x - daily - loss - ((1-eta)*old + damage)

theorem domain_link (x : Cooperation.UnitCaps) (daily loss old eta damage : Rat) :
    (0 ≤ damage ∧ 0 ≤ after x daily loss old eta damage) ↔
     0 ≤ damage ∧ damage ≤ Cooperation.output x - daily - loss - (1-eta)*old :=
  Maintenance.damage_iff _ _ _ _

-- 沿用原表的给定进项，三路没有重复计入。两笔独立结算的例值，再作为已知净变化比较次序。
theorem domain_example :
    let net := (10-6-1 : Rat)
    let d := fun z : Rat => net - ((1-1/2)*3+z)
    d 1 = 1/2 ∧ d 2 = -1/2 ∧
    Maintenance.need [d 1,d 2] = 0 ∧ Maintenance.need [d 2,d 1] = 1/2 := by
  decide +kernel
-- 同一条线则须把这拍的恢复额记入下一拍。净日常 3，η=1/2。
def carry (old : Rat) : List Rat → List Rat
  | [] => []
  | z::zs =>
    let now := (1-1/2)*old+z
    (3-now)::carry now zs

theorem inherited :
    carry 3 [1,2] = [1/2,-1/4] ∧ carry 3 [2,1] = [-1/2,1/4] ∧
    Maintenance.need (carry 3 [1,2]) = 0 ∧
    Maintenance.need (carry 3 [2,1]) = 1/2 := by decide +kernel
theorem third_turn :
    let a := carry 3 [1,2]
    let b := carry 3 [2,1]
    a.sum = 1/4 ∧ 1/2 + b.sum = 1/4 ∧
    Maintenance.need (carry 3 [1,2,7/4]) = 1/8 ∧
    Maintenance.need (carry 3 [2,1,7/4]) = 1/2 := by decide +kernel

theorem reserve_for_next (r d h : Rat) (future : List Rat) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    Maintenance.feasible r (d :: -h :: future) ↔
      h + Maintenance.need future ≤ r+d := by
  rw [Maintenance.feasible,Maintenance.feasible,Maintenance.reserve_iff]
  have := History.nonneg future
  grind
end Lineage
