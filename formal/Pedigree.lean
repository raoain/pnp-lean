import Inheritance

namespace Pedigree

-- 一次固定尺度、选定生成路径的记录。编号只给出拓扑顺序。
-- [] 表示没有可用的生成记录。环境输入另记。不同输入实例各有编号。
structure Book where
  parents : Nat → List Nat
  earlier : ∀ d p, p ∈ parents d → p < d

inductive Path (b : Book) (a : Nat) : Nat → Prop where
  | direct {d} : a ∈ b.parents d → Path b a d
  | extend {p d} : p ∈ b.parents d → Path b a p → Path b a d

theorem ordered {b : Book} {a d : Nat} (h : Path b a d) : a < d := by
  induction h with
  | direct e => exact b.earlier _ _ e
  | extend e _ ih => exact Nat.lt_trans ih (b.earlier _ _ e)

def search (b : Book) (a : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, d => (b.parents d).any fun p => a == p || search b a n p

theorem complete (b : Book) (a n d : Nat) (bound : d ≤ n) :
    search b a n d = true ↔ Path b a d := by
  induction n generalizing d with
  | zero =>
    constructor
    · intro h; contradiction
    · intro h; have := ordered h; omega
  | succ n ih =>
    simp only [search, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨p,h,rfl | h'⟩
      · exact .direct h
      · have := b.earlier _ _ h
        exact .extend h ((ih p (by omega)).mp h')
    · intro h
      cases h with
      | direct e => exact ⟨a,e,Or.inl rfl⟩
      | extend e h' =>
        have := b.earlier _ _ e
        exact ⟨_,e,Or.inr ((ih _ (by omega)).mpr h')⟩

def ancestor (b : Book) (a d : Nat) := search b a d d

-- 同辈比较输入实例集合。相同类型的两束光要有两个编号。
def peers (b : Book) (x y : Nat) :=
  x != y && !(b.parents x).isEmpty &&
  (b.parents x).all (fun p => (b.parents y).contains p) &&
  (b.parents y).all (fun p => (b.parents x).contains p) &&
  !ancestor b x y && !ancestor b y x

theorem independent (b : Book) (x y : Nat) (h : peers b x y = true) :
    ¬ Path b x y ∧ ¬ Path b y x := by
  simp only [peers, Bool.and_eq_true] at h
  exact ⟨fun e => by have := (complete b x y y (by omega)).mpr e; unfold ancestor at h; grind,
         fun e => by have := (complete b y x x (by omega)).mpr e; unfold ancestor at h; grind⟩

-- 所有列出的路线都要求 a，与有一条路线经过 a 分开。空表不作肯定。
def required (routes : List Book) (a d : Nat) :=
  !routes.isEmpty && routes.all (fun b => ancestor b a d)

theorem required_iff (routes : List Book) (a d : Nat) :
    required routes a d = true ↔ routes ≠ [] ∧ ∀ b ∈ routes, Path b a d := by
  simp [required,ancestor,List.all_eq_true,complete]

-- 0,1 两束光，2 基态氢。3,4 是两种候选输出，5 是电离产物组。此表按通道比较，各支均按批计。
-- 6 是抽象后续节点，另一路由 2 直接得到 6，仅测试替代路径。
def sample (alt : Bool) : Book where
  parents
    | 3 => [0,1]
    | 4 => [1,0]
    | 5 => [0,2]
    | 6 => if alt then [2] else [5]
    | _ => []
  earlier := by
    intro d p h
    split at h <;> cases alt <;> simp at h <;> omega

theorem tests :
    peers (sample false) 3 4 = true ∧ peers (sample false) 3 5 = false ∧
    peers (sample false) 0 1 = false ∧ ancestor (sample false) 0 6 = true ∧
    required [sample false,sample true] 0 6 = false ∧
    required [sample false,sample true] 2 6 = true := by decide

-- q 是固定的下游问题，e 为同一时刻未计入该反馈的对照环境。
-- 输入编号指向带有相应属性的记录。none 表示传递机制或条件未给齐。
variable {E Q : Type}
def step (transfer : E → Nat → Option E) (allow : E → Q → Bool) (q : Q) :
    Course.Step E Nat (Bool × Bool) :=
  fun e d => (transfer e d).map fun next => ((allow e q,allow next q),next)

def feedbackChild (b : Book) (a d : Nat) (transfer : E → Nat → Option E)
    (e : E) := ancestor b a d && (transfer e d).isSome

theorem feedback_iff (b : Book) (a d : Nat) (transfer : E → Nat → Option E)
    (allow : E → Q → Bool) (q : Q) (e : E) :
    feedbackChild b a d transfer e = true ↔ Path b a d ∧
      ∃ out next, BranchTree.faces (step transfer allow q) e d out next := by
  unfold feedbackChild ancestor
  rw [Bool.and_eq_true, complete b a d d (Nat.le_refl d)]
  cases h : transfer e d <;> simp [BranchTree.faces,step,h]

def opens (allow : E → Q → Bool) (e next : E) (q : Q) :=
  !allow e q && allow next q

theorem reversal (allow : E → Q → Bool) (e next : E) (q : Q) :
    opens allow e next q = true ↔ allow next q = true ∧ allow e q = false := by
  cases h : allow e q <;> cases k : allow next q <;> simp [opens,h,k]

-- 无量纲整数编码：n 为 nₑ/n₀，w 为 2ω/ω₀。
def propagates (n w : Nat) := decide (4*n < w*w)

theorem closed_band (w : Nat) :
    opens propagates 4 1 w = true ↔ 2 < w ∧ w ≤ 4 := by
  rw [reversal]
  simp only [propagates,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · apply Classical.byContradiction; intro h
      have := Nat.mul_self_le_mul_self (show w ≤ 2 by omega)
      omega
    · apply Classical.byContradiction; intro h
      have := Nat.mul_self_le_mul_self (show 5 ≤ w by omega)
      omega
  · rintro ⟨lo,hi⟩
    have := Nat.mul_self_le_mul_self (show 3 ≤ w by omega)
    have := Nat.mul_self_le_mul_self hi
    omega

-- 情景输入：5 代表累计电离产物，7 为来源未登记的外来贡献。
-- 条件给齐时净增加 3 个密度单位。这个量是指定的对照值。
def density (n d : Nat) : Option Nat :=
  if d == 5 || d == 7 then some (n+3) else none

theorem separate :
    feedbackChild (sample false) 0 5 density 1 = true ∧
    feedbackChild (sample false) 0 7 density 1 = false ∧
    feedbackChild (sample false) 0 3 density 1 = false ∧
    step density propagates 3 1 5 = some ((true,false),4) ∧
    step density propagates 3 1 7 = some ((true,false),4) ∧
    step density propagates 5 1 5 = some ((true,true),4) ∧
    step density propagates 3 1 3 = none := by decide

-- 分开报告来源、反馈和指定问题上的许可改变。
def label (b : Book) (a d : Nat) (transfer : E → Nat → Option E)
    (allow : E → Q → Bool) (q : Q) (e : E) : String :=
  match step transfer allow q e d with
  | none => if ancestor b a d then "有生成路径，反馈待核" else "两项待核"
  | some ((before,after),_) =>
    let origin := if ancestor b a d then "反馈子代" else "有反馈，谱系待核"
    origin ++ (if before == after then "·许可不变" else if after then "·开放" else "·关闭")

def compareCases (w : Nat) :=
  [5,7,3].map fun d => label (sample false) 0 d density propagates w 1

-- 固定 AB。角度只作为环境参数，表中两倍余弦分别取 2、1、0。
def threshold (twiceCos : Int) := compare (2 - twiceCos) 1

theorem angle :
    threshold 2 = .lt ∧ threshold 1 = .eq ∧ threshold 0 = .gt ∧
    ancestor (sample false) 0 1 = false := by decide

-- 即使读到所有频率下的完整传播记录，也无法由它单独识别登记来源。
theorem ambiguous :
    ¬ ∃ classify : (Nat → Option ((Bool × Bool) × Nat)) → Bool,
      ∀ d, classify (fun w => step density propagates w 1 d) =
        ancestor (sample false) 0 d := by
  rintro ⟨f,h⟩
  have same : (fun w => step density propagates w 1 5) =
      (fun w => step density propagates w 1 7) := by rfl
  have bad := (h 5).symm.trans ((congrArg f same).trans (h 7))
  exact (by decide : ancestor (sample false) 0 5 ≠ ancestor (sample false) 0 7) bad

end Pedigree
