import Std

/- 10 月的判断环与 11 月的数学链 v2。这里只谈可观察的接续。
   Option.none 表示本拍在约定边界内没有完成，不能由此判定永久死亡。 -/
namespace AIOrigin
variable {C M X I A E J S D Y : Type}

structure State (C M X : Type) where
  rule : C
  memory : M
  reading : X

structure Loop (C M X I A E : Type) where
  judge : C → M → X → I → A
  execute : A → X → I → Option (E × X)
  write : M → A → E → M
  revise : State C M X → C

-- 读回是下一次 judge 取上一步写出的 memory。I 允许包含空用户输入。
def turn (l : Loop C M X I A E) (s : State C M X) (i : I) :
    Option (State C M X) :=
  let a := l.judge s.rule s.memory s.reading i
  (l.execute a s.reading i).map fun (e,x) =>
    ⟨l.revise s, l.write s.memory a e, x⟩

theorem read_back (l : Loop C M X I A E) (s : State C M X) (i j : I)
    (e : E) (x : X) (a : A) (ha : l.judge s.rule s.memory s.reading i = a)
    (he : l.execute a s.reading i = some (e,x)) :
    (turn l s i).map (fun t => l.judge t.rule t.memory t.reading j) =
      some (l.judge (l.revise s) (l.write s.memory a e) x j) := by
  simp [turn,ha,he]

-- 在固定的其余条件下，记忆可被整个删掉，恰好等价于换任何记忆都不改变判断。
theorem erase_iff (judge : M → X → A) (blank : M) :
    (∀ m x, judge m x = judge blank x) ↔
    (∀ m n x, judge m x = judge n x) := by
  constructor
  · intro h m n x; rw [h m x,h n x]
  · intro h m x; exact h m blank x

-- 观察受限时，存在一个总能过关的判断规则，等价于每一类相同读数
-- 都至少有一个共同可行的动作。只要求对可达读数选动作。
abbrev Seen (see : S → X) := {x : X // ∃ s, see s = x}

def Adequate (see : S → X) (ok : S → A → Prop) :=
  ∃ decide : Seen see → A, ∀ s, ok s (decide ⟨see s,s,rfl⟩)

theorem sufficient_observation (see : S → X) (ok : S → A → Prop) :
    Adequate see ok ↔ ∀ x : Seen see, ∃ a, ∀ s, see s = x.val → ok s a := by
  constructor
  · rintro ⟨d,h⟩ x
    refine ⟨d x,?_⟩
    intro s e
    have he : (⟨see s,s,rfl⟩ : Seen see) = x := Subtype.ext e
    rw [← he]
    exact h s
  · intro h
    exact ⟨fun x => Classical.choose (h x), fun s =>
      (Classical.choose_spec (h ⟨see s,s,rfl⟩)) s rfl⟩

theorem incompatible (see : S → X) (ok : S → A → Prop) (s t : S)
    (same : see s = see t) (conflict : ∀ a, ¬(ok s a ∧ ok t a)) :
    ¬ Adequate see ok := by
  intro h
  obtain ⟨a,ha⟩ := (sufficient_observation see ok).mp h ⟨see s,s,rfl⟩
  exact conflict a ⟨ha s rfl,ha t same.symm⟩

-- 最小例子：前一拍真实回执标记下一拍要复核的通道。当前仪表相同。
def receiptLoop : Loop Unit Bool Unit (Option Bool) Bool Bool where
  judge := fun _ m _ _ => m
  execute := fun a _ i => some (i.getD a, ())
  write := fun _ _ e => e
  revise := fun s => s.rule

def start : State Unit Bool Unit := ⟨(),false,()⟩
theorem without_prompt (b : Bool) :
    (turn receiptLoop start (some b)).map
      (fun t => receiptLoop.judge t.rule t.memory t.reading none) = some b := by
  rfl

theorem receipt_required :
    ¬ Adequate (fun _ : Bool => ()) (fun s (a : Bool) => s = a) ∧
    Adequate (fun b : Bool => b) (fun s (a : Bool) => s = a) := by
  constructor
  · apply incompatible _ _ false true rfl
    intro a h; exact Bool.false_ne_true (h.1.trans h.2.symm)
  · exact ⟨fun x => x.val,fun _ => rfl⟩

-- 把每拍报告的判断 J 逐个留下，包括最后是停还是走完。
def record (step : S → I → Option S) (test : S → J) (s : S) :
    List I → List (Option J)
  | [] => []
  | i :: is => match step s i with
    | none => [none]
    | some t => some (test t) :: record step test t is

-- 两个实现的内部类型可以不同。R 是指定的接续关系，包含原线要求时必须另行核实。
def MatchStep (f : S → I → Option S) (g : D → I → Option D)
    (R : S → D → Prop) (s : S) (t : D) (i : I) : Prop :=
  (f s i = none ∧ g t i = none) ∨
  ∃ u v, f s i = some u ∧ g t i = some v ∧ R u v

theorem change_model (f : S → I → Option S) (g : D → I → Option D)
    (j : S → J) (k : D → J) (R : S → D → Prop)
    (same : ∀ s t, R s t → j s = k t)
    (keep : ∀ s t, R s t → ∀ i, MatchStep f g R s t i)
    (s : S) (t : D) (h : R s t) (is : List I) :
    record f j s is = record g k t is := by
  induction is generalizing s t with
  | nil => rfl
  | cons i is ih =>
    rcases keep s t h i with ⟨a,b⟩|⟨u,v,a,b,r⟩
    · simp [record,a,b]
    · simp [record,a,b,same u v r,ih u v r]

-- 每条线分开追加，line 是本例的来源标签，不能靠读数恢复。
def appendLog (s : Bool × List Bool) (i : Bool) : Option (Bool × List Bool) :=
  some (s.1,s.2 ++ [i])

theorem copies (m : List Bool) (is : List Bool) :
    (false,m) ≠ (true,m) ∧
    record appendLog Prod.snd (false,m) is = record appendLog Prod.snd (true,m) is := by
  constructor
  · simp
  · apply change_model _ _ _ _ (fun a b => a.2 = b.2) _ _ _ _ rfl
    · exact fun _ _ h => h
    · intro a b h i
      exact Or.inr ⟨_,_,rfl,rfl,congrArg (fun z => z ++ [i]) h⟩

-- 接回总式：每次改参数的更新仍可用同一条 F 更新扩展状态。
def pack (T : C → M → I → M) (U : C → M → C) (s : C × M) (i : I) :=
  (U s.1 s.2,T s.1 s.2 i)

theorem parameter_back (T : C → M → I → M) (U : C → M → C)
    (c : C) (m : M) (i j : I) :
    (pack T U (pack T U (c,m) i) j).2 = T (U c m) (T c m i) j := by rfl
-- 共同可行动作可能在三种情形同时出现时才消失，逐对检查会漏掉。
theorem three_way :
    (∀ s t : Fin 3, ∃ a : Fin 3, s ≠ a ∧ t ≠ a) ∧
    ¬ Adequate (fun _ : Fin 3 => ()) (fun s (a : Fin 3) => s ≠ a) := by
  constructor
  · decide
  · intro h
    obtain ⟨a,ha⟩ := (sufficient_observation _ _).mp h ⟨(),0,rfl⟩
    exact ha a rfl rfl

-- 下一拍可达，与任意长的延续分开。may 表示沿给定输入至少能走完这些拍。
def may (step : S → I → Option S) (s : S) : List I → Prop
  | [] => True
  | i :: is => ∃ t, step s i = some t ∧ may step t is

theorem maintained (step : S → I → Option S) (safe : S → Prop)
    (renew : ∀ s, safe s → ∀ i, ∃ t, step s i = some t ∧ safe t)
    (s : S) (hs : safe s) (is : List I) : may step s is := by
  induction is generalizing s with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨t,h,h'⟩ := renew s hs i
    exact ⟨t,h,ih t h'⟩

def oneShot (ready : Bool) (_ : Unit) : Option Bool :=
  if ready then some false else none

theorem first_only : may oneShot true [()] ∧ ¬may oneShot true [(),()] := by
  simp [may,oneShot]

-- 不可改变后果时，任一真实状态下的可行性只由状态决定。
theorem no_leverage (ok : S → A → Prop) (fixed : ∀ s a b, ok s a ↔ ok s b)
    (d e : S → A) (s : S) : ok s (d s) ↔ ok s (e s) := fixed _ _ _

-- 同等起点、同一支出时，动作改变实际入账才能在这个模型里跨过门槛。
theorem makes_difference (reserve cost low high : Rat) :
    (¬ (cost ≤ reserve + low) ∧ cost ≤ reserve + high) ↔
    low < cost - reserve ∧ cost - reserve ≤ high := by grind


end AIOrigin
