import Std

/- 每人拥有同一套可选能力。s 是各自不重叠的供给，k 是整组每窗成本。
   两路共用，效率取一。函数形式与 Cooperation.output 的三路取小一致。 -/
namespace Division

structure Profile where
  t : Rat
  m : Rat

def solo (x : Profile) (s : Rat) := min x.t (min x.m s)

def pair (x y : Profile) (s k : Rat) :=
  min (x.t+y.t) (min (x.m+y.m) (s+s)) - k

-- p 限制每人能同时做到的两项水平。b 限制其总能力。
def allowed (b p : Rat) (x : Profile) :=
  0 ≤ x.t ∧ 0 ≤ x.m ∧ x.t+x.m ≤ b ∧ min x.t x.m ≤ p

def balanced (p : Rat) : Profile := ⟨p,p⟩
def left (b : Rat) : Profile := ⟨b,0⟩
def right (b : Rat) : Profile := ⟨0,b⟩

theorem attainable (b p : Rat) (hp : 0 ≤ p) (hb : p+p ≤ b) :
    allowed b p (balanced p) ∧ allowed b p (left b) ∧ allowed b p (right b) := by
  simp only [allowed,balanced,left,right]
  grind

theorem solo_best (b p s : Rat) (x : Profile) (hx : allowed b p x) :
    solo x s ≤ solo (balanced p) s ∧ solo (balanced p) s = min p s := by
  unfold allowed at hx
  simp only [solo, balanced]
  grind

theorem same_profile (x : Profile) (s k : Rat) :
    pair x x s k = solo x s + solo x s - k := by
  have twice (a b : Rat) : min (a+a) (b+b) = min a b + min a b := by
    simp only [Rat.min_def]
    split <;> split <;> grind
  unfold pair solo
  rw [twice x.m s, twice x.t (min x.m s)]

theorem pair_best (b p s k : Rat) (x y : Profile)
    (hx : allowed b p x) (hy : allowed b p y) :
    pair x y s k ≤ pair (left b) (right b) s k ∧
    pair (left b) (right b) s k = min b (s+s) - k := by
  unfold allowed at hx hy
  simp only [pair,left,right]
  grind

-- 同一可行集合，两人独立达到最优值后，是否存在更好的联合配置？
theorem advantage (b p s k : Rat) (hp : 0 ≤ p) (hb : p+p ≤ b) (hk : 0 ≤ k) :
    (∃ x y, allowed b p x ∧ allowed b p y ∧
       solo (balanced p) s + solo (balanced p) s < pair x y s k) ↔
       p+p+k < b ∧ p+p+k < s+s := by
  have ha := attainable b p hp hb
  have hs := (solo_best b p s _ ha.1).2
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have ht := pair_best b p s k x y hx hy
    grind
  · intro h
    refine ⟨left b,right b,ha.2.1,ha.2.2,?_⟩
    have ht := (pair_best b p s k _ _ ha.2.1 ha.2.2).2
    grind

-- 只改变一方，另一方维持平衡时，没有严格的总产出改善。
theorem one_change (b p s k : Rat) (x : Profile) (hx : allowed b p x)
    (hk : 0 ≤ k) :
    pair x (balanced p) s k ≤ solo (balanced p) s + solo (balanced p) s := by
  unfold allowed at hx
  simp only [pair,solo,balanced]
  grind

-- 同一确定性更新，交换同伴的位置时也交换视角。相同起点和同一输入不会分开。
def evolve {S I : Type} (f : S → S → I → S) (x y : S) : List I → S × S
  | [] => (x,y)
  | i :: is => evolve f (f x y i) (f y x i) is

theorem symmetry {S I : Type} (f : S → S → I → S) (x : S) (is : List I) :
    (evolve f x x is).1 = (evolve f x x is).2 := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => exact ih (f x x i)

theorem example_values :
    solo (balanced 4) 6 + solo (balanced 4) 6 = 8 ∧
    pair (balanced 4) (balanced 4) 6 1 = 7 ∧
    pair (left 10) (balanced 4) 6 1 = 3 ∧
    pair (left 10) (right 10) 6 1 = 9 ∧
    pair (left 10) (right 10) 4 1 = 7 := by decide +kernel
end Division
