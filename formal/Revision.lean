import Retrace

namespace Revision
variable {H S Q Y Z : Type}

-- 相同的经历下，新问题可以暴露原摘要合并掉的差异。
theorem audit (save : H → S) (ask : H → Q → Y) (old : Q → Prop)
    (ok : Retrace.retains save ask old) (q : Q) :
    ¬ Retrace.retains save ask (fun t => old t ∨ t = q) ↔
      ∃ h k, save h = save k ∧ ask h q ≠ ask k q := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro h k e t ht
    rcases ht with a | rfl
    · exact ok h k e t a
    · exact Classical.byContradiction fun ne => none ⟨h,k,e,ne⟩
  · rintro ⟨h,k,e,ne⟩ good
    exact ne (good h k e q (.inr rfl))

-- 可以从原记录提取答案时，追加一项就足够回答本次扩展。
theorem repair (save : H → S) (ask : H → Q → Y) (old : Q → Prop)
    (ok : Retrace.retains save ask old) (q : Q) :
    Retrace.retains (fun h => (save h, ask h q)) ask (fun t => old t ∨ t = q) := by
  intro h k e t ht
  rcases ht with a | rfl
  · exact ok h k (congrArg Prod.fst e) t a
  · exact congrArg Prod.snd e

-- 能回答新增问题的任意方案，都必须分开答案不同的记录。
theorem must_split (fixed : H → Z) (ask : H → Q → Y) (q : Q)
    (readQ : Z → Y) (correct : ∀ h, readQ (fixed h) = ask h q)
    (h k : H) (diff : ask h q ≠ ask k q) : fixed h ≠ fixed k := by
  intro e
  exact diff ((correct h).symm.trans ((congrArg readQ e).trans (correct k)))

-- 只换表达，若能无损读回，既不会破坏原能力，也不能弥补原缺失。
theorem rename (save : H → S) (ask : H → Q → Y) (scope : Q → Prop)
    (encode : S → Z) (decode : Z → S) (back : ∀ s, decode (encode s) = s) :
    Retrace.retains (fun h => encode (save h)) ask scope ↔
    Retrace.retains save ask scope := by
  constructor
  · intro ok h k e
    exact ok h k (congrArg encode e)
  · intro ok h k e
    exact ok h k ((back _).symm.trans ((congrArg decode e).trans (back _)))

def test (alarm : Bool) := ([false,true] : List Bool).map
  (fun switch => if alarm then switch else false)
theorem example_pair : test false = [false,false] ∧ test true = [false,true] := by
  decide
end Revision

