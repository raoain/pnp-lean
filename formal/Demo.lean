import CommonTree
open Course

-- 每行都直接计算。改动规则后要重新核对相应命题及报告中的解读。
def receipt (e : Bool) :=
  (AIOrigin.turn AIOrigin.receiptLoop AIOrigin.start (some e)).map
    (fun s => AIOrigin.receiptLoop.judge s.rule s.memory s.reading none)
def showEnd (r : Option Ledger) : String :=
  match r with
  | none => "未通过"
  | some s => s!"余额 {s.1}，负担 {s.2}"

def main : IO Unit := do
  let p := pay a 2
  let q := pay b 2
  let fee := Division.pair (Division.balanced 4) (Division.balanced 4) 6 1
  let base := Division.solo (Division.balanced 4) 6 * 2
  IO.println s!"读回|上一拍回执不同，下一拍没有新指令。两次判断分别为 {receipt false} 和 {receipt true}。"
  IO.println s!"接续|一次性装置第一拍返回 {AIOrigin.oneShot true ()}，沿其后态再走一拍返回 {(AIOrigin.oneShot true ()).bind (fun s => AIOrigin.oneShot s ())}。"
  IO.println s!"继承|两条线当前的承受上限分别为 {limit a} 和 {limit b}。都新增 2 后，甲{showEnd p}，乙{showEnd q}。"
  IO.println s!"纠错|再同时新增 3，甲{showEnd (p.bind (fun s => pay s 3))}，乙{showEnd (q.bind (fun s => pay s 3))}。"
  IO.println s!"维持|旧负担 3，先 1 后 2 至少要带 {Maintenance.need (Lineage.carry 3 [1,2])}，先 2 后 1 至少要带 {Maintenance.need (Lineage.carry 3 [2,1])}。"
  IO.println s!"提问|供给为 2 时两个候选给出 {Questions.income 2 2 2} 和 {Questions.income 2 3 2}，升到 3 后给出 {Questions.income 3 2 3} 和 {Questions.income 3 3 3}。"
  IO.println s!"三角|六步回到中心，储备 0、1、2、3 对应的许可条数为 {[0,1,2,3].map (fun r => BranchTree.paths r 0 6)}。"
  let x := Cooperation.a
  let y := Cooperation.b
  let z := Cooperation.c
  IO.println s!"聚合|三种配对的零成本增益为 {[Cooperation.gain [x,y] 0,Cooperation.gain [x,z] 0,Cooperation.gain [y,z] 0]}，三方联合增益为 {Cooperation.gain [x,y,z] 0}。"
  IO.println s!"分工|单干、原样共享、单方先改、互补完成的净产出为 {[base,fee,base+Lineage.shift,base+Lineage.shared]}。"
  let path := Lineage.shift :: List.replicate 6 Lineage.shared
  IO.println s!"起步|先转岗一拍再合作六拍，净增量 {path.sum}，但起步至少需要 {Maintenance.need path}。"
  IO.println s!"核心|从同一起点分别试正常与故障，固定甲、遇故障换路的甲、固定乙、遇故障换路的乙分别给出 {[(false,false),(true,false),(false,true),(true,true)].map Inheritance.display}。"
  let b := Pedigree.sample false
  IO.println s!"谱系|D、F 同前件且互不依赖 {Pedigree.peers b 3 4}，D、G 仅共享 A，同辈判定 {Pedigree.peers b 3 5}。抽象例中 A 在原路上 {Pedigree.ancestor b 0 6}，加替代路后仍为必经 {Pedigree.required [b,Pedigree.sample true] 0 6}。"
  IO.println s!"反馈|按累计电离、来源未登记、传递未给齐的次序，频率为基准的 1.5 倍时 {Pedigree.compareCases 3}，2.5 倍时 {Pedigree.compareCases 5}。"
  let logs := [[], CommonTree.normal, CommonTree.normal ++ CommonTree.normal, CommonTree.normal ++ CommonTree.alarm, CommonTree.normal ++ [(false,true)]]
  let survivors := logs.map fun l => CommonTree.pool Inheritance.readout CommonTree.allC l
  IO.println s!"合并|空记录、正常走甲、重复正常走甲、正常甲加故障乙、正常甲加正常乙，候选数为 {survivors.map List.length}。各组有无相容候选 {logs.map (fun l => CommonTree.allC.any (CommonTree.verify Inheritance.readout l))}。"
  IO.println s!"代价|正常走甲后，两项候选的当前通道为 {CommonTree.saved.map (fun x => x.2.toNat)}，换路规则为 {CommonTree.saved.map (fun x => x.1.toNat)}。完整区分四个起点的示例树深为 {CommonTree.depth CommonTree.identify}。"
