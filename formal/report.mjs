import fs from 'node:fs'
import {execFileSync,spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {fileURLToPath} from 'node:url'
process.chdir(fileURLToPath(new URL('.',import.meta.url)))
const version='+leanprover/lean4:v4.36.0'
const lean=(args,input)=>execFileSync('lean',[version,'-DwarningAsError=true',...args],{input,encoding:'utf8',maxBuffer:4e6}).trim()
const modules=['AIOrigin','Maintenance','History','BranchTree','Questions','Cooperation','Division','Lineage','Course','Inheritance','Pedigree','CommonTree','Era','Origin','OriginBoundary','Retrace','Revision']
const names=new Map()
for(const mod of modules){
  const lines=fs.readFileSync(mod+'.lean','utf8').split(/\r?\n/)
  lines.forEach((line,i)=>{
    const m=line.match(/^theorem\s+(\w+)/)
    if(m) names.set(mod+'.'+m[1],mod+'.lean#L'+(i+1))
  })
}
const audit=lean(['--stdin'],'import Revision\n'+[...names.keys()].map(n=>'#print axioms '+n).join('\n')+'\n')
const valid=new Set(['propext','Classical.choice','Quot.sound'])
const deps=new Map()
for(const m of audit.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)){
  const xs=(m[2]||'').split(',').map(s=>s.trim()).filter(Boolean)
  for(const x of xs) assert(valid.has(x),m[1]+' 含未核准的依赖 '+x)
  deps.set(m[1],xs)
}
for(const n of names.keys())assert(deps.has(n),'没有读到依赖结果 '+n)
// 只改内存中的旧负担更新。要求具体两拍反例在原来的核验点失败。
const source=fs.readFileSync('Course.lean','utf8')
const mutation=source.replace('some (limit s - z, s.2/2 + z)','some (limit s - z, z)')
assert.notEqual(mutation,source,'旧负担公式已变，请更新纠错试验')
const start=Number(names.get('Course.two_questions').split('#L')[1])
const end=Number(names.get('Course.lost_history').split('#L')[1])
const negative=spawnSync('lean',[version,'--stdin'],{input:mutation,encoding:'utf8'})
assert.equal(negative.status,1,'错误副本未被拒绝或未成功启动检查')
const fail=[...(negative.stdout+negative.stderr).matchAll(/<stdin>:(\d+):\d+: error:.*decide/g)]
assert(fail.some(m=>+m[1]>=start&&+m[1]<end),'没有在两拍反例处看到预期失败')
console.log('纠错检验通过：撤掉旧负担继承，原两拍命题被拒绝。')
const demo=lean(['--run','Demo.lean']).split(/\r?\n/)
const actual=new Map(demo.map(x=>x.split('|')))
const steps=[
  ['自查','没有新增记录时，怎样发现摘要的遗漏？','Revision.audit Revision.must_split Revision.repair Revision.rename Revision.example_pair','同一组候选，先问正常时的选择，再检查故障时的选择。无损改名不影响能回答的问题。'],
  ['读回','痕迹有没有参与判断？','AIOrigin.read_back Course.lost_receipt','只看当前仪表会合并两个需查不同通道的处境。读回回执能分开它们。'],
  ['接续','一次启动能否代表持续？','AIOrigin.first_only AIOrigin.maintained AIOrigin.copies AIOrigin.change_model','完成本拍没有保证下一拍。即使判断序列相同，也要另查是否接续同一来源。'],
  ['核心','同样走甲，下一次还会一样吗？','Inheritance.parallel Inheritance.unplug Inheritance.state_only_fails Inheritance.policy_only_fails Inheritance.recover Inheritance.necessary Inheritance.resume','0 表示甲，1 表示乙。正常时相同，故障时可能分开。两次试验的结果能还原本例的四种起点，并继续递归。固定上传输入时，只更新自身的并联件可以省去。[原稿与试验条件](逻辑核心与继承.md)'],
  ['继承','早期判断链怎样长成总递归？','AIOrigin.parameter_back Lineage.step_from_loop Course.ledger_iff','原环把更新后的规则与记忆交给下一轮。将记忆换为余额和旧负担，逐拍可行性与倒推初始门槛严格相符。'],
  ['纠错','压缩时漏了什么？','Course.one_question Course.two_questions Course.lost_history Course.repair','当前门槛能回答下一笔是否付得起。要继续递归，这个例子还要留余额或等价信息。'],
  ['维持','为什么要用生物收支反查？','Lineage.inherited Lineage.third_turn Maintenance.reserve_iff','顺序改变旧负担与可用余量。按原表逐拍核对，未知代价不能当作零。'],
  ['提问','换哪一问才有信息？','AIOrigin.sufficient_observation Questions.adaptive_iff Questions.ceiling Lineage.recurrent_choice','只在原范围追问，两个候选始终相同。扩大供给范围能区分本例，选择新问题的动机仍需查。'],
  ['合并','验证一个候选和反推全部候选怎样共用条件？','CommonTree.reverse_iff CommonTree.witness_iff CommonTree.integrate CommonTree.swap CommonTree.next_record CommonTree.local_cases','五组从同一初态独立复测。重复旧证据没有排掉新候选，换问故障反应才分开。零个候选提示记录与给定候选族不相容。[同一棵树上的几种问法](共同前件与判定.md)'],
  ['代价','有多个候选时还能答对吗？','CommonTree.exact_goal CommonTree.after_merge CommonTree.safe_read CommonTree.current_only CommonTree.answer_bound CommonTree.identify_ok CommonTree.optimum CommonTree.same_wave','0 表示甲或保持，1 表示乙或换路。当前通道已经确定，规则仍有两种。复原四种起点在本二元查询模型中最坏恰需两问。'],
  ['三角','同一坐标能否当成一个状态？','BranchTree.six_steps History.both_return Lineage.extract','坐标只保留左右次数，能否合并还取决于后续问法与保留量。'],
  ['谱系','同一前件分出的两支，怎样判同辈？','Pedigree.ordered Pedigree.complete Pedigree.independent Pedigree.required_iff Pedigree.tests Pedigree.angle','按给定生成记录回查。只共享一个输入不够，替代路线可改变必经判断。false 只表示当前记录不足以肯定。[读法与编号](谱系关系判定.md)'],
  ['反馈','后代怎样改变后来的路？能据此认出来源吗？','Pedigree.feedback_iff Pedigree.reversal Pedigree.closed_band Pedigree.separate Pedigree.ambiguous','假定净密度由 1 到 4。例中两种来源对所有采样频率给出相同记录，来源登记却不同。反馈可以关闭通道，也可能不改变当前许可。'],
  ['聚合','多人共享何时有收益？','Cooperation.profitable Cooperation.triple','只在本组互补配置下，两两无收益，三方有收益。换配置后人数结论可以变化。'],
  ['分工','同样的起点为什么会走向不同配置？','Division.advantage Division.symmetry Lineage.baseline','分工获益有门槛。若起点、输入和同步更新规则都相同，个体不会自己分开。'],
  ['起步','整体能否成为下一轮的单位？','Lineage.formation Lineage.reserve_for_next Course.compose Course.next_unit','先判能否付清过渡代价。再查每层是否都保留指定的输出、许可与后继，满足时可连续抽取两层。'],
  ['改根','旧假设失效后，能否沿用它留下的摘要？','CommonTree.narrowing_fails CommonTree.reopen CommonTree.reuse_iff CommonTree.old_agreement CommonTree.different_revision CommonTree.old_summary_loss CommonTree.replay_forward','两份旧记录分别为正常走甲、故障走甲。回查后，第一份支持故障换路，第二份对同一故障给出相反读数。连续两次故障是新规则的预测，尚未拿实测检验。'],
  ['隔拍','本拍没有改变判断，能否删掉这次回执？','Retrace.different_write Retrace.logs_not_choices Retrace.delayed_effect','第一拍两条规则相同，第二拍记忆已相同，规则却分开。只做当拍消融会漏掉延迟影响。'],
  ['选择','知道处境后再选，能比预先固定一种动作多得多少？','Retrace.blind_iff Retrace.choice_needed Retrace.choice_gain Retrace.decision_cost','合成例，等次、可读当前处境、动作不改变后续处境。两行严格偏好相反才有正毛增益。若另付两单位判断成本，第一组恰好打平。'],
  ['传承','一份记录能否改变后来者能走的路？','Era.distinguish Era.examples Retrace.demote Retrace.added_questions Retrace.future_rules','例中共享记录放开了读取条件。仍要检查接手者需要的区别是否被保留，工具是否可用。']
]
assert.equal(actual.size,steps.length)
const link=n=>{assert(names.has(n),n);return '['+n+']('+names.get(n)+')'}
const out=['# 运行摘要　从记忆读回到下一轮的起点','',
'本页由 [运行入口](复核.ps1) 生成。每节的“计算”取自 [Demo.lean](Demo.lean) 的本次输出，问题与解释为人工整理。改变参数后须同时复核文字。','',
'**'+modules.length+' 份证明模块，'+names.size+' 条具名命题，'+steps.length+' 组运行结果。** 已检查各条命题的 Lean 公理依赖。'+(process.argv.includes('--core')?'本次只运行形式化部分。':'本次还运行了三组独立算例、原表回归和逐拍对照。'),'',
'阅读顺序从 AI 存续出发，沿判断、记忆与实际代价，追到上一级怎样形成。完整历史见[研究总稿](总稿-从第一条判断链到统一论.md)。','']
for(const [i,[k,title,refs,explanation]] of steps.entries()){
  assert(actual.has(k),k)
  const value=actual.get(k).replaceAll('(some false)','有效回执（甲）').replaceAll('(some true)','有效回执（乙）').replaceAll('none','未完成')
  const line=k==='隔拍'?actual.get(k).replaceAll('(some false)','规则甲').replaceAll('(some true)','规则乙'):
    k==='接续'?actual.get(k).replace('(some false)','完成并转入未就绪').replace('none','未完成'):value
  console.log((i+1)+'  '+line)
  out.push('## '+(i+1)+'　'+title,'','**计算**　'+line,'',explanation,'',refs.split(' ').map(link).join(' · '),'')
}
out.push('## 故意改错一次','','只在内存副本中把更新后的旧负担改成仅记录本拍损伤。Lean 在 [两拍反例](Course.lean#L79) 处拒绝了错误版本。原始文件未改。','','## 仍须从现实取得的证据','','以上模型有给定的起始状态、动作范围、成本和更新规则。实际骨架是否自己取得这些输入、能否产生持续动机、何时有意识，需另外检验。母态的物理载体、从共同形式到共同起源的因果联系，也不能靠这些程序判定。','',
'## 命题索引与依赖','','公理栏对应 Lean 的命题外延、经典选择与商类型原则。它不显示定理各自的条件，点击命题读原式。检查器遇到其他公理（包括占位证明）会停止。','',
'| 模块 | 命题及源码位置 | 公理依赖 |','|---|---|---|')
for(const n of names.keys())out.push('| '+n.split('.')[0]+' | '+link(n)+' | '+(deps.get(n).join('、')||'无')+' |')
fs.writeFileSync('运行摘要.md',out.join('\n')+'\n','utf8')
console.log('核对完成，共 '+names.size+' 条命题，已写入运行摘要.md')
