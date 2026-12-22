import assert from "node:assert/strict"

// 直接从每个连续区间求缺口，与摘要递归、逐拍模拟交叉核对。
const sum = a => a.reduce((s,d) => s+d,0)
function scan(a) {
  let H=0,T=0,M=0
  for(let i=0;i<a.length;i++) {
    let s=0
    for(let j=i;j<a.length;j++) {
      s+=a[j]
      if(i===0) H=Math.max(H,-s)
      if(j===a.length-1) T=Math.max(T,-s)
      M=Math.max(M,-s)
    }
  }
  return [H,sum(a),T,M]
}
function join([h,d,t,m],[H,D,T,M]) {
  return [Math.max(h,H-d),d+D,Math.max(T,t-D),Math.max(m,M,t+H)]
}
function step(a,c,r) {
  for(const d of a) {
    r=Math.min(c,r+d)
    if(r<0) return null
  }
  return r
}
function* words(n,alphabet) {
  if(!n) {yield [];return}
  for(const a of words(n-1,alphabet)) for(const x of alphabet) yield [...a,x]
}
let histories=0,splices=0,cases=0
for(let n=0;n<=6;n++) for(const a of words(n,[-2,-1,0,1,2])) {
  histories++
  const record=scan(a)
  const [h,d,t,m]=record
  for(let i=0;i<=n;i++) {
    assert.deepEqual(join(scan(a.slice(0,i)),scan(a.slice(i))),record)
    splices++
  }
  for(let c=0;c<=5;c++) for(let r=0;r<=c;r++) {
    assert.equal(step(a,c,r),h<=r&&m<=c?Math.min(r+d,c-t):null)
    cases++
  }
}
console.log({histories,splices,cases})
const centre=[...words(6,[-1,1])].filter(a=>sum(a)===0)
const counts=f=>new Set(centre.map(a=>JSON.stringify(f(a)))).size
console.log("六步中心格，历史条数、只看总量、单边无上限、单边有上限、双方均有上限的类别数")
const both=a=>[scan(a),scan(a.map(x=>-x))]
console.log(centre.length,counts(sum),counts(a=>scan(a).slice(0,2)),counts(scan),counts(both))
const capByStart=[0,1,2,3].map(r=>[0,1,2,3,4,5,6].map(c=>c<r?null:
  centre.filter(a=>[a,a.map(x=>-x)].every(b=>step(b,c,r)!==null)).length))
console.log("两人只求走完，行是起始量，列是容量",capByStart)
console.log("两人同时回原数", [0,1,2,3].map(r=>[0,1,2,3,4,5,6].map(c=>c<r?null:
  centre.filter(a=>[a,a.map(x=>-x)].every(b=>step(b,c,r)===r)).length)))
assert.deepEqual([centre.length,counts(sum),counts(a=>scan(a).slice(0,2)),counts(scan),counts(both)],[20,1,4,12,13])
assert.deepEqual(capByStart.map(row=>row[3]),[0,8,18,20])
for(let c=0;c<=6;c++) for(let r=0;r<=c;r++) for(const a of centre){
  const [u,v]=both(a)
  const exact=[a,a.map(x=>-x)].every(b=>step(b,c,r)===r)
  assert.equal(exact,Math.max(u[0],v[0])<=Math.min(r,c-r))
}
for(let k=0;k<=12;k++) for(let x=0;x<=12;x++) for(let y=0;y<=12;y++){
  const answers=h=>Array.from({length:k+1},(_,s)=>Math.min(h,s))
  assert.equal(answers(x).every((v,i)=>v===answers(y)[i]),Math.min(x,k)===Math.min(y,k))
}
console.log('核对通过')
