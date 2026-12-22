// node check.mjs [dataBenchmark.csv]
import fs from 'node:fs'
import assert from 'node:assert/strict'
if (process.argv[2]) {
const file = process.argv[2]
const [header,...rows]=fs.readFileSync(file,'utf8').trim().split(/\r?\n/)
assert.match(header,/uEst.*uVal.*yEst.*yVal/)
const data=rows.map(r=>r.split(',').map(Number))
const changes=[392,765].map(i=>{
  const [,u,,y,dt]=data[i], next=data[i+1][3]
  const dy=Math.round(next*10000)-Math.round(y*10000)
  assert.deepEqual([u.toFixed(1),y.toFixed(1)],['3.8','9.0'])
  console.log(i,u,y,next,dy/10000)
  return dy
})
assert.deepEqual(changes,[961,-650])
console.log('lower bound',Math.abs(changes[0]-changes[1])/20000)
} else console.log('未提供双水箱 CSV，跳过原始读数对照。')
const counts=[0,1,2,3].map(r=>{
 let n=0
 for(let bits=0;bits<64;bits++){
  let x=0,ok=true
  for(let j=0;j<6;j++){
    x+=bits>>j&1?1:-1
    if(Math.abs(x)>r)ok=false
  }
  if(ok&&x===0)n++
 }
 return n
})
assert.deepEqual(counts,[0,8,18,20])
console.log('paths',counts)
for(const deg of [30,90])console.log(deg,Math.sqrt(2*(1-Math.cos(deg*Math.PI/180))))
