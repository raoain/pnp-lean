import assert from 'node:assert/strict'
let models=0, pairs=0
for(let b=0;b<=10;b++) for(let p=0;p*2<=b;p++){
  const options=[]
  for(let t=0;t<=b;t++) for(let m=0;m+t<=b;m++)
    if(Math.min(t,m)<=p) options.push([t,m])
  for(let s=0;s<=10;s++) for(let k=0;k<=4;k++){
    const base=2*Math.max(...options.map(([t,m])=>Math.min(t,m,s)))
    let best=-Infinity
    for(const [t,m] of options) for(const [u,v] of options){
      const net=Math.min(t+u,m+v,2*s)-k
      best=Math.max(best,net)
      if((t===u&&m===v)||(u===p&&v===p)) assert.ok(net<=base)
      pairs++
    }
    assert.equal(best,Math.min(b,2*s)-k)
    assert.equal(best>base,b>2*p+k&&2*s>2*p+k)
    models++
  }
}
console.log({models,pairs})
