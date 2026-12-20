import fs from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
process.chdir(fileURLToPath(new URL('.',import.meta.url)));
const buf=fs.readFileSync('dataBenchmark.csv');
assert.equal(createHash('sha256').update(buf).digest('hex'),'ef2388ed822f3aef4aa80d6b0f2b466dd80b361786b3eafc7a2957c31ea323a7');
const rows=buf.toString().trim().split(/\r?\n/).slice(1).map(l=>l.split(',').map(Number));
assert.equal(rows.length,1024);assert.equal(rows[0][4],4);
const data=[0,1].map(j=>({u:rows.map(r=>r[j]),y:rows.map(r=>r[j+2])}));
const clip=x=>Math.min(10,Math.max(0,x));
const bound=+(process.argv[2]||2);
const models=['one','two','cap','spill','bypass','allspill'];
// A step is 4s. Initial upper state is a fitted constant transferred unchanged.
function sim(p,k,D,keep=false){
 const [b,d,h,a,c,x0,f]=p;
 if(!(b>0&&b<2&&d>0&&d<2&&Math.abs(h)<2) || (k&&!(a>0&&a<2&&c>0&&c<bound&&x0>=0&&x0<=10)) || ((k===3||k===4)&&!(f>=0&&f<=1)))return 1e6;
 let x=x0||0,y=D.y[0],ss=0;const out=keep?[]:null;
 for(let n=0;n<1024;n++){
  const err=y-D.y[n];if(n)ss+=err*err;
  let inflow=b*Math.max(0,D.u[n]-h),gain=inflow,ex=0;
  const old=x;
  if(k){
   const flow=Math.min(x,a*Math.sqrt(x));
   const direct=k===4?f*inflow:0;
   const raw=x+inflow-direct-flow;
   ex=k>=2?Math.max(0,raw-10):0;
   x=raw-ex;
   gain=c*(flow+direct+(k===3?f*ex:k===5?ex:0));
  }
  if(keep)out.push({x:old,y,ex,err});
  y=clip(y+gain-d*Math.sqrt(y));
 }
 return keep?out:ss/1023;
}
// Deterministic multi-start Nelder-Mead; training dataset only.
function fit(k,start){
 const N=start.length,ev=p=>({p,v:sim(p,k,data[0])});
 const simplex=[ev(start),...start.map((x,i)=>ev(start.map((v,j)=>v+(j===i?(Math.abs(x)*.12||.05):0))))];
 for(let t=0;t<1100;t++){
  simplex.sort((a,b)=>a.v-b.v);
  if(simplex[N].v-simplex[0].v<1e-13)break;
  const best=simplex[0],w=simplex[N],m=start.map((_,j)=>simplex.slice(0,N).reduce((s,r)=>s+r.p[j]/N,0));
  const point=g=>ev(m.map((v,i)=>v+g*(v-w.p[i])));
  let r=point(1);
  if(r.v<best.v){let e=point(2);simplex[N]=e.v<r.v?e:r}
  else if(r.v<simplex[N-1].v)simplex[N]=r;
  else {let u=point(r.v<w.v?.5:-.5);if(u.v<Math.min(w.v,r.v))simplex[N]=u;
   else for(let j=1;j<=N;j++)simplex[j]=ev(best.p.map((v,i)=>(v+simplex[j].p[i])/2))}
 }
 return simplex.sort((a,b)=>a.v-b.v)[0];
}
const fits=models.map((_,k)=>[.04,.09,.18].flatMap(b=>[.65,1.1,1.55].map(z=>fit(k,[b,b*1.3,0,b*z,1,5,.4].slice(0,[3,6,6,7,7,6][k])))).sort((a,b)=>a.v-b.v)[0]);
const test=data[1],pred=fits.map(o=>sim(o.p,fits.indexOf(o),test,true));
const rms=a=>Math.sqrt(a.reduce((s,v)=>s+v.err**2,0)/a.length);
const results=fits.map((o,k)=>({name:models[k],params:o.p,train:Math.sqrt(o.v),test:rms(pred[k].slice(1)),after50:rms(pred[k].slice(50)),last512:rms(pred[k].slice(512)),blocks:[0,256,512,768].map(i=>rms(pred[k].slice(i||1,i+256))),overflowSteps:pred[k].filter(v=>v.ex>0).length}));
fs.writeFileSync('results-'+bound+'.json',JSON.stringify(results,null,2));
for(let r of results)console.log(bound,r.name,[r.test,r.last512,...r.blocks,r.params[4]||0,r.params[6]||0].map(x=>x.toFixed(4)).join(' '));
fs.writeFileSync('predictions-'+bound+'.csv',['step,time_s,uVal,yVal,one,two,cap,spill,bypass,allspill,upper_est,overflow_est',...rows.map((r,i)=>[i,i*4,r[1],r[3],...pred.map(a=>a[i].y),pred[3][i].x,pred[3][i].ex].join(','))].join('\n'));

// Post hoc illustration, NOT used to train any model.
const pairs=[];
for(let i=50;i<1023;i++)for(let j=i+50;j<1023;j++){
 const {u,y}=test;
 if(Math.abs(u[i]-u[j])<.02&&Math.abs(y[i]-y[j])<.02)
 pairs.push([i,j,Math.abs((y[i+1]-y[i])-(y[j+1]-y[j]))]);
}
pairs.sort((a,b)=>b[2]-a[2]);
fs.writeFileSync('pairs.csv',['i,j,absolute_difference_of_changes',...pairs.map(p=>p.join(','))].join('\n'));
