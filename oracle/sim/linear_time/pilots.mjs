// Run from oracle/ with node sim/linear_time/pilots.mjs. Only base R and Node.
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync, unlinkSync, rmdirSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import assert from "node:assert/strict";

const dir="sim/linear_time";
const pi=Math.PI, sq=x=>x*x, vec=n=>new Float64Array(n);
const names=["Gentle","Waves","Ramp","Bowl","Peak","Modes"];
const families=["Spline","Cosine","Histogram","Gaussian","Bernstein"];
const levels=[1,2,4,8];
const mean=a=>a.reduce((s,x)=>s+x,0)/a.length;
const se=a=>{const m=mean(a);return Math.sqrt(mean(a.map(x=>sq(x-m)))/(a.length-1))};
function ratio(a,b) {
  const r=mean(a)/mean(b);
  return [r,se(a.map((x,i)=>x-r*b[i]))/mean(b)];
}
function samples(){
  const folder=mkdtempSync(join(tmpdir(),"pilot-"));
  const file=join(folder,"samples.bin");
  execFileSync("Rscript",[dir+"/draw-pilots.R",file]);
  const buf=readFileSync(file);
  unlinkSync(file);
  rmdirSync(folder);
  let pos=0;
  const take=n=>Float64Array.from({length:n},()=>buf.readDoubleLE(8*pos++));
  const draws=Array.from({length:8},(_,i)=>({
    norm:take(1)[0], F12:take(13), F32:take(33),
    x:Array.from({length:200},()=>take(i===7?8000:512))
  }));
  assert.equal(pos*8,buf.length);
  return draws;
}
function empirical(x,g) {
  const p=vec(g+1);
  for(const a of x) p[Math.floor(g*a)+1]++;
  for(let j=1;j<=g;j++) p[j]+=p[j-1];
  return p.map(z=>z/x.length);
}
// All predecessors. The integral of the squared target cancels.
// Ignore discrepancies under 2e-14 in the prefix objective.
function loss(p,q,F,norm) {
  const g=p.length-1, cost=vec(g+1), prev=vec(g+1);
  for(let j=1;j<=g;j++){
    let best=Infinity;
    for(let i=0;i<j;i++){
      const y=p[j]-p[i], v=cost[i]+g*y*(y-2*(q[j]-q[i]))/(j-i);
      if(v<best-2e-14){best=v;prev[j]=i}
    }
    cost[j]=best;
  }
  let risk=norm;
  for(let j=g;j>0;j=prev[j]){
    const i=prev[j],y=p[j]-p[i];
    risk+=g*y*(y-2*(F[j]-F[i]))/(j-i);
  }
  assert(Number.isFinite(risk) && risk>=-1e-10);
  return risk;
}
function spline(x,j) {
  const n=x.length,rhs=vec(j+1),inv=vec(j+1),d=vec(j+1),v=vec(j+1);
  for(const t of x) {
    const i=Math.floor(t*j),u=t*j-i;
    rhs[i]+=1-u;rhs[i+1]+=u;
  }
  inv[0]=.5;v[0]=.5*rhs[0];
  for(let i=1;i<=j;i++) {
    inv[i]=1/((i===j?2:4)-inv[i-1]);
    v[i]=(rhs[i]-v[i-1])*inv[i];
  }
  d[j]=inv[j];
  for(let i=j-1;i>=0;i--){
    v[i]-=inv[i]*v[i+1];d[i]=inv[i]*(1+inv[i]*d[i+1]);
  }
  let norm=0,tr=0;
  for(let i=0;i<=j;i++){
    v[i]*=6*j/n;norm+=v[i]*rhs[i]/n;
  }
  for(const t of x){
    const i=Math.floor(t*j),u=t*j-i;
    tr+=6*j*(sq(1-u)*d[i]+sq(u)*d[i+1]-2*u*(1-u)*inv[i]*d[i+1]);
  }
  const b=vec(j+1);
  for(let i=0;i<j;i++) b[i+1]=b[i]+(v[i]+v[i+1])/(2*j);
  return {cv:norm-2*(n*norm-tr/n)/(n-1),j,F(t){
    const i=Math.min(j-1,Math.floor(t*j)),u=t*j-i;
    return b[i]+u*(v[i]+u*(v[i+1]-v[i])/2)/j;
  }};
}
function histogram(x,j) {
  const n=x.length,p=empirical(x,j);
  let norm=0;
  for(let k=0;k<j;k++)norm+=j*sq(p[k+1]-p[k]);
  return {j,cv:norm-2*(n*norm-j)/(n-1),F(t){
    const i=Math.min(j-1,Math.floor(j*t));
    return p[i]+(t*j-i)*(p[i+1]-p[i]);
  }};
}

function moments(x,K=370) {
  const c=vec(K+1);
  for(const t of x){
    const z=Math.cos(pi*t);let a=1,b=z;
    for(let k=1;k<=K;k++){
      c[k]+=b;
      const u=2*z*b-a;a=b;b=u;
    }
  }
  return c.map(z=>z/x.length);
}
// Orthogonal cosine series, or the reflected Gaussian with multiplier
// exp(-(pi*k*h)^2/2). Truncate only after pi*k*h reaches 9.
function spectral(x,c,j,h=0) {
  const n=x.length,K=h?Math.ceil(9/(pi*h)):j;
  assert(2*K<c.length);
  let norm=1,fit=1,tr=1;
  const amp=vec(K+1);
  for(let k=1;k<=K;k++) {
    const a=h?Math.exp(-.5*sq(pi*k*h)):1;
    norm+=2*sq(a*c[k]);fit+=2*a*sq(c[k]);tr+=a*(1+c[2*k]);
    amp[k]=2*a*c[k]/(pi*k);
  }
  return {j,cv:norm-2*(n*fit-tr)/(n-1),F(t){
    let ans=t;
    for(let k=1;k<=K;k++)ans+=amp[k]*Math.sin(pi*k*t);
    return ans;
  }};
}

const logfac=[0],cache=new Map();
for(let i=1;i<=512;i++)logfac.push(logfac[i-1]+Math.log(i));
const lb=(a,b)=>logfac[a-1]+logfac[b-1]-logfac[a+b-1];
function betaF(a,b,x){
  if(x<=0)return 0;
  if(x>=1)return 1;
  if(x>a/(a+b))return 1-betaF(b,a,1-x);
  const n=a+b-1;
  let t=Math.exp(logfac[n]-logfac[a]-logfac[n-a]+a*Math.log(x)+(n-a)*Math.log1p(-x)),s=t;
  for(let k=a;k<n;k++){t*=((n-k)/(k+1))*(x/(1-x));s+=t}
  return s;
}
function betaGram(m){
  if(!cache.has(m)){
    const gram=vec(m*m);
    for(let i=0;i<m;i++)for(let k=0;k<m;k++)
      gram[i*m+k]=Math.exp(lb(i+k+1,2*m-i-k-1)-lb(i+1,m-i)-lb(k+1,m-k));
    cache.set(m,{gram,cdf:new Map()});
  }
  return cache.get(m);
}
// Each point in cell k contributes a Beta(k+1,m-k) density. Use a
// binomial recurrence from the nearer endpoint to avoid cancellation.
function bernstein(x,j){
  const m=4*j*j,n=x.length,{gram,cdf}=betaGram(m),cnt=vec(m);
  for(const t of x)cnt[Math.floor(t*m)]++;
  let norm=0,total=0;
  for(let i=0;i<m;i++)if(cnt[i])for(let k=0;k<m;k++)
    norm+=gram[i*m+k]*cnt[i]*cnt[k];
  for(const t of x){
    const a=Math.floor(t*m);
    if(t<.5){
      let b=m*((1-t)**(m-1));const r=t/(1-t);
      for(let k=0;k<m;k++){total+=b*(cnt[k]-(k===a));b*=r*(m-1-k)/(k+1)}
    }else{
      let b=m*(t**(m-1));const r=(1-t)/t;
      for(let k=m-1;k>=0;k--){total+=b*(cnt[k]-(k===a));b*=r*k/(m-k)}
    }
  }
  return {j,cv:norm/(n*n)-2*total/(n*(n-1)),F(t){
    if(!cdf.has(t))cdf.set(t,Float64Array.from({length:m},(_,k)=>betaF(k+1,m-k,t)));
    const v=cdf.get(t);let u=0;
    for(let k=0;k<m;k++)u+=cnt[k]*v[k];
    return u/n;
  }};
}
function candidates(x,c){
  return [levels.map(j=>spline(x,j)),levels.map(j=>spectral(x,c,j)),
    levels.map(j=>histogram(x,j)),levels.map(j=>spectral(x,c,j,.25/j)),
    levels.map(j=>bernstein(x,j))];
}
function pick(a){
  assert(a.every(v=>Number.isFinite(v.cv)));
  return a.reduce((u,v)=>u.cv<v.cv+1e-14?u:v);
}
function score(p,law,model){
  const g=p.length-1,q=p.map((_,i)=>model.F(i/g));
  assert(Math.abs(q[0])+Math.abs(q[g]-1)<1e-10);
  return loss(p,q,g===32?law.F32:law.F12,law.norm);
}
function fixed(x,c){
  return [
    Array.from({length:33},(_,j)=>spectral(x,c,j)),
    Array.from({length:17},(_,k)=>spectral(x,c,2**(k/4),.25*2**(-k/4)))
  ];
}

function write(name,head,rows){
  for(const row of rows) assert.equal(row.length,head.length);
  const lines=[head,...rows].map(row=>row.map(v=>{
    if(typeof v==="string")return v;
    assert(Number.isFinite(v));return Number(v.toPrecision(12));
  }).join(","));
  writeFileSync(dir+"/"+name+".csv",lines.join("\n")+"\n");
}
function compare(laws){
  const rows=[], control=[];
  const archived=readFileSync(dir+"/holdout.csv","utf8").trim().replaceAll('"',"").split(/\r?\n/);
  const head=archived.shift().split(",");
  for(const [i,id] of names.entries()){
    const law=laws[i], byFamily=families.map(()=>[]), fixedMenus=[[],[]];
    for(const y of law.x){
      const x=y.subarray(0,500),p=empirical(x,12),q=empirical(x,32),r=empirical(y,32);
      const c=moments(x),d=moments(y);
      const a=candidates(x,c),b=candidates(y,d);
      for(let k=0;k<families.length;k++){
        const lo=pick(a[k].slice(0,3)),hi=pick(a[k]);
        byFamily[k].push([score(p,law,lo),score(q,law,lo),score(q,law,hi),
          score(r,law,pick(b[k])),Number(hi.j===8)]);
      }
      const u=fixed(x,c),v=fixed(y,d);
      for(let k=0;k<2;k++)fixedMenus[k].push([score(q,law,pick(u[k])),score(r,law,pick(v[k]))]);
    }
    for(const [k,z] of byFamily.entries()){
      const cols=z[0].map((_,j)=>z.map(a=>a[j]));
      if(k===0){
        const old=archived.find(line=>line.startsWith(id+",")).split(",");
        for(const [j,key] of ["base500","grid_only500","both500","base512"].entries())
          assert(Math.abs(mean(cols[j])-Number(old[head.indexOf(key)]))<1e-10,id+" "+key);
      }
      rows.push([id,families[k],...cols.map(mean),...ratio(cols[2],cols[1]),...ratio(cols[3],cols[2])]);
    }
    for(const [k,z] of fixedMenus.entries()){
      const x=z.map(r=>r[0]),y=z.map(r=>r[1]);
      control.push([id,k?"Gaussian":"Cosine",mean(x),mean(y),...ratio(y,x)]);
    }
  }
  write("pilot-menus",["law","pilot","original","grid_only","new_menu","with_12_more",
    "select_new","menu_ratio","menu_se","data_ratio","data_se"],rows);
  write("pilot-fixed",["law","pilot","n500","n512","ratio","se"],control);
  console.log("Matched all 24 archived holdout means.");
}
function rotate(law){
  const rows=[];
  for(const shift of [0,1/32,1/16]){
    const phase=8*pi*shift;
    const f={norm:law.norm,F32:law.F32.map((_,i)=>
      i/32+.7*(Math.sin(8*pi*i/32-phase)+Math.sin(phase))/(8*pi))};
    const names=[...families,"Spline+Histogram","Joint","FixedCosine","FixedGaussian","FixedJoint","GridOracle"];
    const a=names.map(()=>[]);
    for(const y of law.x){
      const x=y.subarray(0,500).map(t=>(t+shift)%1),p=empirical(x,32),c=moments(x);
      const m=candidates(x,c),[u,v]=fixed(x,c);
      const menus=[...m,m[0].concat(m[2]),m.flat(),u,v,u.concat(v)];
      for(const [j,M] of menus.entries())a[j].push(score(p,f,pick(M)));
      a.at(-1).push(loss(p,f.F32,f.F32,f.norm));
      for(const risks of a) assert(risks.at(-1)>=a.at(-1).at(-1)-1e-10);
    }
    for(const [j,method] of names.entries())rows.push([shift,method,mean(a[j]),se(a[j])]);
  }
  write("pilot-phase",["shift","pilot","mise","se"],rows);
}
function sweep(laws){
  const rows=[],ts=[.25,.4,.45,.475,.49,.5,.51,.525,.55,.6,.7,.8];
  for(const [n,law] of [[500,laws[1]],[8000,laws[7]]]){
    const a=ts.map(()=>[]),b=ts.map(()=>[]);
    for(const y of law.x){
      const x=y.subarray(0,n),p=empirical(x,32),c=moments(x,224);
      for(const [j,t] of ts.entries()){
        const h=Math.sqrt(-2*Math.log(t))/(8*pi);
        a[j].push(score(p,law,spectral(x,c,0,h)));
        const q=law.F32.map((z,i)=>(1-t)*i/32+t*z);
        b[j].push(loss(p,q,law.F32,law.norm));
      }
    }
    for(const [j,t] of ts.entries())rows.push([n,t,Math.sqrt(-2*Math.log(t))/(8*pi),
      mean(a[j]),se(a[j]),mean(b[j]),se(b[j])]);
  }
  write("pilot-sweep",["n","attenuation","bandwidth","empirical_mise","se","population_pilot_mise","population_se"],rows);
}

// Independent small-sample checks of the non-spline scores and the DP.
function validate(law){
  const x=law.x[0].subarray(0,23),n=x.length,p=empirical(x,8),F=law.F32.filter((_,i)=>i%4===0);
  for(const [m,models] of candidates(x,moments(x)).entries())for(const q of models){
    const j=q.j,M=4*j*j;
    let off=0,norm=0;
    if(m===4){
      const ks=x.map(t=>Math.floor(t*M));
      for(const [i,t] of x.entries())for(const [l,k] of ks.entries()){
        const h=ks[i];
        if(i!==l)off+=Math.exp(k*Math.log(t)+(M-1-k)*Math.log1p(-t)-lb(k+1,M-k))/(n*(n-1));
        norm+=Math.exp(lb(h+k+1,2*M-h-k-1)-lb(h+1,M-h)-lb(k+1,M-k))/(n*n);
      }
    }
    if(m===1||m===3){
      norm=1;off=1;
      for(let k=1;k<=(m===1?j:120);k++){
        const a=m===1?1:Math.exp(-.5*sq(pi*k/(4*j)));
        for(const [i,t] of x.entries())for(const [h,z] of x.entries()){
          const term=2*a*Math.cos(pi*k*t)*Math.cos(pi*k*z);
          norm+=a*term/(n*n);if(i!==h)off+=term/(n*(n-1));
        }
      }
    }
    if(m===2){
      for(const [i,t] of x.entries())for(const [l,s] of x.entries()){
        if(Math.floor(t*j)===Math.floor(s*j)){norm+=j/(n*n);if(i!==l)off+=j/(n*(n-1))}
      }
    }
    if(m!==0)assert(Math.abs(q.cv-norm+2*off)<1e-10);
    const Q=p.map((_,i)=>q.F(i/8)), risk=loss(p,Q,F,law.norm);
    let best=Infinity,gap=Infinity;
    for(let mask=0;mask<128;mask++){
      let obj=0,r=law.norm,i=0;
      for(let t=1;t<=8;t++)if(t===8||(mask&(1<<(t-1)))){
        const y=p[t]-p[i];
        obj+=y*(y-2*(Q[t]-Q[i]))*8/(t-i);
        r+=y*(y-2*(F[t]-F[i]))*8/(t-i);i=t;
      }
      if(obj<best-1e-12){best=obj;gap=Math.abs(r-risk)}
      else if(Math.abs(obj-best)<1e-12)gap=Math.min(gap,Math.abs(r-risk));
    }
    assert(gap<1e-10);
  }
  console.log("Direct CV and 20 exhaustive path checks passed.");
}

const laws=samples();
validate(laws[1]);
compare(laws);
rotate(laws[6]);
sweep(laws);
console.log("Done.");
