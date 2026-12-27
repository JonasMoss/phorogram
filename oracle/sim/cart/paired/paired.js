'use strict'
// Exploratory Brownian CART calculation. Run with Node 18+.
// This independently reproduced pilot uses a simpler large-node estimate
// than the 82-range calculation. Its numbers are not certified risk bounds.
// A slope of Infinity denotes a missing endpoint constraint.
const slopes=[-1.5,-1,-.75,-.5,-.25,0,.25,.5,.75,1,1.5,2,3,Infinity]
const prob=[1,.008,.021,.045,.086,.138]

// Weighted killed heat kernel from time 1 to 3 on a duration-four bridge.
// Pack unordered pairs (a,b), a <= b, at index b*(b+1)/2+a.

function init(H,D=4) {
 const {sin,cos,exp,PI,sqrt,min,max,ceil,floor,abs}=Math;
 const L=H.length, last=L-1, U=L*(L+1)/2, idx=(a,b)=>a<=b?b*(b+1)/2+a:a*(a+1)/2+b
 const order=12, lim=8*D, len=2*lim, roots=[];
 for(let k=0;k<order;k++) {
    let r=cos(PI*(k+.75)/(order+.5)),dp;
    for(let v=0;v<7;v++){
       let y=1, z=0;
       for(let i=1;i<=order;i++){let h=y;y=((2*i-1)*r*y-(i-1)*z)/i;z=h}
       dp=order*(r*y-z)/(r*r-1);r-=y/dp;
    }
    roots.push([(r+1)*.5,1/((1-r*r)*dp*dp)/D]);
 }
 const shift=new Float64Array(len*order), weight=shift.slice()
 for(let i=0;i<len*order;i++){
   let [t,v]=roots[i%order],x=(floor(i/order)-lim+t)/D;
   shift[i]=x;weight[i]=v*exp(-x*x/2)
 }
 const arcs=new Map(), cache=new Map(),zero=new Float64Array(U);
 function get(a,b){
   if(a>=b)return zero;
   let id=(a+lim)*(len+1)+b+lim;
   if(cache.has(id))return cache.get(id)
   if(a< -lim||b>lim)throw [a,b];
   const n=b-a, w=n/D;
   if(!arcs.has(n)){
     let modes=[];
     for(let k=1;k<=2*w;k++){
        const ang=new Float64Array(n*order)
        for(let j=0;j<ang.length;j++)ang[j]=sin(k*PI*(floor(j/order)+roots[j%order][0])/n)
        modes.push([ang,2/w*exp(-((k*PI/w)**2))])
     }
     arcs.set(n,modes)
   }
   let vals=new Float64Array(U), h=new Float64Array(L)
   for(const [ang,ev] of arcs.get(n)){
     let m0=0,m1=0, t=0,g=0;
     for(let j=a;j<b;j++){
       while(g<last&&H[g]*D<=j){h[g]=H[g]*m0-m1;g++}
       let off=(j+lim)*order;
       for(let q=0;q<order;q++){
         let v=weight[off+q]*ang[t++];
         m0+=v;m1+=shift[off+q]*v;
       }
     }
     while(g<last){h[g]=H[g]*m0-m1;g++}h[g]=m0
     for(let u=0,b=0;b<L;b++)for(let a=0;a<=b;a++)vals[u++]+=ev*h[b]*h[a]
   }
   cache.set(id,vals);return vals
 }
 const den=get(-lim,lim);
 function mass(i,j,h){return get(i,j)[h]/den[h]}
 return {H,D,idx,get,L,last,U,lim,den,mass}
}

// Length cells [i/N,(i+1)/N) through 8. Mode 0 forgets both lines,
// 1 retains only the cut and 2 also transports the opposite endpoint.
// Supplying table evaluates the frequency adjustment with frozen children.

function solve(e,N=16,Z=4,B=8,mode=2,table=null,boost=.0625){
 const {D,H,idx,L,last,U,get,den,lim}=e;
 const {sqrt,max,min,ceil,floor,abs}=Math;
 let gamma=sqrt(.75), tau=1/sqrt(12), vals=table||[],pairs=[],diffs=[]
 const line=x=>{let j=0;while(H[j]<x)++j;return j}
 for(let b=0;b<L;b++)for(let a=0;a<=b;a++)pairs.push([a,b]);
 const f=(p)=>2*sqrt(p*(1-p))
 function child(lo,hi,j,A,Ap,zl,zu){
   // A = parent lower, Ap = parent upper signal
   let cut=last
   if(lo>=1/3 && zu<Infinity){
      // (4-7p)*sqrt(p) decreases for p>=1/3
      let g=(4-7*lo)*sqrt(lo)/8
      cut=line((zu<=0?zu/4:zu/(4*sqrt(1-hi)))+g*(g<0?A:Ap))
   }
   const out=new Float64Array(L);
   for(let h=0;h<L;h++){
     let old=last
     if(h!==last && mode>=2 && zl!==-Infinity){
       old=line(H[h]*sqrt(H[h]<=0?lo:hi)-zl*.5*sqrt(zl<0?1-lo:1-hi))
     }
     let p=idx(mode?cut:last,old)
     out[h]=vals[j][p]
   }
   return out
 }
 for(let i=table?2*N:0;i<=(table?6*N-1:N*B);i++){
    let row=new Float64Array(U);if(!table)vals.push(row);if(i<5)continue;
    const A=(i/N)**1.5/4,Ap=((i+1)/N)**1.5/4,g=.75*A*A,b=4*A*A/3
    let bands=[], top=3*D, bottom=-min(lim-1,ceil(D*Ap)), prev=-lim;
    const s0=min(lim,ceil((1+tau)*Ap*D))
    let fm=new Float64Array(U).fill(b), bm=new Float64Array(U).fill(g), pm=new Float64Array(U).fill(b)
    for(let w=bottom;w<=top;w++){
       const y=w/D,C=y<=0?Ap+y:max(Ap+y,gamma*Ap+y/gamma),s=min(lim,ceil((Ap+max(tau*Ap,C))*D));
       bands.push({w,C,prev,
         d:get(-lim,w),e:get(-lim,prev),s1:get(-s,w),s2:get(-s,prev),
         a1:get(-s0,w),a2:get(-s0,prev),
         full:new Float64Array(U).fill(b),part:new Float64Array(U).fill(b),
         base:new Float64Array(U).fill(g),high:new Float64Array(U).fill(b)})
       prev=w
    }
    let freeK=Infinity;
    for(let j=floor(i/4);j<=floor(i/2);j++){
       for(let k of [i-j-1,i-j]){
          if(k<j || j+1<i/4 || k<1 || k>=i)continue;
          // larger k' in [k,k+1); j' in [j,j+1)
          let lo=max(j/(i+1),1/4,1-(k+1)/i),hi=min((j+1)/i,.5,1-k/(i+1));
          if(lo>hi+1e-12)continue
          if(lo>hi){lo-=1e-12;hi+=1e-12}
          let hg=f(lo), hh=f(hi),gain=max(g,(i*j*(i-j))/(4*N**3)),small=max(0,gain-7*Ap*Ap/12,A*A/6)
          freeK=min(freeK,vals[j][U-1]+vals[k][U-1])
          for(let d=-2*Z-1;d<=3*Z;d++) {
             let l=d< -2*Z?-Infinity:d/Z,r=d===3*Z?Infinity:(d+1)/Z
             if(r<=-Ap*hh-1e-12)continue
             // W>= h*z. Also m>=A*hg+l. High W>w forces m>gamma*A+w.
             let enter=max(bottom,ceil(D*l*(l<0?hh:hg)-1e-10))
             while(enter<=top && bands[enter-bottom].C+1e-10<l+A*hg)enter++
             let end=min(top,floor(D*(r+(hh-gamma)*Ap)+1e-10))
             let esc=end>=0?bands[end-bottom].high:null, t=enter<=top?bands[enter-bottom]:null
             if(!esc&&!t) continue
             let pay=min(gain,max(0,l,-r)**2), normal=l<=(tau-hg)*A+1e-10?min(pay,small):pay
             let x=child(lo,hi,j,A,Ap,l,r),y=child(1-hi,1-lo,k,A,Ap,l,r)
             for(let q=0;q<U;q++){
               let [u,v]=pairs[q]
               // A separate one-step diagnostic for a specified left slope and free right end.
               const rare=table && hi<=5/16 && l>=-.25 && r<=.25 && v===last
               let kids=min(x[u]+y[v]+(rare?boost:0),x[v]+y[u])
               if(t){
                 t.base[q]=min(t.base[q],kids+normal)
                 t.part[q]=min(t.part[q],kids+pay)
                 t.full[q]=min(t.full[q],kids+gain)
               }
               if(esc)esc[q]=min(esc[q],kids+pay)
             }
          }
       }
    }
    for(let u=0;u<U;u++){
       let esc=b;
       for(let j=bands.length-1;j>=-bottom;j--){
          let t=bands[j];t.high[u]=esc=min(esc,t.high[u])
       }
       let sum=0,best=0;
       for(let t of bands){
         let base=bm[u]=min(bm[u],t.base[u]), part=pm[u]=min(pm[u],t.part[u]), full=fm[u]=min(fm[u],t.full[u])
         let diff=t.d[u]-t.e[u]
         let boost=max(0,diff-(t.s1[u]-t.s2[u]))
         let extra=max(0,(t.s1[u]-t.s2[u])-(t.a1[u]-t.a2[u]))
         sum+=base*max(0,diff)+(part-base)*extra+(full-base)*boost
         if(t.w>=0)best=max(best,min(t.high[u],sum/(t.d[u]+1e-12)))
       }
       best=max(best,(sum+bm[u]*(den[u]-bands[bands.length-1].d[u]))/den[u],freeK)
       row[u]=min(best,b)
    }
    if(table){
      for(let h=1;h<=5;h++){
        const q=idx(h,last),old=table[i][q],prop=row[q]-boost*prob[h]
        diffs.push({length:i/N,H:H[h],old,prop,improve:prop-old})
      }
      continue
    }
    for(let v=last;v>=0;v--)for(let u=v;u>=0;u--){
       let q=idx(u,v);
       row[q]=max(row[q],u<v?row[q+1]:0,v<last?row[idx(u,v+1)]:0)
    }
 }
 return table?diffs:vals
}

// Larger cells use a coarser signed noise grid and the low maximum event.

function long(e,v,N,m,Z=2,high=96) {
  const {D,H,last,L,U,idx,get,den,lim}=e;
  const {min,max,floor,sqrt}=Math;
  let pa=[],pb=[], mass=[];
  for(let b=0;b<L;b++)for(let a=0;a<=b;a++){pa.push(a);pb.push(b)}
  let c=2*Z;
  for(let t=1;t<=c;t++){
    let raw=get(-lim,-t*D/Z)
    mass[t]=raw.map((k,i)=>k/den[i])
  }
  let x=new Float64Array(L),y=x.slice()
  let lookup=Array.from(H,(_,a)=>Array.from(H,(_,b)=>idx(a,b)))
  function child(lo,hi,j,A,Ap,zl,zu,out){
     let cut=last
     if(m && lo>=1/3) {
       let g=(4-7*lo)*sqrt(lo)/8
       let a=(zu<=0?zu/4:zu/(4*sqrt(1-hi)))+g*(g<0?A:Ap)
       cut=0;while(H[cut]<a)++cut
     }
     if(m<2){out.fill(v[j][lookup[cut][last]]);return}
     let a=sqrt(lo),b=sqrt(hi),d=zl*.5*sqrt(zl<0?1-lo:1-hi),w=0;
     for(let h=0;h<L;h++){
       let z=H[h]*(H[h]<=0?a:b)-d
       while(H[w]<z)++w
       out[h]=v[j][lookup[cut][w]]
     }
  }
  let tabs=Array.from({length:c+1},()=>new Float64Array(U))
  for(let i=v.length;i<=N*high;i++){
    let A=(i/N)**1.5/4,Ap=((i+1)/N)**1.5/4,free=Infinity
    for(let g of tabs)g.fill(Infinity)
    for(let j=floor(i/4);j<=floor(i/2);j++){
      for(let k=i-j-1;k<=i-j;k++){
        if(k<j)continue
        let lo=max(j/(i+1),1/4,1-(k+1)/i)-1e-13,hi=min((j+1)/i,.5,1-k/(i+1))+1e-13
        if(lo>hi)continue
        free=min(free,v[j][U-1]+v[k][U-1])
        for(let t=-c;t<c;t++){
          let l=t/Z,r=(t+1)/Z
          child(lo,hi,j,A,Ap,l,r,x)
          child(1-hi,1-lo,k,A,Ap,l,r,y)
          const extra=max(l,0,-r)**2
          const a=tabs[max(0,-t-1)]
          for(let q=0;q<U;q++){
            let u=pa[q],w=pb[q]
            a[q]=min(a[q],min(x[u]+y[w],x[w]+y[u])+extra)
          }
        }
      }
    }
    const row=new Float64Array(U)
    for(let q=0;q<U;q++){
       let cost=free+4;
       for(let t=c-1;t>=0;t--){
         let next=min(cost,tabs[t][q])
         row[q]+=(cost-next)*mass[t+1][q]
         cost=next
       }
       row[q]+=cost
    }
    for(let b=last;b>=0;b--)for(let a=b;a>=0;a--){
       let q=idx(a,b)
       row[q]=max(row[q],a<b?row[q+1]:0,b<last?row[idx(a,b+1)]:0)
    }
    v.push(row)
  }
  return v
}

// Directed exponential and Legendre arithmetic for the two cap integrals.
// The 1e-8 analytic allowance is a research assumption pending review.

function certificate(perm=-1000n){
const S=10n**20n, Q=10n**31n, n=2n**37n, lo=-8n*S, b=411n*S/1000n, u=-232n*S/1000n;
const roots=[18343464249564980493n,52553240991632898581n,79666647741362673959n,96028985649753623168n];
const ceil=(a,b)=>(a+b-1n)/b;
const leg=x=>6435n*x**8n-12012n*x**6n*S**2n+6930n*x**4n*S**4n-1260n*x**2n*S**6n+35n*S**8n;
const der=(x,y)=>51480n*x**7n-72072n*y**5n*S**2n+27720n*x**3n*S**4n-2520n*y*S**6n;
const rule=[]
for(const x of roots){
  const y=x+1n
  if(leg(x)*leg(y)>=0n)throw 'root'
  let d=der(x,y),e=der(y,x);if(d*e<=0n)throw 'sign'
  d*=d;e*=e;
  let w=128n**2n*S**17n/((S**2n-x*x)*(d>e?d:e))
  let high=ceil(128n**2n*S**17n,(S**2n-y*y)*(d<e?d:e))
  if(high-w>10000000n)throw 'weight'
  rule.push([S-x,w],[S+x,w])
}
let err=0n;
const sumW=rule.reduce((s,p)=>s+p[1],0n)
function grid(end){
  let count=ceil(4n*(end-lo),S),row=[]
  for(let j=0n;j<count;j++)for(let [x,w] of rule){
    let t=lo+(end-lo)*(2n*S*j+x)/(2n*S*count)
    row.push([t,w*(end-lo)/(count*S)])
  }
  return row
}
let bad=0
function expo(a,b){
  const B=n*b;
  if(a<0n||a>B) throw 'argument'
  let l=Q*(B-a)/B,h=ceil(Q*B,B+a)
  for(let i=0;i<37;i++){l=l*l/Q;h=ceil(h*h,Q)}
  if(h-l>err)err=h-l
  return [l,h]
}
const ht=perm*S/1000n,z=grid(b);
function legMass(a,points,left=false){
  const nodes=points.map(([x,w])=>{
     let [l,h]=expo(x*x,2n*S*S)
     if(left)w=w*(ht-x)/S
     return [x,w*l,w*h]
  })
  return v=>{
    let sum=0n,top=0n
    const d=S*S*(left?1n:7n)
    for(let [x,l,h] of nodes){
      const [L,H]=expo(2n*(x-v)**2n,d)
      const [A,B]=expo(2n*(2n*a-x-v)**2n,d)
      sum+=l*(L>B?L-B:0n)
      top+=h*(H-A)
    }
    return [sum,top]
  }
}
const second=legMass(b,z)
function mass(a){
  const first=legMass(a,grid(a<ht?a:ht),true)
  let L=0n,H=0n
  for(const [v,w] of grid(a)){
     let [j,k]=first(v),[l,h]=second(v)
     L+=w*j*l;H+=w*k*h;
  }
  const T=S**3n*Q**4n
  return [Number(10n**12n*L/T),Number(ceil(10n**12n*H,T))]
}
const d=mass(b),p=mass(u)
return {d,p,weightLoss:Number(S-sumW)/Number(S),expGap:Number(err)/Number(Q),upper:1-(p[0]-10000)/(d[1]+10000)}
}
function check(ok,label){ if(!ok)throw new Error(label) }

function run(N,log){
  const e=init(slopes,8)
  check(Math.abs(e.mass(-e.lim,0,e.U-1)-Math.asin(1/3)/Math.PI)<1e-10,'zero cap')
  const scores=[]
  for(const mode of (N===16?[0,1,2]:[1,2])){
    const v=solve(e,N,8,8,mode)
    if(mode===2){
      const p=solve(e,N,8,8,mode,v)
      const improved=p.filter(x=>x.improve>1e-7).length
      log({N,improved,cells:p.length,example:p.find(x=>x.length===5.875&&x.H===-1)})
      check(improved===(N===16?141:215),'local cells')
    }
    long(e,v,N,mode)
    const raw=v.map(r=>r[e.U-1])
    const cells=raw.slice(24*N,96*N).map((x,i)=>3.63*N*x/(24*N+i+1))
    const minimum=Math.min(...cells)
    const expected=N===16?[.5769217,.7507747,.8262121]:[0,.7903892,.8663750]
    check(Math.abs(minimum-expected[mode])<1e-7,'long minimum')
    log({N,mode,minimum,cell:cells.indexOf(minimum)+24*N})
    scores[mode]=cells
  }
  const gains=scores[1].map((v,i)=>scores[2][i]/v-1)
  check(Math.min(...gains)>0,'cellwise gain')
  log({N,cells:gains.length,minGain:Math.min(...gains),maxGain:Math.max(...gains)})
}

function main(log,quick){
  for(let h=1;h<=5;h++){
    const r=certificate(BigInt(slopes[h]*1000))
    check(r.p[0]<=r.p[1] && r.d[0]<=r.d[1] && r.p[1]<r.d[0],'cap ordering')
    check(r.upper>0 && r.upper<prob[h],'frequency allowance')
    log({slope:slopes[h],...r})
  }
  if(!quick)for(const N of [16,24])run(N,log)
}
if(typeof process!=='undefined')main(console.log,process.argv.includes('--caps-only'))
