// Quick midpoint estimator only. Third column uses optimized density and sqrt(2)*t gain.
// Need to add deterministic positive-edge correction K_x ell to each mean in gain before certifying.
const f=(t,s,m,h,lamb,n=10,p=2)=>{
let k=s*(1-s), L=Math.SQRT2*t,H=1-s,P=u=>4*(u*(1-u))**2,dP=u=>8*(1-6*u*(1-u)), I=32/105, sh=Math.sinh,f=Math.sqrt;
if(p===1){P=u=>u*(1-u);dP=u=>-2;I=1/3}
let M=[],Z=[],S=[],w=[],u=[],g=[],A=0,E=0,R=0,PK=0,T=0,V=0,B=0,r=P(s)*m;
for(let j=0;j<n;j++)for(let x of [s,H]){
 let frac=(j+.5)/n,y=x*frac,v=w.length%2===0?y:1-y;
 let Y=v*(1-v),v1=sh(lamb*y)*sh(lamb*(x-y))/(lamb*sh(lamb*x));
 let a=f(8/Math.PI*v1),b=P(v)*m,dist=x/n;
 w.push(dist);u.push(v);S.push(f(v1));M.push(a+b);Z.push(a);g.push(Math.min(s,v)*(1-Math.max(s,v)));
 V+=dist*(3*v1+2*a*b+b*b);T+=dist*3*v1;
 E+=dist*dP(v)*a*m;
 r+=dist*t*t*g[g.length-1]*(a+b);
}
R=r*r;
for(let j=0;j<u.length;j++)for(let i=0;i<=j;i++){
 let y=u[i],v=u[j],c=w[i]*w[j]*(i===j?1:2),cov=0;
 if(i%2===j%2){
  let x=i%2===0?s:H,aa=i%2===0?y:1-y,bb=i%2===0?v:1-v;
  let rho=sh(lamb*aa)*sh(lamb*(x-bb))/(lamb*sh(lamb*x)*S[i]*S[j]);
  cov=(3-8/Math.PI)*rho*rho*S[i]*S[j];
 }
 B+=c*(M[i]*M[j]+cov)*(1+t*Math.min(v,y)*(1-Math.max(v,y))+t*(.5-y)*(.5-v)/(1+t/4));
 R+=c*t**4*g[i]*g[j]*cov;
}
let log=E-t*t*V+lamb*lamb*T/2-.5*t**3*B+1.5*Math.log(lamb*s/sh(lamb*s)*lamb*H/sh(lamb*H));
let value=Math.max(0,(h*t)**3*k/4-R/k)/(h*t);
return [Math.exp(log),value,Math.exp(log-.5*m*m*I)*value*P(s)/Math.sqrt(2*Math.PI*k**3)]
};
const integrate=(f,h,p=2,n=10,N=15,how=0)=>{
 let sum=0,s1=0,s2=0;
 for(let j=0;j<N;j++)for(let k=0;k<N;k++)for(let l=0;l<N;l++){
  let t=(j+.5)*4/N,s=(k+.5)/2/N,m=(l+.5)*2/N;
  let lambda=Math.sqrt(2*t*t+.8*t**3+.09*t**4+4*m*t),a=f(t,s,m,h,lambda,n,p), b=f(t,s,m,h,Math.SQRT2*t,n,p);
  let w=8/N**3*Math.exp(t)/(Math.PI*Math.sqrt(t*(1+t/4)));
  sum+=w*a[2];s1+=w*b[2];s2+=w*a[2]*b[1]/(a[1]||1);
 }
 return [sum,s1,s2]
};
console.log(integrate(f,1.55,2,18,12))
