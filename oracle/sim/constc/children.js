// Additional knots in the contact construction, brownian-constant.md section 3e.
// ECMAScript binary64, no dependencies. Run with node children.js.
"use strict";
const pi = 3.141592654, meanLo = 2.546479, meanHi = 2.546480, densityLo = .39894227;
const units = 1e12;

function certificate(N = 2048, M = 1024, H = 256, V = 512, R = 256, G = 16) {
    const {abs, floor, min, max, round} = Math;
    const check = ok => { if (!ok) throw Error("certificate check failed"); };
    const eps = 2 ** -49, tiny = 2 ** -900;
    const up = a => a + (abs(a) * eps + tiny);
    const dn = a => a - (abs(a) * eps + tiny);
    const mul = (a,b) => max(0, dn(a*b)); // only nonnegative arguments
    const sq = x => up(x*x);
    const cube = x => up(sq(x)*x);
    const root = a => {
        if (a <= 0) return 0;
        const x = up(Math.sqrt(a));
        check(dn(x*x) >= a);
        return x;
    };
    const lowerRoot = a => {
        if (a <= 0) return 0;
        const x = dn(Math.sqrt(a));
        check(x >= 0 && up(x*x) <= a);
        return x;
    };
    function lowerExp(x) {
        let a = dn(1 + x / 16777216);
        for (let i=0; i<24; i++) a = mul(a,a);
        return a;
    }
    const p = s => s*(1-s);
    const h = 1.625, bins = 4096, step = 1/R;
    // All spatial and integration grids are dyadic.
    for (const n of [N,M,H,V,R,G]) check(n>0 && n<=2048 && (n & (n-1))===0);
    check(V%G === 0 && G<=16);

    // Upper/lower bounds for sinh(sqrt(q))/sqrt(q) and its derivative.
    function series(q, bound) {
        check(q>=0 && q<=256);
        let a = bound===up ? 1.1 : 1, b = bound===up ? .001 : 0;
        for (let k=40; k>=1; k--) {
            const c = 2*k*(2*k+1);
            b = bound(bound(a+bound(q*b))/c);
            a = bound(1+bound(bound(q*a)/c));
        }
        return [a,b];
    }
    function normal(q) {
        const s = series(q,up)[0];
        return dn(1/up(s*root(s)));
    }
    // Moments against r^j (1-r)^k. Integrate the weights exactly on
    // each subinterval by expanding both factors in the local coordinate.
    const P = 256;
    const choose = [[1],[1,1],[1,2,1],[1,3,3,1]];
    const weights = [];
    for (let j=0; j<=3; j++) for(let k=0; k<=j; k++){
        const row = [];
        for(let i=0; i<P; i++){
            let w = 0;
            for(let a=0; a<=j; a++) for(let b=0; b<=k; b++){
                // Integrate x^a (1-x)^b on the unit cell.
                const f = [1,1,2,6,24,120,720,5040];
                const d = up(f[a]*f[b]/f[a+b+1]);
                let c = choose[j][a]*choose[k][b]/P;
                for(let l=a; l<j; l++) c *= i/P;
                for(let l=b; l<k; l++) c *= 1-(i+1)/P;
                for(let l=0; l<a+b; l++) c /= P;
                w = up(w+up(d*c));
            }
            row.push(w);
        }
        weights.push(row);
    }
    const cache = [];
    function moments(j){
        if(cache[j]) return cache[j];
        const q = j*j/4096;
        const [S,d] = series(q,up), [s,e] = series(q,dn);
        const mu = Array(10).fill(0);
        let lo = 0;
        function mean(i,bound,den,constant){
            if(i===0 || i===P) return 0;
            const r = i/P, v = 1-r;
            const K = bound(bound(p(r)*series(q*r*r,bound)[0])*series(q*v*v,bound)[0]);
            const w = bound(bound(constant*K)/den);
            return bound===up ? root(w) : lowerRoot(w);
        }
        for(let i=0; i<P; i++){
            const m = mean(i<P/2?i+1:i,up,s,meanHi);
            lo = dn(lo + mean(i<P/2?i:i+1,dn,S,meanLo)/P);
            for(let k=0; k<10; k++) mu[k] = up(mu[k]+up(weights[k][i]*m));
        }
        return cache[j] = {mu,lo,q,normal:normal(q),T:up(up(3*d)/s),t:dn(dn(3*e)/S)};
    }

    // On t in [a,b], split location in [u,U]. For the child take
    // harmonic frequency sqrt(2)*a and use sqrt(a^3 b) in the chord bound.
    function coefficients(a,b,u,U,child){
        const low = min(p(u),p(U));
        const high = u<=.5 && U>=.5 ? .25 : max(p(u),p(U));
        const scale = Math.sqrt(2*a*a+(child?0:a*a*a*(.8+.09*a)+2*a));
        let D = 0, A = 0, varA = 0, mean = 0, variance = 0, shift = 0;
        let B = 0, C = child ? 0 : -a, mass = 1;
        for(const [l,L] of [[u,U],[1-U,1-u]]){
            const r = up(L*root(L)), r0 = mul(l,lowerRoot(l));
            const F = moments(round(scale*64*L));
            const m = F.mu;
            // p(lr) = l r (1-l + l(1-r)), all terms nonnegative.
            let i = 1;
            const powers = [1,L,L*L,L*L*L];
            function moment(j){
                let y = 0;
                for(let k=0;k<=j;k++){
                    const w = up(choose[j][k]*up(powers[k]*[1,1-l,(1-l)*(1-l),(1-l)*(1-l)*(1-l)][j-k]));
                    y = up(y+up(w*m[i++]));
                }
                return up(powers[j]*y);
            }
            const f = moment(1), g = moment(2), j = moment(3);
            let upper = up(up(48*f)+up(8*(child?a*a:b*b)*g));
            if(!child){
                const P = up(up(f+g)+2*j);
                const M = up(up(2*m[0])+up(b*P));
                upper = up(upper+up(b*b*b*up(M/15)));
            }
            B = up(B+up(up(r*upper)-dn(8*r0*F.lo)));
            mass = mul(mass,F.normal);
            // Loss from changing each reference measure.
            const diff = up((child?a*a:b*b)*L*L - F.q/2);
            C = up(C + up(diff*(diff>=0?F.T:F.t)));
            D = up(D+up(L*L*F.T));
            A = up(A+up(r*m[0]));
            varA = up(varA+up(up(.454*cube(L))/dn(9.86+F.q)));

            // Smaller frequencies increase the random part of the chord.
            const k = floor(64*Math.sqrt(2)*a*l);
            check(k*k/4096<=2*a*a*l*l);
            const J = moments(k);
            mean = up(mean+up(r*J.mu[0]));
            variance = up(variance+up(up(.606*cube(L))/dn(9.86+J.q)));
            // Tent bound for the force at either outside endpoint.
            const tail = max(0,up(L-.7879));
            shift = up(shift+up(up(.44445*L)*up(.045+2*sq(tail))));
        }
        const t = child ? a : b;
        let Q = up(up(16/105)+up(8*t*t/315));
        if(child){
            // Divide by the full harmonic normalizer.
            const s = series(2*a*a,dn)[0];
            mass = mul(mass,mul(s,lowerRoot(s)));
        }else{
            Q = up(Q+up(b*b*b/2*up(up(4/225)+up(131*b/51975))));
            const J = up(up(sq(A)+varA)+up(up(b*D)/9.86));
            C = up(C+up(b*b*b/2*J));
        }
        const y = child ? root(a*a*a*b) : b*b;
        const coeff = up(8*high + up(y*up(shift+up(2*up(up(1+high)+2*sq(high))/15))));
        const K = dn(mul(mul(h*a,h*a),h*a)-up(sq(y)*variance));
        const offset = up(y*mean);
        return {low,mass,B,C,Q,coeff,offset,limit:lowerRoot(K)};
    }

    // Lower weights on successive z or w cells by a Gaussian recurrence.
    // The smaller endpoint density bounds the whole cell by log concavity.
    function gaussian(row){
        const {mass,B,C,Q} = row;
        return [mul(mass,lowerExp(-C)),lowerExp(dn(-B*step-Q*step*step)),
                lowerExp(-2*Q*step*step)];
    }

    // Bound the shift on the G blocks of child locations. Integrate at
    // the two ends of a block, then allow for the curvature in the mode.
    function forcing(i,time){
        const l=i/M,L=(i+1)/M,n=128;
        const rows=[];
        const t=time/2;
        let prev=0,other=0;
        for(let j=0;j<=G;j++){
            const v=j/G;
            let F=0,B=0;
            for(let k=0;k<n;k++){
                const x=k/n,y=(k+1)/n;
                const r=l*x,s=L*y;
                const q = r<=.5 && s>=.5 ? .25 : max(p(r),p(s));
                const d = min(p(r),p(s));
                const f = max(48*q-8,-dn(8*t*t*mul(d,d)+dn(2*t*t*t/15)));
                const z = x>=v ? (2-x-y)/(1-v) : (x+y)/v;
                F = up(F+up((f>=0 ? up(z):dn(z))*f)/n);
                B = up(B+up(up(z)*sq(2*q))/n);
            }
            if(j>0){
                const neg=(a,b)=>8*(1-2*a*(1+b)+a*a*(1+b+b*b));
                const u=(j-1)/G;
                const A=max(0,neg(l,u),neg(l,v),neg(L,u),neg(L,v));
                const curvature=max(96,16*t*t);
                rows.push([up(max(prev,F)+up(curvature*L*L/(48*G*G))),
                           up(max(other,B)+up(L*L/(12*G*G))), A]);
            }
            prev=F;
            other=B;
        }
        return rows;
    }

    const children = [];
    function childTable(index){
        if(children[index]) return children[index];
        const a=index/H, b=(index+1)/H+4/M+4/N;
        const values=[];
        for(let j=0;j<G;j++){
            const A=new Float64Array(bins+1);
            const B=new Float64Array(bins+1);
            for(let i=j*V/G;i<(j+1)*V/G;i++){
                const r=coefficients(a,b,i/V,(i+1)/V,true);
                if(r.limit<=r.offset || r.low===0) continue;
                let [old,ratio,decay]=gaussian(r);
                const scale=mul(mul(4*r.low,lowerRoot(r.low)),densityLo)/(R*V);
                for(let k=1;k<=4*R;k++){
                    const s=up(r.offset+up(k*step*r.coeff));
                    const m=min(bins,floor(dn(r.limit-s)*R));
                    if(m<=0) break;
                    const next=mul(old,ratio);
                    const w=mul(scale,min(old,next));
                    // Replace sqrt(K)-s by m/R, retain s in the
                    // decomposition 2s(y-c) + (y^2-c^2) for c<=y.
                    A[m]=max(0,dn(A[m]+mul(2*s,w)));
                    B[m]=max(0,dn(B[m]+w));
                    old=next;
                    ratio=mul(ratio,decay);
                }
            }
            let sum=0,linear=0,mass=0;
            const row=new Float64Array(bins+1);
            for(let k=bins;k>=1;k--){
                linear=dn(linear+A[k]);
                mass=dn(mass+B[k]);
                const delta=dn(linear+mul((2*k-1)*step,max(0,mass)));
                sum=dn(sum+max(0,delta)*step);
                row[k-1]=max(0,sum);
            }
            values.push(row);
        }
        return children[index]=values;
    }

    function slab(first,last){
        let total=0;
        for(let i=1;i<M-1;i++){
            const l=i/M,L=(i+1)/M, powers=up(L*root(L));
            const groups=[];
            for(let j=first;j<last;j++){
                const a=j*4/N,b=(j+1)*4/N;
                const index=floor(H*a*l);
                if(index===0) continue;
                const r=coefficients(a,b,l,L,false);
                if(r.limit<=r.offset) continue;
                const table=childTable(index);
                const time=floor(2*a);
                const env=groups[time] || (groups[time]=forcing(i,time));
                const coeff=env.map(([f,g,neg])=>up(powers*max(neg,up(f+up(b*b*g)))));
                let [old,ratio,decay]=gaussian(r);
                let sum=0;
                for(let k=1;k<=3*R;k++){
                    if(up(r.offset+up(k*step*r.coeff))>=r.limit) break;
                    const next=mul(old,ratio);
                    let gain=0;
                    for(let g=0;g<G;g++){
                        const z=Math.ceil(up(k*coeff[g]));
                        if(z<bins) gain=dn(gain+table[g][z]);
                    }
                    sum=dn(sum+mul(max(0,gain),min(old,next)));
                    old=next;
                    ratio=mul(ratio,decay);
                }
                // Integrate the first split density over both legs by reflection.
                const den=up(up(up(h*pi)*root(2*pi))*up(b*root(b*(1+b/4))));
                const w=dn(2*lowerRoot(r.low)/den);
                total=dn(total+mul(max(0,sum),w));
            }
        }
        return total*4/(M*N*R);
    }
    return {slab, h};
}

function verify(slabs) {
    // Round each of the eight lower sums down before adding.
    let credits = 0;
    for (const value of slabs) {
        if (!(value > 0 && value < 1)) throw Error("invalid subtotal");
        credits += Math.floor(value * units) - 1;
    }
    if (!(slabs.length === 8 && credits > 0.00477691 * units + 1)) {
        throw Error("additional saving too small");
    }
    return credits;
}

function standalone(credits) {
    // Standalone arithmetic assumes sections 3b and 3d. The full verifier
    // combines the integer credits with those certificates in bound.py.
    const numerator = 2197 * 62293 * 1e6 + 512 * 219174 * 1e6
                     - 832 * (49602 * 1e6 + credits);
    if (!(numerator + 1 < 0.24499 * 832e12)) throw Error("upper bound");
    return {additionalSaving: credits/units, upperBound: 0.24499};
}

const calc = certificate();
const sums = [];
for (let j = 0; j < 8; j++) {
    sums.push(calc.slab(Math.max(1,256*j),256*(j+1)));
}
const credits = verify(sums);
if (process.argv[2] === "--json") {
    console.log(JSON.stringify({eighths: 8 * calc.h, credits, units, pi, meanLo, meanHi, densityLo}));
} else {
    console.log(standalone(credits));
}
