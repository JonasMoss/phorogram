// Radius-six bounds on individual path sets, floor 19/10, price zero.
// Run with Node.js, no packages. See ../../notes/knot-noise.md.
// All score bounds, costs and certificate decisions use integers.
// Times and Brownian increments are integers in units of 1/(10000*m).
'use strict';

function check(p) {
    if (!p) throw Error('certificate check failed');
}

const min = (x,y) => x < y ? x : y;
const max = (x,y) => x > y ? x : y;
function add([a,b],[c,d]) { return [a+c,b+d]; }
function neg([a,b]) { return [-b,-a]; }
function mul([a,b],[c,d]) {
    return [min(min(a*c,a*d),min(b*c,b*d)), max(max(a*c,a*d),max(b*c,b*d))];
}
function sq([a,b]) {
    return [a <= 0n && b >= 0n ? 0n : min(a*a,b*b), max(a*a,b*b)];
}
const pt = x => [x,x];
const zero = pt(0n);

// An observed path on each mesh interval stays within eta of the chord
// between its actual endpoints. inc encloses the reference increments.
// At each observed node the path is within nodeError of the reference.
// Use refine subintervals per observed mesh step in the cut search.
// Interpolate only the coarse chord. Errors at interior fine nodes
// must still allow the entire bridge tube.
function problem(m, inc, eta, rate, cap, refine = 1, nodeError = 0n) {
    check(Number.isSafeInteger(m) && m >= 2 && m <= 1000000 && inc.length === 12*m);
    check(inc.every(([a,b]) => typeof a === 'bigint' && typeof b === 'bigint' && a <= b));
    check(typeof eta === 'bigint' && eta >= 0n);
    check(Number.isSafeInteger(rate) && rate > 0 && Number.isSafeInteger(cap) && cap > 0 && cap <= 10**9);
    check(Number.isSafeInteger(refine) && refine > 0 && m*refine <= 1000000);
    // Both the unit denominator and the number of steps multiply by
    // refine. Each subinterval of the chord has the old integer change.
    check(typeof nodeError === 'bigint' && nodeError >= 0n);
    m *= refine;
    nodeError *= BigInt(refine);
    eta = eta*BigInt(refine)+nodeError;
    inc = inc.flatMap(x => Array(refine).fill(x));
    const S = 10000n*BigInt(m), h = 19000n, d = h*BigInt(m), n = 12*m;
    const delta = [...inc, zero];
    const prefix = [zero], weighted = [zero];
    for (let i = 0; i < n; ++i) {
        prefix.push(add(prefix[i],delta[i]));
        weighted.push(add(weighted[i],mul(pt(BigInt(i)),delta[i])));
    }
    // For the interval sum over [i,j) take differences of like endpoints.
    // All coefficients in the two prefix sums are nonnegative.
    function range(p,i,j) {
        return [p[j][0]-p[i][0], p[j][1]-p[i][1]];
    }
    const values = delta.map(([a,b]) => [min(0n,a)-eta,max(0n,b)+eta]);
    const atNode = i => i%refine ? [-eta,eta] : [-nodeError,nodeError];
    const memo = new Map();
    // Bits indicate endpoints that can move in their cell. All other
    // endpoints are at mesh nodes. The final node has no outgoing cell.
    function edge(i,j,flags) {
        const key = 4*(i*(n+1)+j)+flags;
        if (memo.has(key)) return memo.get(key);
        const left = flags & 1, right = (flags & 2) && j < n;
        const r = left ? [0n,h] : zero, s = right ? [0n,h] : zero;
        const v = left ? values[i] : atNode(i), w = right ? values[j] : atNode(j);
        const D = range(prefix,i,j);
        const L = h*BigInt(j-i), l = [max(d,L-r[1]), L+s[1]];
        const [low, high] = sq(add(D,add(w,neg(v))));
        const Q = mul(pt(h),add(mul(pt(BigInt(i+j-1)),D),
                                  mul(pt(-2n),range(weighted,i,j))));
        const t = add(Q,add(mul(add(r,s),D),neg(mul(l,add(v,w)))));
        const a = add(mul(pt(h),t),add(mul(sq(s),delta[j]),neg(mul(sq(r),delta[i]))));
        // Centred scores in units 1/(12*h*S^3).
        const f = 12n*h*S*S;
        const lower = f*low/l[1]-h*l[1]**3n+12n*a[0];
        const upper = (f*high+l[0]-1n)/l[0]-h*l[0]**3n+12n*a[1];
        const overlap = max(0n,min(BigInt(j)*h,7n*d)-max(BigInt(i)*h+r[1],5n*d));
        const den = 12n*S*S*l[1]**2n;
        const num = (l[0]**2n-d*d)*l[1]**2n+12n*S*S*low;
        const cost = Number(min(BigInt(cap),BigInt(rate)*overlap*num/(2n*d*den)));
        const e = {lower, upper, cost};
        memo.set(key,e);
        return e;
    }
    return {m, n, cap, edge};
}

// Challenger interiors at mesh nodes. A strict gap is required on
// every edge. For a moving left endpoint reserve one extra mesh step.
function challenge(g,a) {
    const {m,n,edge} = g, nodes = [], result = [];
    for (let j = a+m+2; j <= n; ++j) {
        for (const end of (j >= 10*m ? [0,2] : [0])) {
            let best = edge(a,j,1+end).lower;
            for (let i = a+m+2; i+m < j; ++i)
                best = max(best,nodes[i]+edge(i,j,end).lower);
            if (end) result[j] = best;
            else nodes[j] = best;
        }
    }
    return result;
}

// Keep the highest optimistic score at each cumulative cost below cap.
// A cheaper state with at least the same score dominates permanently.
function certify(g) {
    const {m,n,cap,edge} = g;
    let bound = cap;
    for (let a = 0; a <= 2*m; ++a) {
        const need = challenge(g,a);
        const states = [];
        states[a] = [[0,0n]];
        for (let j = a+m; j <= n; ++j) {
            const bucket = [];
            for (let i = max(a,j-2*m); i <= j-m; ++i) {
                if (!states[i]) continue;
                const e = edge(i,j,3);
                for (const [cost,score] of states[i]) {
                    const k = cost+e.cost;
                    if (k >= bound) break;
                    const x = score+e.upper;
                    if (bucket[k] === undefined || x > bucket[k]) bucket[k] = x;
                }
            }
            let high;
            const keep = [];
            for (let k = 0; k < bucket.length; ++k) {
                const x = bucket[k];
                if (x === undefined || (high !== undefined && x <= high)) continue;
                high = x;
                if (j >= 10*m && x >= need[j]) {
                    bound = k;
                    if (!bound) return 0;
                    break;
                }
                keep.push([k,x]);
            }
            if (keep.length) states[j] = keep;
        }
    }
    return bound;
}

// A triangular noise peak of height A on [-d/2,d/2] and zero outside.
// Every mesh increment is within error of its nominal value.
function peak(m,A,error) {
    check(m%2 === 0);
    const change = 20000n*BigInt(A);
    return Array.from({length:12*m},(_,i) => {
        const z = 2*i < 11*m || 2*i >= 13*m ? 0n : i < 6*m ? change : -change;
        return [z-error,z+error];
    });
}

// Check every admissible cell-index sequence at m=2 without pruning.
// Also enumerate all strict challengers for the same moving endpoints.
function brute(g) {
    const {m,n,cap,edge} = g;
    let bound = cap;
    for (let a = 0; a <= 2*m; ++a) {
        const need = [];
        function walk(i,total) {
            const start = i+m+(i===a ? 2 : 1);
            for (let j = start; j <= n; ++j) {
                if (j >= 10*m) {
                    const reward = total+edge(i,j,i===a ? 3 : 2).lower;
                    if (need[j] === undefined || reward > need[j]) need[j] = reward;
                }
                walk(j,total+edge(i,j,i===a ? 1 : 0).lower);
            }
        }
        function visit(i,total,cost) {
            if (i >= 10*m && total >= need[i]) bound = min(bound,cost);
            for (let j = i+m; j <= min(n,i+2*m); ++j) {
                const e = edge(i,j,3);
                visit(j,total+e.upper,cost+e.cost);
            }
        }
        walk(a,0n);
        visit(a,0n,0);
    }
    return bound;
}

// Integrate a box of mesh heights on 24 consecutive steps of length
// 19/20. The nominal heights have increments 0 except for +8 and -8.
// Errors in heights are at most 1/10, starting with zero error.
// All univariate coefficient arrays list the constant term first.
function factorial(n) {
    let p = 1n;
    for (let j = 2n; j <= n; ++j) p *= j;
    return p;
}
function choose(n,k) {
    return factorial(n)/(factorial(k)*factorial(n-k));
}

// Degree n Taylor sum for exp(-a/b), with its denominator.
function taylor(a,b,n) {
    const den = factorial(n)*b**n;
    let num = 0n;
    for (let j = 0n; j <= n; ++j)
        num += den/(factorial(j)*b**j)*(-a)**j;
    return [num,den];
}

function massCheck() {
    // One bridge stays within 0.6 with probability at least 0.1569.
    // Use the first three terms of the alternating bridge tail.
    const [u,D] = taylor(72n,95n,36n);
    const [v,d] = taylor(288n,95n,35n);
    const [w,E] = taylor(648n,95n,36n);
    check(D === E && 10000n*(d*(D-2n*u-2n*w)+2n*v*D) > 1569n*d*D);
    // 0.2 / sqrt(2 pi h) > 0.08186 and exp(-1280/19) > 5.52e-30.
    check(8186n**2n*2n*3141593n*19n*25n < 100000n**2n*1000000n*20n);
    const [a,b] = taylor(20n,19n,19n);
    check(a > 0n && a**64n*10n**32n > 552n*b**64n);

    const N = 15n, F = factorial(N)*190n**N, H = factorial(4n*N+1n);
    // Each Taylor polynomial below is positive. Its error is at most
    // exp(2)*2^16/16! < exp(-2), since exp(2) < 8.
    check(64n*2n**16n < factorial(16n));
    // Polynomial in t = new error minus old error, in tenths.
    // Lower bound for exp(-(20*A*t+t^2)/190), scaled by F.
    function kernel(A) {
        const p = Array(2*Number(N)+1).fill(0n);
        for (let i = 0n; i <= N; ++i) {
            const z = F/(factorial(i)*190n**i)*(-1n)**i;
            for (let j = 0n; j <= i; ++j)
                p[Number(i+j)] += z*choose(i,j)*(20n*A)**(i-j);
        }
        return p;
    }
    const deg = Number(2n*N);
    const terms = Array.from({length:deg+1},(_,j) =>
        Array.from({length:j+1},(_,k) =>
            choose(BigInt(j),BigInt(k))*(-1n)**BigInt(j-k)));
    // Integrate p(x)*x^j over uniform x on [-1,1], scaled by H.
    function moment(p,j) {
        let sum = 0n;
        for (let i = j%2; i <= deg; i += 2)
            sum += p[i]*(H/BigInt(i+j+1));
        return sum;
    }
    const flat = kernel(0n);
    let p = flat; // the initial height error is zero
    for (let i = 1; i < 24; ++i) {
        const r = i === 11 ? kernel(8n) : i === 12 ? kernel(-8n) : flat;
        const moments = p.map((_,j)=>moment(p,j));
        const next = p.map(()=>0n);
        for (let j = 0; j <= deg; ++j)
            for (let k = 0; k <= j; ++k)
                next[k] += r[j]*terms[j][k]*moments[j-k];
        p = next;
    }
    const num = moment(p,0)*552n*(8186n*1569n)**24n;
    const den = 10n**32n*(F*H*100000n*10000n)**24n;
    const units = num*10n**77n/den;
    check(units >= 400n);
    return units;
}

function main(log) {
    for (const A of [0,6,20]) {
        const g = problem(2,peak(2,A,30n),200n,100,100);
        check(certify(g) === brute(g));
    }
    for (const r of [20000n,40000n,80000n,120000n]) {
        const g = problem(2,Array(24).fill([r-20n,r+20n]),200n,100,100);
        check(certify(g) > 0 && certify(g) === brute(g));
    }

    // Separate intervals on all 48 increments.
    const m = 4, error = 1000n*BigInt(m), tube = 6000n*BigInt(m);
    const first = certify(problem(m,peak(m,10,error),tube,100,100));
    check(first === 82);
    log('Increment box excess in hundredths: '+first);

    // The same 24 height observations for all four cut resolutions.
    const spike = peak(2,8,0n);
    const example = refine => problem(2,spike,12000n,100,100,refine,2000n);
    const results = [1,2,3,4].map(r => certify(example(r)));
    check(results.join() === '0,0,20,90');
    log('Height box excess in hundredths: '+results.join(', '));
    check(certify(problem(2,peak(2,0,0n),12000n,100,100,4,2000n)) === 0);
    // Without score tests the cheap half-shifted list must survive.
    const noTest = example(4);
    const original = noTest.edge;
    noTest.edge = (i,j,f) => ({...original(i,j,f), upper:0n, lower:0n});
    check(certify(noTest) === 0);
    log('Height box probability lower bound in units of 1e-77: '+massCheck());
}

main(line => console.log(line));
