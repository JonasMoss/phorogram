// Lower bound for the continuum cost on the central interval, d=19/10.
// Run with Node.js. Arithmetic on probabilities and costs uses BigInt.
'use strict';
function check(p) { if (!p) throw Error('bound failed'); }

const scale = 10n**12n, grid = 200, lengthMesh = 2000;
const G = BigInt(grid), step = 2n*G*G;
const density = 398942n;
check(density**2n*2n*3141593n < 1000000n*10n**12n);

// Bound exp(-i/(2 grid^2)) by iterating the cubic and quadratic Taylor bounds.
function exponentials(size) {
    const den = 6n*step**3n;
    const top = den-6n*step*step+3n*step;
    const lo = new BigUint64Array(size+1), hi = new BigUint64Array(size+1);
    lo[0] = hi[0] = scale;
    for (let i = 1; i <= size; ++i) {
        lo[i] = lo[i-1]*(top-1n)/den;
        hi[i] = (hi[i-1]*top+den-1n)/den;
    }
    return {lo,hi};
}

function distribution(c,k,lo,hi) {
    const f = [0n];
    for (let i = 1; i <= c; ++i) {
        let total = 0n;
        for (let j = 1; j < 4*grid; ++j) {
            const z = c-i+j+1;
            total += lo[z*z]*(scale-hi[4*i*j])*(scale-hi[4*k*j]);
        }
        // A lower CDF, monotonised before differencing.
        const y = total*density/(scale*scale*G*1000000n);
        f.push(y > f[i-1] ? y : f[i-1]);
    }
    check(f[c] < scale);
    return f;
}

// Minimum scaled excess over widths in [1,2], rounded down to millionths.
// c,k,i are in units of 1/grid. A = 6859/12000.
function cost(c,k,i) {
    const N = BigInt(lengthMesh);
    let best = 10000000n;
    for (let j = 0n; j < N; ++j) {
        const bias = 6859n*(2n*N+j)*j*1000000n/(12000n*N*N);
        if (bias >= best) break;
        const x = BigInt(c-i)*N-BigInt(k)*(j+1n);
        const y = G*(N+j+1n);
        const candidate = bias+(x > 0n ? x*x*1000000n/(y*y) : 0n);
        if (candidate < best) best = candidate;
    }
    return best;
}

function localBound() {
    // Pairs in hundredths, converted below to units of 1/grid.
    check(grid === 200);
    const pairs = [[110,650],[120,360],[120,240],[130,180],[140,160],[150,120],
                   [160,100],[170,100],[180,80],[190,60],[210,60],[220,60],[230,40]];
    const {lo,hi} = exponentials(4*1300*4*grid);
    const tails = [];
    for (const [c,k] of pairs.map(row => row.map(x=>2*x))) {
        const f = distribution(c,k,lo,hi);
        for (let i = 2; i < c; ++i) {
            const a = cost(c,k,i);
            if (!a) continue;
            let mass = 0n;
            for (let j = 1; j <= i; ++j)
                mass += (f[j]-f[j-1])*f[i-j];
            tails.push([a, 2n*mass]);
        }
    }
    // At each level use the strongest tail, never add overlapping events.
    tails.sort(([x],[y])=> Number(y-x));
    let integral = 0n, prev = tails[0][0], prob = 0n;
    for (const [x,p] of tails) {
        integral += (prev-x)*prob;
        if (p > prob) prob = p;
        prev = x;
    }
    integral += prev*prob;
    check(prob <= scale*scale);
    return 361n*1000000n/1200n + 10n*integral/(19n*scale*scale);
}

function main(log) {
    const millionths = localBound();
    check(millionths > 304900n);
    log('Geometry only, in millionths: '+millionths);

    // Check (B6) using pi > 3.14. The base squared is 8*m*pi*d/196.
    for (const [m, exponent] of [[32n,24n],[64n,72n]]) {
        check((8n*m*314n*19n)**m >
              10n**(4n+exponent)*(1000n*196n)**m);
    }
}

main(line => console.log(line));
