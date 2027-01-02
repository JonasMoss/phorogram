// Zero-price local loss experiment in oracle/notes/knot-noise.md.
// Run with Node.js. No packages required. This samples the lattice problem.
// The paths are shared across radii, endpoints and central averages.
'use strict';

function check(ok, msg) {
    if (!ok) throw new Error(msg);
}

// xoshiro128** and Box-Muller. Each batch starts at its own seed.
function uniforms(seed) {
    let a = seed | 0, b = 0x243f6a88, c = 0x85a308d3, d = 0x13198a2e;
    return () => {
        const x = Math.imul(b, 5), t = b << 9;
        const out = Math.imul((x << 7) | (x >>> 25), 9) >>> 0;
        c ^= a; d ^= b; b ^= c; a ^= d; c ^= t;
        d = (d << 11) | (d >>> 21);
        return (out + 0.5) / 4294967296;
    };
}

function path(n, dx, uniform) {
    const w = new Float64Array(n + 1);
    for (let j = 1; j <= n; j += 2) {
        const r = Math.sqrt(-2 * dx * Math.log(uniform()));
        const theta = 2 * Math.PI * uniform();
        w[j] = w[j-1] + r * Math.cos(theta);
        if (j < n) w[j+1] = w[j] + r * Math.sin(theta);
    }
    return w;
}

// Use centred scores to avoid subtracting large total chord energies.
// The integral of the piecewise linear noise is common to fixed endpoints.
function edges(w, d, m) {
    const n = w.length - 1, dx = d / m, stride = m + 1;
    const area = new Float64Array(n + 1);
    const score = new Float64Array((n+1) * stride);
    const loss = new Float64Array(score.length);
    for (let j = 1; j <= n; ++j) {
        area[j] = area[j-1] + dx * (w[j] + w[j-1]);
        for (let k = m; k <= Math.min(2*m,j); ++k) {
            const i = j-k, l = k*dx, v = (w[j]-w[i])/l;
            const e = j*stride + k-m;
            score[e] = l * (v*v-l*l/12-w[i]-w[j]) + area[j]-area[i];
            loss[e] = l*l/12 + v*v;
        }
    }
    return {n, m, stride, score, loss};
}

// Measure the density at the origin (the cheaper incident bin at a cut),
// over one floor on either side, and over the middle half of the window.
function windowLoss(graph, radius) {
    const {n, m, stride, score, loss} = graph;
    const center = n/2, h = radius*m, left = center-h, right = center+h;
    check(Number.isInteger(center) && radius >= 4 && left >= 0, 'bad radius');
    const best = new Float64Array(n+1);
    const point = new Float64Array(n+1);
    const unit = new Float64Array(n+1);
    const half = new Float64Array(n+1);
    let p = Infinity, u = Infinity, v = Infinity, maxUnit = 0, fixed;
    for (let a = left; a <= left+2*m; ++a) {
        best.fill(-Infinity, a, a+m);
        best[a] = 0;
        point[a] = Infinity;
        unit[a] = half[a] = 0;
        for (let j = a+m; j <= right; ++j) {
            let top = -Infinity, arg = -1;
            const end = Math.max(a, j-2*m);
            const base = j*stride + j-m;
            for (let i = j-m; i >= end; --i) {
                const val = best[i] + score[base-i];
                if (val > top) {
                    top = val;
                    arg = i;
                } else if (val === top && top !== -Infinity) {
                    throw new Error('score tie in floating point');
                }
            }
            best[j] = top;
            const c = loss[base-arg];
            point[j] = arg <= center && center <= j ? Math.min(c, point[arg]) : point[arg];
            unit[j] = unit[arg] + c * Math.max(0, Math.min(j,center+m)-Math.max(arg,center-m));
            half[j] = half[arg] + c * Math.max(0, Math.min(j,center+h/2)-Math.max(arg,center-h/2));
            if (j >= right-2*m) {
                p = Math.min(p,point[j]);
                u = Math.min(u,unit[j]);
                maxUnit = Math.max(maxUnit, unit[j]);
                if (a === left && j === right) fixed = unit[j];
                v = Math.min(v,half[j]);
            }
        }
    }
    return [p, u/(2*m), v/h, fixed/(2*m), (maxUnit-u)/(2*m) < 1e-10 ? 1 : 0];
}

// Independent tiny-grid check. Enumerate even the widths above twice
// the floor. Use raw chord scores and integrate via elementary intervals.
function exhaustive(w, d, m, radius) {
    const dx = d/m, center = (w.length-1)/2, h = radius*m;
    const left = center-h, right = center+h;
    const ans = [Infinity,Infinity,Infinity];
    let maxUnit = 0, fixed;
    for (let a = left; a <= left+2*m; ++a) {
        for (let b = right-2*m; b <= right; ++b) {
            const local = new Float64Array(w.length);
            let top = -Infinity, winner;
            function visit(i, sum) {
                if (i === b) {
                    if (sum > top) {
                        top = sum;
                        winner = local.slice();
                    }
                    return;
                }
                for (let j = i+m; j <= b; ++j) {
                    const dy = w[j]-w[i] + ((j-center)**2-(i-center)**2)*dx*dx/2;
                    const length = (j-i)*dx;
                    local.fill(length**2/12+((w[j]-w[i])/length)**2, i, j);
                    visit(j, sum+dy*dy/length);
                }
            }
            visit(a,0);
            function avg(r) {
                let cost = 0;
                for (let i = center-r; i < center+r; ++i) cost += winner[i];
                return cost/(2*r);
            }
            ans[0] = Math.min(ans[0], winner[center-1], winner[center]);
            ans[1] = Math.min(ans[1], avg(m));
            ans[2] = Math.min(ans[2], avg(h/2));
            maxUnit = Math.max(maxUnit, avg(m));
            if (a === left && b === right) fixed = avg(m);
        }
    }
    return [...ans, fixed, maxUnit-ans[1] < 1e-10 ? 1 : 0];
}

function selfTest() {
    const rng = uniforms(1701);
    for (const d of [1.2, 1.9, 2.5]) for (const m of [1, 2, 3]) {
        const w = path(10*m, d/m, rng);
        const dp = windowLoss(edges(w,d,m),4);
        const brute = exhaustive(w,d,m,4);
        check(dp.every((x,i) => Math.abs(x-brute[i]) < 1e-10), 'enumeration mismatch');
    }
}

function batch(m, reps, seed, radii, d = 1.9) {
    const uniform = uniforms(seed);
    const n = 2*m*radii[radii.length-1];
    const moments = radii.map(() => Array.from({length:5}, () => [0,0]));
    for (let k = 0; k < reps; ++k) {
        const graph = edges(path(n,d/m,uniform),d,m);
        let previous = [0,0];
        for (let i = 0; i < radii.length; ++i) {
            const vals = windowLoss(graph, radii[i]);
            check(vals[0]+1e-10 >= previous[0] && vals[1]+1e-10 >= previous[1], 'nesting');
            check(vals[1] <= vals[3]+1e-10 && vals[0] >= d*d/12-1e-10, 'range');
            previous = vals;
            for (let j = 0; j < vals.length; ++j) {
                const z = vals[j], pair = moments[i][j];
                pair[0] += z;
                pair[1] += z*z;
            }
        }
    }
    return moments;
}

// Reflection about zero, with the integrated observations reflected.
// Flipping the spatial and height axes leaves the straight line unchanged.
function reflectionTest() {
    const rng = uniforms(937);
    for (const m of [4, 8, 16]) {
        const d = 1.9, w = path(16*m, d/m, rng);
        const g = edges(w,d,m), mirror = edges(w.slice().reverse(),d,m);
        for (const r of [4,6,8]) {
            const x = windowLoss(g,r), y = windowLoss(mirror,r);
            check(x.every((v,i) => Math.abs(v-y[i]) < 1e-9), 'reflection mismatch');
        }
    }
}

const runs = [
    [8,1024,19001,[4,5,6,7,8,12,16,24,32]],
    [16,1024,19002,[4,5,6,7,8,12]],
    [32,384,19003,[4,5,6,8]],
    [64,192,19004,[5,6,8]]
];
const header = ['steps','paths','seed','radius'];
for (const label of ['point','unit','half','fixed_unit','agreement']) {
    header.push(label, label+'_se');
}

function rows(spec, moments) {
    const [steps, reps, seed, radii] = spec;
    return moments.map((row,i) => {
        const values = [steps, reps, seed, radii[i]];
        for (const [sum,squares] of row) {
            const mean = sum/reps;
            const se = Math.sqrt(Math.max(0,squares-sum*mean)/(reps*(reps-1)));
            values.push(mean.toFixed(6), se.toFixed(6));
        }
        return values.join(',');
    });
}

function main(log) {
    selfTest();
    reflectionTest();
    log(header.join(','));
    for (const spec of runs) {
        for (const row of rows(spec, batch(...spec))) log(row);
    }
}

main(line => console.log(line));
