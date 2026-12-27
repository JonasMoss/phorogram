// Simulation only. Replay the pilot comparison of refinements on one path.
// Run with node pilot.js. These grid costs do not enter the certificates.
"use strict";

function pilot(n, duration, scales, seed) {
    const steps = n * duration;
    const path = new Float64Array(steps + 1);
    const forward = new Float64Array(steps + 1);
    const smooth = new Float64Array(steps + 1);
    function uniform() {
        seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
        return (seed + 0.5) / 4294967296;
    }

    // Simulate at unit smoothing scale. Change h in the costs by scaling.
    const decay = Math.exp(-1 / n);
    for (let i = 1; i <= steps; i++) {
        const amplitude = Math.sqrt(-2 * Math.log(uniform()) / n);
        path[i] = path[i - 1] + amplitude * Math.sin(2 * Math.PI * uniform());
        forward[i] = decay * forward[i - 1] + (1 - decay) * path[i];
    }
    let backward = path[steps];
    for (let i = steps; i >= 0; i--) {
        smooth[i] = (forward[i] + decay * backward) / (1 + decay);
        backward = decay * backward + (1 - decay) * path[i];
    }

    const rows = scales.map(h => ({h, original: 0, quartic: 0, twoLevels: 0,
                                    bestSingle: 0, lowerHull: 0}));
    const phi = x => 4 * (x * (1 - x)) ** 2;
    let start = -1, sign = 1;
    let residual = [];

    function chargeGap(end) {
        const last = end - start;
        const length = last / n;
        const height = [0];
        for (let i = 1; i < last; i++) {
            const r = (i / n) / length;
            height.push(residual[i] + sign * (smooth[start + i] -
                smooth[start] * (1 - r) - smooth[end] * r));
        }
        height.push(0);

        // The second level tries the same rule on the remainder after
        // subtracting the first barrier. Section 3e permits any child knot.
        function minimum(left, right, z = 0) {
            let index = -1, value = Infinity;
            for (let i = left + 1; i < right; i++) {
                const rest = residual[i] - z * phi(i / last);
                const ratio = rest / phi((i - left) / (right - left));
                if (ratio < value) {
                    index = i;
                    value = ratio;
                }
            }
            return [index, value];
        }
        function change(left, right, i) {
            if (i < 0) return [0, 0];
            const u = (i - left) / n, v = (right - i) / n;
            const delta = height[i] - (u * height[right] + v * height[left]) / (u + v);
            return [u * v * (u + v) / 4, delta ** 2 * (u + v) / (u * v)];
        }

        const [k, z] = minimum(0, last);
        const first = change(0, last, k);
        const left = k < 0 ? [0, 0] : change(0, k, minimum(0, k, z)[0]);
        const right = k < 0 ? [0, 0] : change(k, last, minimum(k, last, z)[0]);

        for (const row of rows) {
            const scale = row.h ** 3;
            const divisor = row.h * duration;
            const bias = scale * length ** 3 / 12;
            const base = bias + (smooth[end] - smooth[start]) ** 2 / length;
            const saving = ([b, q]) => scale * b - q;
            const both = saving(first) + Math.max(0, saving(left)) + Math.max(0, saving(right));
            let best = 0;
            for (let i = 1; i < last; i++) {
                best = Math.max(best, saving(change(0, last, i)));
            }
            row.original += base / divisor;
            row.quartic += (base - Math.max(0, saving(first))) / divisor;
            row.twoLevels += (base - Math.max(0, both)) / divisor;
            row.bestSingle += (base - best) / divisor;

            // Alternative heuristic. Take vertices of the lower convex
            // hull after subtracting a parabola, then cost the original heights.
            const curve = Math.sqrt(scale);
            const x = [0], y = [0];
            for (let i = 1; i <= last; i++) {
                const t = i / n;
                const f = height[i] - curve * t * (length - t) / 2;
                if (f > 0) continue;
                let j = x.length - 1;
                while (j >= 1 && (f - y[j]) * (x[j] - x[j - 1]) <=
                       (y[j] - y[j - 1]) * (t - x[j])) {
                    x.pop();
                    y.pop();
                    j--;
                }
                x.push(t);
                y.push(f);
            }
            let refined = 0;
            for (let j = 1; j < x.length; j++) {
                const width = x[j] - x[j - 1];
                const delta = y[j] - y[j - 1] +
                    curve * width * (length - x[j] - x[j - 1]) / 2;
                refined += scale * width ** 3 / 12 + delta ** 2 / width;
            }
            row.lowerHull += (base - bias + refined) / divisor;
        }
    }

    // Approximate within-cell minima by the Brownian bridge formula.
    // The smoother depends on the path. Use the left grid point for
    // each cell and omit the two incomplete gaps at the ends of the path.
    for (let i = 0; i < steps; i++) {
        const a = path[i] - smooth[i], b = path[i + 1] - smooth[i + 1];
        const difference = Math.abs(a) - Math.abs(b);
        const low = (Math.abs(a) + Math.abs(b) -
            Math.sqrt(difference ** 2 - 2 * Math.log(uniform()) / n)) / 2;
        if (a * b < 0 || low < 0) {
            if (start >= 0) chargeGap(i);
            start = i;
            sign = Math.sign(b);
            residual = [0];
        } else if (start >= 0) {
            residual.push(low);
        }
    }
    for (const row of rows) {
        if (!(0 < row.twoLevels && row.twoLevels <= row.quartic &&
              row.bestSingle <= row.quartic && row.quartic <= row.original)) {
            throw Error("Inconsistent pilot costs");
        }
    }
    return rows;
}

console.table(pilot(256, 12000, [1.45, 1.55, 1.65, 1.75, 1.85], 921));
