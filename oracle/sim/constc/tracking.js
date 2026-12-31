"use strict";

// Proposition 12. Each register holds the known future bits of one
// significance, with the nearest observation in the low bit.
const assert = require("node:assert/strict");
const fs = require("node:fs");

function gain({bits, limit, iterations, rewards}) {
    const width = bits.reduce((x, y) => x+y, 0);
    assert(bits.every(x => Number.isInteger(x) && x > 0));
    assert(width <= 19 && bits.length <= 3);
    assert(Number.isInteger(limit) && limit >= 1 && limit <= 7);
    assert(Number.isInteger(iterations) && iterations >= 2 && iterations <= 28);
    const size = 2**width, levels = 2**bits.length;
    assert.equal(rewards.length, 2*limit+1);
    for (const row of rewards) {
        assert.equal(row.length, 2);
        for (const edge of row) {
            assert.equal(edge.length, levels);
            assert(edge.every(x => Number.isInteger(x) && Math.abs(x) <= 14000000));
        }
    }

    const index = new Uint32Array(size*levels);
    const obs = new Uint8Array(size);
    for (let i = 0; i < size; i++) {
        for (let j = 0; j < levels; j++) {
            let next = 0, x = 0, offset = 0;
            for (let b = 0; b < bits.length; b++) {
                const len = bits[b], q = (i >> offset) & ((1 << len)-1);
                x = 2*x + (q & 1);
                next |= ((q >> 1) | (((j >> b) & 1) << (len-1))) << offset;
                offset += len;
            }
            index[i*levels+j] = next;
            obs[i] = x;
        }
    }

    // The value after n steps has magnitude at most n * 14000000.
    // All stores fit int32. Sums and divisions are exact in binary64.
    let v = new Int32Array(size*rewards.length), last;
    for (let t = 0; t < iterations; t++) {
        if (t === iterations-2) last = v;
        const w = new Int32Array(v.length);
        for (let k = -limit; k <= limit; k++) {
            const off = (k+limit)*size;
            const [minus, plus] = rewards[k+limit];
            const prev = off - (k === -limit ? 0 : size);
            const next = off + (k === limit ? 0 : size);
            for (let i = 0; i < size; i++) {
                // A forbidden move loses more than the full range of values.
                const r = k === limit ? -1000000000 : plus[obs[i]];
                const s = k === -limit ? -1000000000 : minus[obs[i]];
                let total = 0;
                for (let j = i*levels; j < (i+1)*levels; j++) {
                    const p = index[j];
                    total += Math.max(v[prev+p]+s, v[next+p]+r);
                }
                w[off+i] = Math.floor(total/levels);
            }
        }
        v = w;
    }
    let lo = Infinity;
    for (let i = 0; i < v.length; i++) lo = Math.min(lo, v[i]-last[i]);
    return lo;
}

console.log(gain(JSON.parse(fs.readFileSync(0, "utf8"))));
