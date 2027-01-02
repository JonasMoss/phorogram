# A finite-grid reduction for moving runs

The count lower bound allows a grid chosen to fit the counts. The upper bound has to work on **every** mesh, uniformly in the horizon. Here is the reduction used in Lean. [Stage G](../lean/PseudoRegular/StageG.lean) proves both long-window estimates and the price limit. The argument below explains the discrete cover used in Lean and its relation to the [small-budget draft](../note/pseudo-small.tex).

## The common correction

Write $v=6^{-1/3}$, let $\delta>0$ be the mesh, set $x=\min(v\delta,2)$ and define $h_d=x(1-dx)_+$. For independent standard normals $g_k$ use the additive process
$$
 B_n=-\sum_{k<n}\left[h_0(g_k^2-1)+2\sum_{d=1}^k h_d g_k g_{k-d}\right].
$$
The minus sign agrees with the convention in [LogWindow](../lean/PseudoRegular/LogWindow.lean). Each pair belongs to its later index. It can reach left of the run, and contributions telescope exactly when runs are joined.

Consider $q$ bins of $w$ atoms, starting at $i$. Put $\ell=qw\delta$ and $s=wv\delta$. The deterministic penalty is $G=q(s-1)^2(2+s)/2$. [WindowResidual](../lean/PseudoRegular/WindowResidual.lean) gives the identity
$$
 K\ell-\text{run cost}-(B_{i+qw}-B_i)=N-G .
$$
Here $N$ is a centered quadratic form. In the row at offset $r$ in a bin its coefficient at lag $d$ is $h_d-1_{\{d\le r\}}/w$. The squared matrix norm $F$ counts each off-diagonal entry twice.

## Why the coefficient survives discretization

For $s\le4/3$, the cap in $x$ is inactive. The row bound from [WindowTriangle](../lean/PseudoRegular/WindowTriangle.lean) is
$$
 h_0^2+2\sum_{d=1}^k h_d^2\le 2x/3+x^3/2 .
$$
It follows by telescoping differences of positive-part cubes at half steps. Dropping the positive part in the cross term gives a lower bound on the overlap with the bin projection. Its contribution before division by $w$ is at least $w^2x-(w^3-w)x^2/3$. Thus the energy per bin is bounded by
$$
 w(2x/3+x^3/2)+1-\frac2w\left[w^2x-(w^3-w)x^2/3\right]
 =\frac13+\frac23(s-1)^2+x^2(s/2-2/3).
$$
The last term is nonpositive. This cancellation is useful even on coarse meshes. [WindowEnergy](../lean/PseudoRegular/WindowEnergy.lean) proves $F\le q(1/3+2(s-1)^2/3)$ in this range and $F\le 3v\ell+q$ everywhere.

## Two long-window estimates

Fix a grid point. All runs below contain that point and have $\ell\in[L,2L]$. Write $S=\sqrt{L\log L}$. Both estimates must be uniform over the mesh, horizon and point.

1. **Coarse moment.** Bound $(N-G/2)/S$ simultaneously by a variable with uniformly bounded eighth moment.
2. **Near-optimal scan.** For every fixed $A,a>0$, show that the probability that some run with $G\le AS$ has $N>\sqrt{v\ell\log(1+\ell)}+aS$ tends to zero.

[WindowNear](../lean/PseudoRegular/WindowNear.lean) proves that the second test only involves
$$
 (s-1)^2\le (2A/v)\sqrt{\log L/L},\qquad F\le (v/3+o(1))\ell .
$$
For the other runs, a positive gain requires the coarse variable to exceed $A/2$. Markov's inequality makes this probability arbitrarily small. [WindowProbability](../lean/PseudoRegular/WindowProbability.lean) uses the eighth moment to control the fourth moment on exceptional events. For any $\eta>0$, on sufficiently long bands the excess of $N-G$ over the sharp envelope is then bounded by $W$ with $E W^4\le\eta S^4$.

## From the quadratic tail to a moving-window bound

For a symmetric matrix $A$ with squared entry sum at most $V>0$ and absolute row sums at most $b$, [QuadGaussian](../lean/PseudoRegular/QuadGaussian.lean) proves
$$
 \Pr\{g^\top A g-\operatorname{tr}A\ge 2\sqrt{Vu}+2\min(b,\sqrt V)u\}\le e^{-u},\qquad u>0.
$$
Diagonalize, rotate the finite standard normal vector and multiply the scalar moment generating functions. The log moment generating function at $s>0$ is at most $s^2V/(1-2bs)$ for $2bs<1$. The Chernoff optimizer is $s=\sqrt u/(\sqrt V+2b\sqrt u)$. The spectral radius also has the bound $\sqrt V$. [QuadRun](../lean/PseudoRegular/QuadRun.lean) applies the estimate with $b=5$ for a run and $b=10$ for a difference.

### Covering all resolutions by phase

Write $B$ here for an upper bound on the frequency $1/(w\delta)$ with $B\ge\max(1,v)$. Record the distance from the left endpoint to the fixed point, the length, the phase at the point and the frequency. Use boxes of widths $hL,hL,h,h/L$, respectively. [PhaseDistance](../lean/PseudoRegular/PhaseDistance.lean) bounds the squared matrix distance within one box by $110hBL$. In the common interior the phases differ by at most $3h$ modulo a cycle. When they wrap around, at least one phase is in the last $3h$ of its cycle. [PhaseCount](../lean/PseudoRegular/PhaseCount.lean) bounds the number of affected atoms by counting backwards from the right boundary of each bin. There is no additive rounding error per bin. This is why the phase description works down to arbitrarily small scales.

[PhaseNet](../lean/PseudoRegular/PhaseNet.lean) takes $h=1/(110BL16^k)$ at level $k\ge0$. Each run has an actual representative within squared distance $16^{-k}$. There are at most $K_0 16^{4k}$ representatives, where $K_0=100BL(110BL)^4$. Two successive representatives of the same run are within squared distance $4/16^k$. The fine-scale version of the tail above, with parameter $u+100(k+1)$, pays for all pairs at all levels. The sum of the thresholds is bounded by $2000u$ for $u\ge1$. [PhaseChain](../lean/PseudoRegular/PhaseChain.lean) thus reduces the scan to level zero outside an event of probability at most $K_0^2e^{-u}$. This version uses the same phase coordinates at every resolution.

### Coarse moment and sharp constant

For each count $q$, take $B=1+v+q/L$ and $u=100(\log(L+q)+t)$, $t\ge1$. The level-zero union bound and the chaining error give a noise bound $2\sqrt{(6vL+q)u}+2010u$. The exceptional probabilities sum to at most $e^{-t}$ by comparison with $e^{-t}(1/(q+1)-1/(q+2))$. Half the deterministic penalty absorbs the large-count terms. [RoughScan](../lean/PseudoRegular/RoughScan.lean) obtains the eighth moment from these exponential tails.

For the sharp bound, the near-optimal width restriction limits the frequency range to $O((\log L/L)^{1/4})$. At any fixed $h>0$, [PhaseBoxes](../lean/PseudoRegular/PhaseBoxes.lean) therefore needs at most $L^{3/4+\varepsilon}$ representatives for large $L$. Use $u=(3/4+2\varepsilon)\log L$ on these representatives. The leading coefficient approaches
$$
 2\sqrt{(v/3)(3/4)}=\sqrt v.
$$
[PhaseSharp](../lean/PseudoRegular/PhaseSharp.lean) compares these representatives with the level-zero set using $u=30\log L$. The discrepancy is bounded by $O(\sqrt{hL\log L}+\log L)$ for fixed frequency bound. Choose $h$ small enough for the requested slack, then let $L$ grow. This proves the sharp estimate uniformly over the mesh and horizon.

## From one band to all lengths

[WindowShort](../lean/PseudoRegular/WindowShort.lean) handles every bounded range of lengths unconditionally. A one-row fourth moment of order $x^2$, cancellation of the cubic cross term, and a dyadic maximal inequality give fourth moments of order $L^2$ for the oscillation of $B$ on a neighborhood of size $4L$. Nonnegativity of the actual run cost suffices here.

Combining the short and long estimates gives $E W^4\le L^2(C_\eta+\eta\log^2(1+L))$. For any fixed $\epsilon>0$, the sharp envelope satisfies, for large $t$ and every $\ell>0$,
$$
 \sqrt{v\ell\log(1+\ell)}+c(t+\ell\log t/t)
 \le t+(v/2+\epsilon/2)\ell\log t/t
$$
for some $c>0$. Pay the remaining error on each band with $W^4/[L c^3(t+L\log t/t)^3]$. Writing $u=L\log t/t^2$, [WindowScan](../lean/PseudoRegular/WindowScan.lean) bounds its expectation by
$$
 \frac{64\eta}{c^3}\frac{\log t}{t}
 \left(\frac{1}{1+u}-\frac{1}{1+2u}\right).
$$
The difference telescopes from the first grid cell to the whole horizon. Taking $\eta=\epsilon c^3/128$ pays at most the other half of the error allowance. The two long-window estimates therefore imply the full price asymptotic by the verified theorem `largePrice_of_scan`.
