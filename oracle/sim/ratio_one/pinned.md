# Direct sampling for the two-bridge test

[Criterion and notation](../../notes/micro-excursions.md) §3.
The program [pinned.cpp](pinned.cpp) draws independent marked Brownian
bridges with zero heights imposed at both ends. It evaluates the
zero-price optimum and records $X=F_t(\min(1,d))$, labeled F1, and the
unclipped count $N$. Only F1 is a fixed-cutoff reward from the criterion.
For each pair report the mean of $((XL'-X'L)/S)^2$ with one Monte Carlo
standard error. The ratio column is $\sum X/\sum L$ over all bridges.

| $S$ | pairs | F1 ratio | F1 mean square | N ratio | N mean square |
|---:|---:|---:|---:|---:|---:|
| 16 | 400 | 0.964 | 0.182 (0.020) | 1.132 | 0.246 (0.026) |
| 64 | 400 | 1.098 | 0.113 (0.014) | 1.263 | 0.150 (0.018) |
| 256 | 400 | 1.164 | 0.077 (0.009) | 1.327 | 0.110 (0.014) |

The discrepancy decreases while the ratio of means still changes
appreciably. Three scales give little information about an asymptotic
decay exponent. The pinned counts include both end effects.

## Reproduction

From this directory, using GCC with libstdc++ and Python 3, run

```bash
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic pinned.cpp -o /tmp/pinned
/tmp/pinned 20 500 3912 check >/tmp/full-check.csv
for s in 16 64 256
do
    /tmp/pinned "$s" 400 "$((180000+s))" >"/tmp/bridge-$s.csv"
done
python3 -B pinned_summary.py /tmp/bridge-{16,64,256}.csv
```

The check run compares to unpruned dynamic programming using raw
costs throughout the deterministic full height box. All 1,000
comparisons passed for cost, count and F1. Exact seeds can depend on
the standard library and floating-point format. The algorithm uses
long double arithmetic and a small upward allowance on cost bounds.
There is no duration mesh, fixed transition cap or discarded sample.

## Bridge law

Take $t=S U^{2/3}$ for uniform $U$ and $L=\sqrt{-2t\log V}$
for an independent uniform $V$. Conditional on these, the clock on
$[0,L]$ is the inverse Brownian local time conditioned on $\tau_L=t$,
by the occupation disintegration in the proof of (6). Write
$p_l(t)=l(2\pi t^3)^{-1/2}\exp(-l^2/(2t))$ for the stable density.
Two calculations allow sampling only as much of the clock as needed.

* At an interval of local lengths $a,b$ and known total duration $t$,
  the first duration $u$ has density $p_a(u)p_b(t-u)/p_{a+b}(t)$.
  With $x=u/(t-u)$ the density is proportional to
  $(1+x)x^{-3/2}\exp(-(a^2/x+b^2x)/(2t))$.
  Draw $x$ from the inverse Gaussian with mean $a/b$ and shape $a^2/t$
  with probability $b/(a+b)$. Otherwise swap $a,b$ and reciprocate.
  The code uses the Michael–Schucany–Haas sampler.
* Sample a jump with probability proportional to duration.
  Its location is uniform. Its size $j$ has density
  $(j/t)(2\pi)^{-1/2}j^{-3/2}p_L(t-j)/p_L(t)$ by Poisson insertion.
  Consequently $j/(t-j)=tZ^2/L^2$ with $Z$ standard normal.
  After removing it the remaining clock has the original bridge law
  with total duration $t-j$. Repeat until that duration is at most one.
  Indeed the reciprocal remaining duration increases by $Z^2/L^2$
  at each step. All residual increments are retained.

## Bounding the search

On a path reaching height $y$, the kinetic term is at least $4y^2/t$.
The direct edge therefore gives a full box $|y|\le t^2/\sqrt{48}$.
Expose Poisson marks in a centered height band up to $t^{3/4}$ or the
full box, whichever is smaller. Conditional on the clock increments
between these marks and the exposed jumps, refine each remaining
increment by the stable split law when adding a new band. Each new
band uses independent Poisson marks given the past.

If a feasible cost is $C$, subtract the sum of $j^3/12$ over the
exposed jumps to obtain $U_*$. This bounds the kinetic term of
every better path, so it suffices to reach $|y|\le\sqrt{t U_*}/2$.
Double the band up to this bound or the full box, updating the bound
at each solve. For dynamic programming subtract the cubes of **all
consecutive mark spacings** divided by 12. Their sum dominates the
exposed jump contribution. All resulting edge costs are nonnegative,
and extending an edge of duration $d$ by an adjacent spacing $a$
increases its reduced cubic cost by $ad(a+d)/4$. Thus a predecessor
scan can stop when this cumulative bias exceeds the best current
value or the cap from the previous feasible path. The positive
increments avoid cancellation near a very long excursion.
