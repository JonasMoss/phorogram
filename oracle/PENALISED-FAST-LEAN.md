# Fast shrinking floors and the upper penalty transition in Lean

[FastPrice.lean](lean/Penalised/FastPrice.lean) proves a stability result
for the comparison in [How much to charge, §4](notes/width-optimal-price.md).
The empirical inequalities below are hypotheses. The earlier
[exact cell calculation](lean/Penalised/Price.lean) supplies the cubic
identity. The new theorem allows random errors in the objective, the
bias bound and the noise bound, as well as a moving price.

## Reading the result

For $w_n=o(n^{-1/3})$ write $\Lambda=2\log(n^{-1/3}/w_n)$,
$h=(\Lambda/n)^{1/3}$ and $d=1/h$. In the dense regime
$nw_n/\log n\to\infty$, the [draft](notes/width-optimal-price.md)
proposes maximising the total power score minus $p\Lambda W_\alpha$
where $W_\alpha=\sum_I g_I^\alpha(1-N_I/n)$.
This uses twice log likelihood at $\alpha=0$. The price on the ordinary
log likelihood scale is $p\Lambda/2$ per additional bin.

In that application $u,y$ are long and short counts weighted by
$\bar f_I^\alpha/d$. Let $B,N$ be the scaled bias and noise of §1–2
of the draft. Set $M_\alpha=\int f^\alpha(f'^2/f)^{1/3}$,
$A=M_\alpha^3/12>0$ and $r=(2A)^{1/3}=6^{-1/3}M_\alpha$.
Then $B+N$ represents the scaled matched loss, subject to a separate
empirical approximation. For likelihood the weighted count is exactly
$m/d$. For positive powers the conversion to unweighted count is an
additional step.

**Conditional theorem** (`Price.transition_prob`). Suppose $p_n\to1$
strictly from one side. Suppose the following comparisons hold with
probability tending to one with nonnegative common error $e_n$ such
that $e_n=o_P(1)$ and $e_n/|p_n-1|\to0$ in probability.
Then the limits in probability are

| Approach | Long $u$ | Short $y$ | Bias $B$ | Noise $N$ | $u+y$ | $B+N$ |
|---|---:|---:|---:|---:|---:|---:|
| Above | $r$ | $0$ | $r/2$ | $0$ | $r$ | $r/2$ |
| Below | $r$ | $r$ | $r/2$ | $r$ | $2r$ | $3r/2$ |

The theorem works on varying sample spaces. Its deterministic version
`transition_limit` works along arbitrary filters. Neither assertion gives
convergence of expectations.

## Exact inputs and finite bounds

Write $t=p$ for $p\ge1$ and $t=2p-1$ otherwise, $r_t=(2A/t)^{1/3}$,
and $y_*=0$ for $p\ge1$, $y_*=u$ otherwise. Let $C=y$ for $p>1$
and $C=\min(y,(u+y)/2)$ otherwise. The structure `NearFit` asks for
$u>0,y\ge0,e\ge0$ and
$$
 B\ge A/u^2-e,\qquad N\le C+e,\qquad
 B-N+p(u+y)\le 3t r_t/2+e.
$$
For $p\ge3/4$, `NearFit.stability` proves
$$
 \frac{t(u-r_t)^2}{u}+|p-1|\,|y-y_*|
       +|B-A/u^2|+|N-C|\le5e .
$$
The allocation term follows by splitting at $y=u$. The long-count
term follows by expanding the cubic tangency identity. Each signed
slack is bounded below by $-e$, so converting both to absolute values
adds at most $4e$ to the comparison error. In particular only the
single-bin noise bound is needed above the transition.

At $p=1$, `NearFit.tie` proves $|N-y|\le2e$ and $y\le u+6e$.
Both endpoint allocations are possible even at zero error. Also,
`saturated_above` constructs a comparison with $p\ge1$, $u=y=r_p$,
$B=A/u^2$, $N=y$ and $e=(p-1)r_p$. Thus the weaker condition
$e=O(p-1)$ alone cannot guarantee disappearance of short mass.
This example lives in the comparison problem. It makes no claim that
a random histogram actually realises that configuration.

## What remains to prove for samples

The [uniform noise rate](PENALISED-SCALE-LEAN.md) supplies the noise
inequality of (1), including the adjacent-pair estimate. The [empirical penalty approximation](PENALISED-PENALTY-LEAN.md) supplies the other part of (1). The [selection theorem](PENALISED-SELECTION-LEAN.md) proves the upper branch
under its margin assumption. The [risk floor](PENALISED-OPTIMAL-LEAN.md)
also covers approach to one without a margin. The [subcritical theorem](PENALISED-SUBCRITICAL-LEAN.md)
covers fixed limiting ratios strictly between half and one. For a lower
branch approaching one, the argument still needs a matching short-bin construction accurate to $o_P(|p-1|)$. A construction
at every fixed relative error alone does not give this moving-price
statement. Neither the exact critical window of the sample problem nor
sparse widths such as $1/n$ are settled by this theorem.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedFastCheck.lean` from the repository
root to check the exports, tie examples and axiom dependencies.
