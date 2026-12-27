# Selection and realised loss just above the fast-width transition

[FastTransition.lean](lean/Penalised/FastTransition.lean) and
[FastRealized.lean](lean/Penalised/FastRealized.lean) apply the price
stability theorem to actual empirical near-maximizers. The namespace
is `OracleCount.Penalised.Extreme.Fast`.

## Theorem

Fix a fitting power $\alpha\ge0$. Write
$$
s=(g^2/f)^{1/3},\qquad M=\int_0^1 f^\alpha s>0,\qquad
k=6^{-1/3},\qquad \kappa=k/2 .
$$
Here $g$ is the density derivative. Use the iid row laws of $f$.
Assume $w_n>0$ eventually, $nw_n/\log n\to\infty$ and
$$
L=2\log(n^{-1/3}/w_n)\to\infty,\quad d=(n/L)^{1/3},\quad
e_n=\sqrt{\log L/L}+\sqrt{\log n/(nw_n)} .
$$
Take $b_n>0$ eventually with $b_n\to0$ and $e_n=o(b_n)$.
For all sufficiently large $n$, almost surely under the row law,
let $D$ be a partition with widths at least $w_n$ within **one unit**
of the supremum of
$$
n\int\phi_\alpha(\widehat f_D)
 -(1+b_n)L\sum_{I\in D}\widehat f_I^\alpha(1-N_I/n).
$$
The theorem assumes such a selection (`FittedRows`). The probability
statements use outer probabilities, so the proof does not require
a measurable selection theorem. The [estimator construction](PENALISED-OPTIMAL-LEAN.md)
provides a sample-only choice satisfying this assumption.

Under the model inputs below, `Model.transition` gives the following
limits in probability. Long means width strictly greater than
$1/(dL^6)$. Write $v_I=\bar f_I^\alpha$ and
$Z_I=(N_I-np_I)/\sqrt{np_I}$.

| Quantity | Limit |
|---|---:|
| $U=\sum_{\rm long}v_I/d$ | $kM$ |
| $S=\sum_{\rm short}v_I/d$ | $0$ |
| $Q=U+S$ | $kM$ |
| $B=d^2D_\alpha(f,\bar f_D)$ | $\kappa M$ |
| $N=\sum_I v_I Z_I^2/(dL)$ | $0$ |

**Realised loss.** `Model.realized_limit` proves
$$
d^2D_\alpha(f,\widehat f_D)\ \longrightarrow_{P}\ \kappa M.
$$
The divergence is the integral over each bin of the Bregman residual
with truth first, using the [normalized generators](notes/power-penalties.md).
The proof also shows the probability of any empty fitted bin tends to
zero. At power zero, Lean uses a real-valued log convention at zero.
The expression agrees with twice forward KL on the event of positive
heights. The vanishing exceptional probability suffices for the same
probability limit with infinite loss on empty bins.

* `Model.l2_limit` identifies the power-one result with the library's
  `histLoss`, the integrated squared error.
* `Model.kl_count` proves $\#D/d\to_P kM_0$ at power zero because every
  bin then has weight one.

The [cross-power transfer theorem](PENALISED-FAST-TRANSFER-LEAN.md)
extends both conclusions to every fixed fitting and evaluation power.
For measurable squared error the [expectation theorem](PENALISED-EXPECTATION-LEAN.md)
also proves mean absolute convergence at each fitting power.

## Assumptions in Lean

[FastAssembly.lean](lean/Penalised/FastAssembly.lean) packages the
inputs as `Model f g α M`. It requires `Dens f g`, the mass identity
and positivity above, positive lower and finite upper bounds on
interval means and $f^\alpha$, a Lipschitz bound on $f^\alpha$, and
the following deterministic hypotheses from the preceding proofs.

* [Geometry](PENALISED-EXPANSION-LEAN.md) controls variation and bias on
  cells between finitely many cuts.
* [Regular and Modulus](PENALISED-PROFILE-LEAN.md) control the profile
  and oscillations of the factors of its cube.
* [Layout](PENALISED-MATCH-LEAN.md) controls the equal-increment
  construction on the fixed slope and flat pieces.

[AttainedModel.build](lean/Penalised/FastAttainedModel.lean) now
constructs this model from the [original piecewise assumptions](PENALISED-ATTAINED-LEAN.md#scope-and-constants)
with at least one slope. It takes the derivative on $(0,1]$ as the
profile input and supplies the geometry, modulus and layout.

## Why the upper transition follows

[FastSelection.lean](lean/Penalised/FastSelection.lean) first uses the
paired-bin noise cap $N\le Q/2+e(1+Q)$. For $1\le p\le2$, this leaves
enough of the penalty to bound $B+Q$ by a fixed constant, even at $p=1$.
The lower weight bound now controls $\#D/d$, so the capped bias
estimate applies. The second comparison uses the single-bin noise bound
and the matching partition at
$c=\operatorname{root}(M^3/12,p)/M$.

`Model.certification` proves that eventually one event of failure
probability at most $B_0/n^2+G/L$ certifies **every** near-maximizer and
**every** price ratio $p\in[1,2]$ with `Price.NearFit` error $Ce_n$.
The [price stability theorem](PENALISED-FAST-LEAN.md) then gives the
limits at $p=1+b_n$. In particular, controlling the short count requires
$Ce_n/b_n\to0$ in this argument.

For realised loss the projection decomposition leaves the reverse
residual $D_\alpha(\bar f_D,\widehat f_D)$. On the relative-count event
the proof bounds its scaled contribution between zero and a constant
times $N$. This handles the order of the two arguments for asymmetric
divergences.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedSelectionCheck.lean`.
