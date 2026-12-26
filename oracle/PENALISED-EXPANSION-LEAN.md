# Uniform expansion of the fast-width score

[FastExpansion.lean](lean/Penalised/FastExpansion.lean) proves
[equation (2)](notes/width-optimal-price.md#2-approximation-of-the-score).
Names below belong to `OracleCount.Penalised.Extreme.Fast`.

## Theorem `Dense.score_expansion`

Fix the fitting power $\alpha\ge0$ and a price cap $R\ge0$. Use
$L=2\log(n^{-1/3}/w_n)\to\infty$, $nw_n/\log n\to\infty$,
$w_n>0$ eventually, $d=(n/L)^{1/3}$, $T=dL$ and
$$
e_n=\sqrt{\log L/L}+\sqrt{\log n/(nw_n)}.
$$
Use the [empirical criterion and common baseline](PENALISED-SCORE-LEAN.md).
Write $B_D$ for scaled population bias, $N_D$ for scaled weighted squared
count noise and $Q_D=U_D+S_D=\sum_{I\in D}\bar f_I^\alpha/d$.

Under the assumptions below there are constants $C\ge0$ and $B,G>0$.
For all sufficiently large $n$, except on a set of outer probability at
most $B/n^2+G/L$, every partition $D$ of minimum width at least $w_n$
and every $0\le\rho\le R$ satisfy
$$
\left|\frac{\mathrm{baseline}-\mathrm{criterion}_{\rho L}(D)}{T}
  -(B_D-N_D+\rho Q_D)\right|
\le C e_n(1+B_D+Q_D).
$$
The row law is the product law of $n$ iid observations. The event allows
both the partition and price ratio to be chosen from the data. The power
is fixed before choosing the event.

Put $P_D=B_D-N_D+\rho Q_D$. On the same event, if $D$ is within $\delta$
of maximizing the unscaled criterion, `Expansion.compare` gives, for
every valid competitor $E$,
$$
P_D\le P_E+C e_n(2+B_D+Q_D+B_E+Q_E)+\delta/T.
$$

## Assumptions and a sufficient smoothness condition

The theorem takes `Dense w`, `Dens f g`, positive lower and finite upper
bounds on interval means, and positive lower, finite upper and Lipschitz
bounds on $f^\alpha$. Its remaining assumption is `Geometry f α K H Z`
for a fixed finite cut set $Z$. Write $F=\phi_\alpha'\circ f$,
$V_I=\int_I |F'|$, and $b_I=\int_I\phi_\alpha(f)-|I|\phi_\alpha(\bar f_I)$.
Geometry requires positive $f$, absolutely continuous $F$, and only on
intervals with no interior cut,
$$
V_I\le K |I|,\qquad V_I^2 |I|\le H b_I.
$$

[FastGeometry.lean](lean/Penalised/FastGeometry.lean) proves
`geometry_of_slopes`. It suffices to supply a Lipschitz constant $K$
for $F$, a lower bound $f^{\alpha-1}\ge k>0$, and on each uncut
interval either constant $f$ or differentiability in the interior with
$|f'|\ge s>0$. One may take $H=1+12K^2/(ks^2)$. The Lean statements
take the transformed Lipschitz and positivity bounds explicitly.

## Proof of the centred bound

1. [FastLong.lean](lean/Penalised/FastLong.lean) strengthens the dyadic
   window argument. One nonnegative charge per selected bin controls
   every prefix. Its denominator is the expected count of the whole bin.
   The old full-bin estimate follows by choosing the right endpoint.
2. [FastPrefix.lean](lean/Penalised/FastPrefix.lean) uses thresholds
   $6L$ and $14\log L$ at widths $w_n$ and $1/(dL^6)$ respectively.
   [FastPrefixSum.lean](lean/Penalised/FastPrefixSum.lean) combines them.
   The ordinary short-bin term is paid using $\sum_I|I|=1$. The remaining
   charges sum to at most $2d$.
3. For junctions, [FastJunction.lean](lean/Penalised/FastJunction.lean)
   proves a deterministic estimate by splitting at the interior cuts.
   If $j_I$ counts them, then
   $\sqrt d\,V_I\le(K+1)(j_I+1)+d^2 H b_I$ for $d\ge1$.
   This follows on an uncut cell by separating widths at $1/\sqrt d$.
   Variation adds under a split and total bias can only decrease.
   Since $\sum_I j_I\le\#Z$, only a bounded number of bins need the
   [unit-interval prefix estimate](lean/Penalised/FastGlobalPrefix.lean).
4. [FastCentered.lean](lean/Penalised/FastCentered.lean) combines these
   estimates with integration by parts. The centred error is bounded by
   $\sqrt{\log L/L}$ times an explicit affine function of $B_D$ and
   $\#D/d$. The lower weight bound converts the latter to $Q_D$.
   Taylor, noise and penalty bounds give the full expansion.

The oracle selection and risk limit still require using the comparison to
control the fitted counts and bias, then applying price stability and
transferring the result to the evaluation loss.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedExpansionCheck.lean`.
