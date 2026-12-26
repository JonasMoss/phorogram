# Replacing the empirical power penalty by a weighted bin count

[FastPenalty.lean](lean/Penalised/FastPenalty.lean) proves the penalty
part of the fast-width comparison. Names below are in
`OracleCount.Penalised.Extreme.Fast`.

## Theorem

Let the observations be iid from a density on $[0,1]$ satisfying the
project's `Dens f g` hypothesis. Suppose all interval averages lie in
$[a,A]$ for fixed $a,A>0$. Assume $w_n>0$ eventually,
$L=2\log(n^{-1/3}/w_n)\to\infty$ and $nw_n/\log n\to\infty$.
Write $d=(n/L)^{1/3}$, $r_n=\sqrt{\log n/(nw_n)}$.
For each half-open bin put $p_I=P(I)$, $m_I=N_I/n$,
$\bar f_I=p_I/|I|$ and $g_I=m_I/|I|$. For a partition $D$ define
$$
W_\gamma(D)=\sum_{I\in D}g_I^\gamma(1-m_I),\qquad
V_\gamma(D)=\sum_{I\in D}\bar f_I^\gamma.
$$

The theorem `Dense.penalty_bound` gives constants $B>0$ and $C_\gamma\ge0$.
For all sufficiently large $n$, outside a set of outer probability
at most $B/n^2$, the following holds for **every** $\gamma\ge0$
and **every** partition with minimum width $w_n$:
$$
|W_\gamma(D)-V_\gamma(D)|\le C_\gamma r_n V_\gamma(D)+A^\gamma.
$$
The bin choices and power can depend on the data. The constants can
grow with the power. The lemma `PenaltyOK.scaled` divides by $d$ and
writes $V_\gamma/d=S+U$ for any width cutoff.

The theorem `Dense.penalty_ae` places all sample sizes on one probability
space. Only the iid law within each row is required. Almost surely the
bound holds for all sufficiently large $n$. On one probability-one set,
for every fixed $\gamma\ge0$ and every eventually feasible sequence $D_n$,
`Dense.penalty_limit` proves
$$
\frac{|W_\gamma(D_n)-V_\gamma(D_n)|}{d+V_\gamma(D_n)}\to0.
$$
The denominator allows $V_\gamma/d$ to grow. Absolute convergence of
the error divided by $d$ alone requires additional control of that count.

## Proof

* `Dense.relative` applies the dyadic long-bin estimate at the original
  width floor with tail parameter $6\log n$. Testing singleton interval
  families gives $|m_I/p_I-1|\le C r_n$ simultaneously. The failure
  probability is bounded by a constant times $n^{-3}/w_n\le n^{-2}$.
* Eventually the ratios are in $[1/2,3/2]$. The power function has a
  finite Lipschitz constant on this interval for each power. Factoring
  $g_I^\gamma=\bar f_I^\gamma(m_I/p_I)^\gamma$ gives the relative term.
  The total subtracted mass is at most one, giving the additive term.
* At power zero the penalty is exactly $|D|-1$ almost surely for $n>0$.
  At power one it equals the existing least-squares weight pathwise.
* The first Borel–Cantelli lemma gives the almost-sure statement.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedPenaltyCheck.lean
~~~
