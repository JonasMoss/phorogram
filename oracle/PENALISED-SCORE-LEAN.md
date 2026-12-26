# Comparing a fitted power histogram with the matching partition

[FastCompare.lean](lean/Penalised/FastCompare.lean) proves the stochastic
comparison in `Dense.match_fit`, retaining the centred linear term.
The namespace is `OracleCount.Penalised.Extreme.Fast`.

## The comparison

Use the [matching construction](PENALISED-MATCH-LEAN.md) with the same
density, derivative, power $\alpha\ge0$, mass $M$, scales $L,d$ and compact
range $0<c_0\le c\le c_1$. Assume the project's `Dens f g`, interval mean
bounds $0<a\le\bar f_I\le A$, and a Lipschitz bound on $f^\alpha$ on
$[0,1]$. The row law is that of $n$ iid observations from $f$. Put
$T=dL$, $r=\sqrt{\log n/(nw_n)}$ and fix a price cap $R\ge0$.

Write $v_I=\bar f_I^\alpha$, $Z_I=(N_I-np_I)/\sqrt{np_I}$, and
$$
Q_D=\sum_{I\in D}v_I/d=U_D+S_D,\qquad
N_D=\sum_{I\in D}v_I Z_I^2/T,\qquad
P_D=B_D-N_D+\rho Q_D .
$$
Here $B_D$ is the scaled population bias. Write $\psi=\phi_\alpha'$.
The centred term is
$$
X_D=T^{-1}\left[\sum_i\psi(f(X_i))-n\int f\psi(f)
-\sum_{I\in D}\psi(\bar f_I)(N_I-np_I)\right].
$$

There are constants $H,F,G$ and a deterministic $\eta_n=o(e_n)$.
Eventually, for each $c$ there exists a deterministic valid partition
$E$ without short bins such that, outside a set of outer probability
at most $F/n^2+G/L$, the following holds simultaneously for all
$0\le\rho\le R$, tolerances $\delta$ and valid $D$ within $\delta$
of maximizing $n\int\phi_\alpha(\widehat f_D)-\rho L W_\alpha(D)$.
With $q_n=Hr+RA^\alpha/d$,
$$
P_D\le \frac{M}{12c^2}+\rho cM + X_E-X_D
+q_n(2+Q_D+cM+\eta_n)+(1+\rho)\eta_n+\delta/T .
$$
The proof uses a common event for **every** valid comparator
(`Dense.comparison`). Dropping its nonnegative noise gives the upper
comparison. At $\delta=1$ the tolerance costs $1/T$ in scaled units.

## Which errors are controlled?

* [FastTaylor.lean](lean/Penalised/FastTaylor.lean) proves that the
  absolute difference between the empirical divergence $nD_\alpha(\widehat
  f_D,\bar f_D)$ and $TN_D$ is at most $K_\alpha r TN_D$.
  The relative count event works for all nonnegative powers at once.
* [FastScore.lean](lean/Penalised/FastScore.lean) gives the exact
  decomposition and the joint Taylor and penalty bound with failure
  probability at most $F/n^2$. The two errors after scaling are at most
  $K_\alpha r N_D+|\rho|(C_\alpha r Q_D+A^\alpha/d)$.
* [FastCompare.lean](lean/Penalised/FastCompare.lean) invokes the
  existing noise bound at price ratio one to control $N_D$ by
  $2(1+Q_D)$, paying the additional $G/L$ probability term.
* [FastCross.lean](lean/Penalised/FastCross.lean) proves the local
  integration-by-parts identity and its deterministic consequence.
  For samples in $[0,1)$ let $R_I$ bound the absolute centred counts
  of all prefixes of $I$. With $F_0=\psi\circ f$ absolutely continuous,
  $T|X_D|\le 2\sum_I R_I\int_I|F_0'|$.
  Under a global Lipschitz hypothesis, `lip_cross` allows a separate
  Lipschitz constant $J_I$ on each bin, giving
  $T|X_D|\le 2\sum_I R_I J_I |I|$. Flat bins cost zero.

The outstanding step for [equation (2)](notes/width-optimal-price.md#2-approximation-of-the-score)
is a uniform probability estimate for the centred term at the draft rate.
The comparison above alone does not establish the oracle limit.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedScoreCheck.lean` from the repository root.
