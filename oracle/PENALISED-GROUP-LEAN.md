# A simultaneous noise bound for penalised histograms

[FastGroup.lean](lean/Penalised/FastGroup.lean) combines the single-bin,
touching-pair and long-bin estimates. The names below are in
`OracleCount.Penalised.Extreme`.

## Theorem in Lean

Let $n\ge2$ observations be iid from a density satisfying the project's
`Dens f g` conditions on $[0,1]$. Suppose all interval averages of $f$
lie in $[a,A]$ with $a,A>0$. Write $Z_I=(N_I-nP(I))/\sqrt{nP(I)}$.
Consider partitions of $[0,1)$ into half-open bins of width at least $w$.
Use the calibration below. A bin is short if its length is at most $u$.
Let $S,U$ be the sums of weights $a_I$ over short and long bins,
respectively, **before** division by $d$.

The theorem `simultaneous_noise` gives an integrable $R\ge0$ such that
almost surely, for every such partition and every choice of weights
$0\le a_I\le M$ satisfying
$|a_I-a_J|\le J_0(|I|+|J|)$ on adjacent bins, one has

$$
\sum_I a_I Z_I^2
\le T\min\{S,(S+U)/2\}
   +\tfrac{T}{2}(M+J_0)+G U+M R.
$$

The same $R$ works for all those choices, including data-dependent
partitions. For a constant $C$ depending only on $a,A$,
$$
\mathbb E R\le C d/L,\qquad
\Pr(R\ge\epsilon d)\le C/(\epsilon L)\quad (\epsilon>0).
$$

The lemma `power_weights` applies this regularity condition to
$a_I=\bar f_I^\gamma$ when $f^\gamma$ is bounded between zero and $M$
and Lipschitz with constant $J_0$. The integral mean value theorem
identifies each weight with $f^\gamma$ at some point in its bin.
For $\gamma=0$ take $M=1,J_0=0$.

## Why only one endpoint charge appears

In `grouped_cap` clip each short score square at $T$ and set each long
score to zero. The single-bin excess pays for the clipping. Pair bins
1 and 2, then 3 and 4, continuing across boundaries between short and
long runs. In a mixed pair the clipped sum is already at most $T$.
For two short bins the touching-pair excess pays for any overshoot.
The resulting weighted cost per pair, apart from excess, is bounded by
$$
T\max(a_I,a_J)=\tfrac T2(a_I+a_J+|a_I-a_J|).
$$
All pair lengths sum to at most one. At most one last bin remains.
Its extra half-price is at most $TM/2$. Taking the minimum with the
single-bin estimate gives `grouped_noise`. The proof works directly
with the project's finite sets of bins and the coverage axiom of `Valid`.

## Finite-sample calibration

Take $0<w\le1$, integers $K\ge4,N\ge0$, $L\ge2,H\ge1,d>0,0\le c<1$.
Set
$$
u=1/(dL^6),\quad v=naw/2,\quad x=14\log L,\quad
q=L+2\log H+2\log L,\qquad b=\sqrt{q/(1-c)},
$$
$$
\delta=4\left(\sqrt{2A/(Ka)+1/v}\sqrt{2q}+2q/(3\sqrt v)\right),
\qquad T=(b+2\delta)^2,\qquad G=64(4A/a+2)x.
$$
Assume $u\le1$, $u<2^Nw$, $3Au\le1/2$, $v\ge1$,
$b/\sqrt v\le c$, $\delta\le b$, $1\le x\le nau/2$, and
$$
\max(12K^2,8N^2K^3 b^2)/w\le d e^{L/2}H.
$$
These are the combined hypotheses of the three constituent estimates.

## Connection to the penalty transition

For $L\le T$, `scaled_noise` divides the bound by $dL$. For any price
$p$ the resulting upper bound is
$$
\operatorname{noiseCap}(p,U/d,S/d)
+\frac{T-L}{L}\frac Sd
+\frac{T(M+J_0)/2+GU+MR}{dL}.
$$
Here `noiseCap` is defined in [FastPrice.lean](lean/Penalised/FastPrice.lean).
This addresses the noise term in `NearFit`. The asymptotic verification of
the calibration for the proposed sequences, bias and objective comparison
are separate tasks.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedGroupCheck.lean
~~~
