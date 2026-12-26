# Long-bin noise for penalised histograms

[FastLong.lean](lean/Penalised/FastLong.lean) proves the long-bin
estimate in the namespace `OracleCount.Penalised.Extreme`.

## Calibrated theorem

Let $n\ge2$ observations be iid from a density satisfying the project's
`Dens f g` hypothesis. Assume all interval averages on $[0,1]$ lie
between $a>0$ and $A>0$ (`Slopes f a A`). Set
$$
w=1/(dL^6),\qquad x=14\log L,\qquad 1\le x\le naw/2
$$
for $d,L>0$. Write $Z_I=(N_I-nP(I))/\sqrt{nP(I)}$.

The theorem `calibrated_long` provides a nonnegative integrable $R$
such that, almost surely, every finite disjoint selection $S$ of
half-open bins in $[0,1]$ with widths at least $w$ satisfies
$$
\sum_{I\in S} a_I Z_I^2
\le 64(4A/a+2)x\sum_{I\in S}a_I + M R
$$
for all weights $0\le a_I\le M$. The bins and weights may depend on
the observations. For a universal constant $B$ put $C=192B(4A/a+1)$.
Then
$$
\mathbb E R\le Cd/L,\qquad
\Pr(R\ge\epsilon d)\le C/(\epsilon L),\qquad \epsilon>0.
$$

In the fast-width application, $L=\Lambda$ and $d=(n/L)^{1/3}$.
Dividing by $dL$ gives a term of order $(\log L/L)U$ for
$U=\sum a_I/d$ and a remainder of mean at most $MC/L^2$.
This last scaling interpretation is on paper. The constants are
chosen for a rate bound and are not optimised.

## Proof

1. `full_window` splits a deterministic window at a point with half
   its probability mass. Each side satisfies the local modulus and
   fourth-moment bounds in [FastModulus.lean](lean/Penalised/FastModulus.lean).
   A subinterval crossing the split has additive centred counts. The
   inequality $(y+z)^2\le2(y^2+z^2)$ combines the bounds. This works
   even for the full support or for a window of zero mass.
2. `long_bins` uses [the dyadic grid](lean/Penalised/FastGrid.lean)
   with $K=4$, hence at most $192/w$ cells. Each selected bin contains
   the core of its cell, so disjoint bins cannot charge a cell twice.
   The enclosing window has expected count at most $4A/a$ times
   that of the core. Normalisation and summation give an expected
   excess bound $192 B(4A/a+1)e^{-x/2}/w$ at every admissible $x$.
3. Substitution gives $e^{-x/2}=L^{-7}$. The common event for the
   unweighted positive excess also controls all bounded weights.

Run from the repository root

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedLongCheck.lean
~~~
