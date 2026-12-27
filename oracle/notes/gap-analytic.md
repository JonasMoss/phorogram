# A merge identity and two smaller exterior cutoffs

See [Noise response, merges and free splits](noise-response.md) for stronger cutoffs using the expected bin count.

In the [homogeneous problem](homogeneous-gap.md) at unit slope, the following
bounds sharpen two exclusions from [the heterogeneity note](universal-heterogeneity.md).
This is a paper proof with [rational checks](../sim/homogeneous/check-exclusions.py)
of the numerical inequalities. The strict interior comparison remains open.

**Claim.** For any floor $\delta>0$ and price $\lambda\ge0$,

$$
 R(\delta,\lambda)\ge
 \max\left\{\frac{\delta^2}{12},
 \left(\frac{\lambda}{6\sqrt{12}}\right)^{2/3}\right\}.
$$

In particular $R\ge0.83$ whenever $\lambda\ge15.717$ or $\delta\ge3.156$.
Also $R\ge0.83$ for $\delta\le5\times10^{-7}$ at **every** price.
These conclusions allow an expected fitting gap $o(L)$ on horizons $L$.

## 1. A pathwise bound from adjacent merges

Let $a,b$ be adjacent widths and $u,v$ the fitted heights minus the
true bin averages. The true averages differ by $(a+b)/2$. Merging
the bins costs the unpenalised score

$$
 J(a,b;u,v)=\frac{ab}{a+b}\left(\frac{a+b}2+v-u\right)^2 .
$$

Complete the square to obtain the identity

$$
 J=\frac{a^3+b^3}{4}+au^2+bv^2+b^2v-a^2u
 -\frac{((a+b)(a-b)/2-au-bv)^2}{a+b}.
$$

Write $B=\sum a^3/12$ and $N=\sum au^2$. Sum over the adjacent pairs
and include one artificial last-to-first pair, evaluated with the very
same formula for $J$. This extra term is nonnegative and need not
correspond to an admissible merge. The linear terms telescope. Thus
$\sum_{i=1}^{m-1}J_i\le 6B+2N$.

Each real merge is feasible. For an exact optimum each $J_i\ge\lambda$.
More generally merge every profitable odd pair simultaneously, then
consider all profitable even pairs starting from the original fit. Each
of the two total gains is bounded by the fitting gap $e$. Therefore

$$
 \lambda(m-1)\le 6B+2N+2e\le6(B+N)+2e.
$$

This argument is deterministic. Put $r_L=E(B+N)/L$. The cubic
inequality $B\ge L^3/(12m^2)$ and Jensen give
$Em/L\ge1/\sqrt{12r_L}$. Substitute and take a subsequence realising
the finite liminf, obtaining $\lambda\le6\sqrt{12}R^{3/2}$.
The other bound is $B/L\ge\delta^2/12$.

## 2. Tiny floors

We may now take $0\le\lambda\le15.72$. Suppose along a subsequence
$r_L\le0.83+o(1)$. Write $v=EB/L$. The Brownian drift estimate from
[§1 of the homogeneous note](homogeneous-gap.md) bounds the expected
optimal centred score per length above by

$$
 0.83+1/s+s\sqrt{12v}-2v-\lambda/\sqrt{12v}+o(1).
$$

For $\lambda\le5$ use $s=0.7$ and maximise the two middle terms
in $v$, giving at most $2.994-\lambda/3.16+o(1)$.
For $\lambda\ge5$, take $s=0.56$. The derivative in $v$ is
$6s/\sqrt{12v}-2+6\lambda/(12v)^{3/2}$, positive up to $v=0.83$
and slightly beyond. Substitution gives at most $2.724-\lambda/3.16+o(1)$.

For a competing fit, place windows of length two at spacing three.
In each, select the largest absolute increment among $m=4{,}000{,}000$
disjoint equal bins. Retain that bin and fill each gap with one bin.
Start and end with bounded gaps of at least one by discarding windows
within six units of either endpoint. All widths are at least $2/m$.
The expected cross term is zero by sign symmetry. The positions $U_i$
of selected left endpoints relative to their windows are iid discrete
uniform, with variance at most $1/3$. An interior gap has length
$3-2/m+U_{i+1}-U_i$. Cubing and including the selected bin costs at most
$3/4+1/6$ in mean bias per length, since the difference is symmetric
and $(3-2/m)^3+(2/m)^3\le27$. End effects are $o(1)$.

The selected bin contributes the maximum of $m$ independent squared
standard normals. Integrating the survival probability by a right
endpoint sum, using the lower Mills inequality and $1-p\le e^{-p}$,
gives the following lower bound on its mean with $z_j=j/4$,

$$
 \frac14\sum_{j=1}^{240}
 \left[1-\exp\left(-m\sqrt{2z_j/\pi}\,
 \frac{e^{-z_j/2}}{1+z_j}\right)\right]>27.58 .
$$

The [script](../sim/homogeneous/check-exclusions.py) checks this strict
inequality using rational arithmetic. Discarding all gap noise gives
a score per length at least
$(27.58-2\lambda)/3-3/4-1/6+o(1)$.
This exceeds each upper bound at the right endpoint of its price
range, hence throughout that range. This contradiction proves the
tiny-floor claim.

## What remains

The unresolved rectangle is contained in
$[5\times10^{-7},3.156]\times[0,15.717]$.
The merge argument uses no Brownian distributional estimates. Its
slack consists of the residual squares, the artificial edge, excess
merge losses and the noise term $4N$ dropped in the last inequality.
Controlling these jointly at low prices remains an obstacle.
