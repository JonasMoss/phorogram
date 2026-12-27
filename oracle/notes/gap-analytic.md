# A merge identity and two smaller exterior cutoffs

See [Noise response, merges and free splits](noise-response.md) for stronger cutoffs using the expected bin count.

In the [homogeneous problem](homogeneous-gap.md) at unit slope, the following
bounds sharpen two exclusions from [the heterogeneity note](universal-heterogeneity.md).
The [current exclusions](homogeneous-gap.md#7-a-convex-minorant-bound-and-feasible-cuts)
are wider. The strict interior comparison remains open.

**Corollary (Paper).** For any fixed floor $\delta>0$ and price $\lambda\ge0$,

$$
 R(\delta,\lambda)>
 \max\left\{\frac{\delta^2}{12},
 \left(\frac{\lambda}{6\sqrt{12}}\right)^{2/3}\right\}.
$$

In particular $R\ge0.83$ whenever $\lambda\ge15.717$ or $\delta\ge3.156$.
The strict inequality follows by taking $d=\max(\delta,(2\lambda)^{1/3})$
in the finite mean bound below and passing to the limit. In particular
$d=\sqrt{3}\,6^{1/3}$ gives a uniform strict gap above $r_*$ whenever
$\delta\ge\sqrt{3}\,6^{1/3}$ or $\lambda\ge9\sqrt{3}$, including
equality at the thresholds. No human has read this corollary.

**Computer-assisted.** The [rational checks](../sim/homogeneous/check-exclusions.py)
verify the preceding numerical thresholds. Also $R\ge0.83$ for $\delta\le5\times10^{-7}$ at **every** price.
These conclusions allow an expected fitting gap $o(L)$ on horizons $L$.

## 1. A pathwise bound from adjacent merges

**Theorem (Lean).** In the unit-slope experiment take Brownian motion
with continuous paths and measurable evaluations. For each $d>0$ there
are $c,A>0$ such that for $L\ge A$ and any feasible partition with
$\delta>0$, $\lambda\ge0$ and **either** $\delta\ge d$ **or**
$\lambda\ge d^3/2$, the actual loss satisfies
$$
 (d^2/12+c)(L-A)
 \le E(B+N)+\tfrac59 E e + d^3/18,
$$
where $e$ is the penalised fitting deficit. Prices, floors and partitions
can depend on the data, with integrable loss and deficit.
[`Free.exterior_mean`](../lean/HaarRisk/KnotExterior.lean) proves this.
[`Free.exterior`](../lean/HaarRisk/KnotExterior.lean) proves a simultaneous
version for $d$ in any compact subset of $(0,\infty)$. On a single event
of probability at least $1-A/L$,
$$
 (d^2/12+c)L+\tfrac79 N\le B+N+\tfrac59 e+d^3/18 .
$$
No human has read this.

**Proof.** Let $a,b$ be adjacent widths and $u,v$ the fitted heights minus the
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

Write $B=\sum a^3/12$ and $N=\sum au^2$. The terms preceding the negative square in
the completed square are the two facing endpoint costs
$a(u-a/2)^2+b(v+b/2)^2$. Each bin pays at most its two endpoint
costs, which sum to $a^3/2+2au^2$
([`Free.Merge.split` and `Free.Merge.pair`](../lean/HaarRisk/KnotMerge.lean)).

Let $e_i$ be the fitting deficit of the first $i$ bins relative to
the optimum ending at their right endpoint. Extending an optimal prefix
by the next bin gives $0=e_0\le e_1\le\cdots\le e_m=e$. Extending
the optimum at $i-1$ by the merged bin instead gives
$\lambda-J_i\le e_{i+1}-e_{i-1}$. Summing gives
[`Free.Merge.bound`](../lean/HaarRisk/KnotMerge.lean),
$$
 \lambda(m-1)\le6B+2N+2e .
$$

Retain the [width cost](knot-noise.md#unequal-widths-and-spare-length)
$G_d=B+md^3/6-Ld^2/4$. If $\delta\ge d$, then $md\le L$ so
$B\ge Ld^2/12+G_d$. If $\lambda\ge d^3/2$, use the merge bound to
eliminate $m$ in $G_d$. In both cases
[`Free.exterior_path`](../lean/HaarRisk/KnotExterior.lean) gives
$$
 Ld^2/12+\tfrac13 G_d+\tfrac79 N\le B+N+\tfrac29 e+d^3/18.
$$
On the common event of the width bound, $G_d+e\ge3cL$ for some
$c>0$, which gives the simultaneous claim. Integrate on this event,
using nonnegativity of the right side everywhere, to get the mean bound.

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

The [current exclusions](homogeneous-gap.md#7-a-convex-minorant-bound-and-feasible-cuts)
leave an interior region that includes $(\delta,\lambda)=(1.9,0)$.
The pathwise merge argument constrains the count less at small prices
and gives no constraint at zero price. The width penalty alone cannot
replace the missing lower bound on the fitted noise there.
