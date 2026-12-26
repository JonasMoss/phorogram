# One threshold for two touching short bins

[FastTouch.lean](lean/Penalised/FastTouch.lean) proves `touching_pairs` in
`OracleCount.Penalised.Extreme`. This is the pair counterpart of the
[single-bin theorem](PENALISED-EXTREME-LEAN.md) for the noise estimate in
[How much to charge, §1](notes/width-optimal-price.md).

## Finite-sample theorem in Lean

Take $n\ge2$ iid observations under the project's $\mathrm{Dens}(f,g)$
hypothesis. Suppose every CDF increment on $[0,1]$ lies between $a$ and
$A$ times its interval length, with $a,A>0$. Write
$Z_I=(N_I-nP(I))/\sqrt{nP(I)}$. A pair consists of
$I=[l,t)$ and $J=[t,r)$, both of widths in $[w,u]$, inside $[0,1]$.

Let $0<w\le1$, $3Au\le1/2$, and take integers $K\ge4$ and $N\ge0$
with $u<2^Nw$. Choose $L\ge2$, $H\ge1$, $d>0$, $0\le c<1$. Put

$$
v=naw/2,\qquad x=L+2\log H+2\log L,\qquad b=\sqrt{x/(1-c)},
$$
$$
\delta=4\left(\sqrt{2A/(Ka)+1/v}\sqrt{2x}+\frac{2x}{3\sqrt v}\right).
$$

Assume $v\ge1$, $b/\sqrt v\le c$, $\delta\le b$, and
$8N^2 K^3 b^2/w\le d e^{L/2}H$. Then there is an integrable
nonnegative $R$ such that almost surely, simultaneously over all finite
collections $S$ of pairs with mutually disjoint supports,

$$
\sum_{(I,J)\in S}\left(Z_I^2+Z_J^2-(b+2\delta)^2\right)_+\le R,
\qquad \mathbb E R\le C d/L,\qquad
\Pr(R\ge\epsilon d)\le C/(\epsilon L)\quad(\epsilon>0).
$$

Here $C=32e^4+2B(4A/a+1)$ for a universal $B$ from the local modulus.
The pairs may be selected after observing the sample.
For weights $s,t\in[0,M]$, `weighted_pairs` bounds the sum of
$s Z_I^2+t Z_J^2$ by the sum of $(s+t+|s-t|)(b+2\delta)^2/2$ plus $MR$.
The term involving $|s-t|$ is explicit.

## Proof

1. [FastPair.lean](lean/Penalised/FastPair.lean) computes a joint
   exponential bound from disjointness. For one observation the
   exponential has expectation $1+p_I(e^s-1)+p_J(e^t-1)$.
   Only the observations need to be independent.
2. For squared threshold $T\ge2$, allocate squared radii $k+1$ and
   $T-k-1$ for integer $0\le k\le\lfloor T-2\rfloor$ and use four
   sign choices. Above threshold take $k=\lfloor\min(Z_I^2,T-2)\rfloor$.
   Each allocated square exceeds its observed square by at most two.
   The exponential majorant in `pair_envelope` has mean at most
   $16e^4 T e^{-(1-c)T/2}$ under the tilt condition for both means.
3. [FastPairGrid.lean](lean/Penalised/FastPairGrid.lean) rounds the
   shared knot on a grid of spacing $w/K$. Each side independently
   chooses a dyadic scale and one of $2K$ offsets. This gives at most
   $8N^2K^3/w$ configurations. Every pair covers its two disjoint
   inner cores, so disjoint pairs cannot reuse a configuration.
4. On each side, the local rounding inequality bounds the squared
   score by $(1+\delta/b)Z_{\rm core}^2+\delta(b+\delta)$ plus a
   nonnegative exceptional charge. Summing and using $T=b^2$ gives
   the stated price. Both exponential errors contain $e^{-x/2}$.

## Fast-width substitution

For $L=\Lambda\to\infty$, $d=(n/L)^{1/3}$, $u=d^{-1}L^{-6}$ and
$nw/\log n\to\infty$, take $K=\lceil L^4\rceil$, $N=\lceil L\rceil$,
$H=L^{16}$ and $c=2\sqrt{L/v}$. Indeed $u/w=e^{L/2}L^{-17/3}<2^N$
eventually. Since $b^2\sim L$ and $1/w=d e^{L/2}L^{1/3}$,
the catalogue condition costs $O(L^{15+1/3})$ after division by
$d e^{L/2}$. All the conditions hold eventually. Hence

$$
(b+2\delta)^2=L+O(\log L+L\sqrt{L/(nw)}),\qquad
R/d\to0\text{ in mean and probability}.
$$

The [long-bin noise estimate](PENALISED-LONG-LEAN.md) is formalised. The [uniform noise theorem](PENALISED-GROUP-LEAN.md) handles unequal weights and groups across runs. The [sequence substitution](PENALISED-SCALE-LEAN.md) is verified in Lean.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedPairCheck.lean
~~~
