# Uniform power-divergence bias at fast widths

The theorem `uniform` in [FastBiasRate.lean](lean/Penalised/FastBiasRate.lean)
proves [equation (3)](notes/width-optimal-price.md#3-deterministic-bias-and-matching-constructions)
under explicit profile and regularity hypotheses. All names here belong to
`OracleCount.Penalised.Extreme.Fast.Bias`.

## Statement

Fix $\alpha\ge0$. Let $f$ be continuous on $\mathbb R$ and strictly positive
on $[0,1]$. Write $g=f'$ in the interiors of the smooth pieces and set
$$
m=f^\alpha(g^2/f)^{1/3},\qquad M=\int_0^1m>0.
$$
Assume $m$ is interval integrable, $m\le C$ and $f^\alpha\le V$ on the unit
interval. The local regularity assumption is given below.

Take eventually positive $w_n$ with $L=2\log(n^{-1/3}/w_n)\to\infty$
and $nw_n/\log n\to\infty$. Put $d=(n/L)^{1/3}$ and $u=1/(dL^6)$.
For a partition $D$, let
$$
U=d^{-1}\sum_{|I|>u}\bar f_I^\alpha,\qquad
B=d^2\sum_I\left(\int_I\phi_\alpha(f)-|I|\phi_\alpha(\bar f_I)\right).
$$
The generator is $2x\log x$ at power zero and
$2(x^{1+\alpha}-x)/(\alpha(1+\alpha))$ otherwise.

For fixed $K\ge0,t>0$, eventually **every** partition with
$\#D\le Kd$ and $12B\le t^2M/2$ satisfies
$$
U\ge M/(4t),\qquad B\ge M^3/(12U^2)-\varepsilon_n.
$$
The witness in `finite_bound` and `uniform` is
$$
\varepsilon_n=\frac1L\left(
  \frac{(4t)^2}{4}[2M+C(K+1)] + \frac{(4t)^3V}{3}\right)
=o\left(\sqrt{\log L/L}+\sqrt{\log n/(nw_n)}\right).
$$
The count cap follows mathematically from bounded $S+U$ when the weights
are bounded below by a positive constant. The Lean theorem takes the
count and bias caps directly. It requires no minimum width on $D$.

## Local regularity

For a fixed finite cut set $Z$, use the three factors
$P=f^{2\alpha}, f^{\alpha-1}, g^2$ of $m^3$.
`modulus_of_holder` suffices if, on each interval $I$ without an interior
cut, each factor is zero throughout or satisfies
$$
P\ge b>0,\qquad |P(x)-P(y)|^k\le H|I|
$$
for fixed $H\ge0$ and positive integer $k$. Use closed intervals for the
density factors and open intervals for $g^2$ and the derivative identity.
In particular $g$ can jump across a cut.

This is a transformed version of the draft's hypotheses. On a compact
positive density range both power maps are Lipschitz. Squaring is Lipschitz
on the bounded slope range. Taking $k\ge\max(1,1/\eta)$ thus supplies
these estimates on the draft's smooth pieces, with flat slopes handled
by the zero case. This paragraph is the mathematical translation.
Lean starts from the displayed factor bounds or from the weaker
`Modulus` condition below, plus `Regular` and positive mass.

## Proof outline

1. [FastPower.lean](lean/Penalised/FastPower.lean) differentiates both
   generators on the positive half-line. If $z^{\alpha-1}\ge k_0$
   between $x$ and $c$, the tangent residual at $c$ is at least
   $k_0(x-c)^2$.
2. `Modulus` asks for an integer $p$ such that eventually on all uncut
   cells of width at most $L^{-p}$ each factor satisfies
   $rP(x)\le P(y)$ with $r=1-1/L$. The Hölder lemma gives $p=k+1$.
   `cut_sets` adjoins a grid and proves the resulting number of cuts
   is at most $d/L$ using `count_power`.
3. [FastProfile.lean](lean/Penalised/FastProfile.lean) uses a point
   $b_I$ attaining the cell mean. The three comparisons imply
   $r m(x)\le m(b_I)$. Taking the local upper bound $r m(b_I)$
   certifies the profile $r^2m$ in the
   [finite bias theorem](PENALISED-BIAS-LEAN.md). Its mass loss is
   at most $2M/L$.
4. `finite_bound` applies the count floor before dividing by $U$.
   `little` compares the explicit error with the draft rate.

The [matching construction](PENALISED-MATCH-LEAN.md) proves attainability.
The near-equality conclusions for arbitrary competitors require a separate argument.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedProfileCheck.lean`.
