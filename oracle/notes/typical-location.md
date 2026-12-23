# Which bin does a uniform location see?

Working proof for review, not formalized. This fixes a distinction in
[the earlier note](three-ways-to-sample-a-bin.md). A fresh draw from the
density and a uniform spatial location are different experiments. The
former is a useful proxy for sampling a training observation. The latter
samples by length, including empty bins. The short-bin question is related
to [Lemma 8(a) for Gaussian chains](https://github.com/JonasMoss/phorogram/blob/cff77b5/oracle/notes/phi-law-finite.md).
Here a two-point estimate works directly on the iid sample.

## A scale theorem

Let the observations be iid from a fixed density $f$ on $[0,1]$. Assume
$f$ is absolutely continuous, $f'\ne0$ almost everywhere
(the sign may vary), and $f>0$ almost everywhere. Use a measurable,
possibly sample-dependent, finite partition into interval bins. Its
histogram $H$ must assign each bin its empirical mass. Let $h=n^{-1/3}$
and assume only
$$
L=\int(H-f)^2=O_P(h^2).
$$
In particular the argument applies to compact $H^1$ densities with
nonzero derivative almost everywhere and to procedures with the stated
risk order. No sharp constant or optimality is needed.

Write $I(x)$ for the bin containing $x$, $W(x)$ for its length and
$N(x)$ for its count. Choose $X$ by any of the following experiments.

- Pick a uniform location on $[0,1]$ independently of the fit.
- Pick an independent draw from $f$.
- Pick one of the original observations uniformly, using its assigned bin.

Then $W(X)/h$ and $N(X)/n^{2/3}$ are tight and bounded away from zero
in probability. Here the latter means that the probability of falling
below $c$ can be made arbitrarily small by choosing $c>0$ small and
$n$ large. Also
$$
N(X)/n^{2/3}-f(X)W(X)/h\ \longrightarrow\ 0
$$
in probability. These are scale statements, not a limiting distribution.
For the unrestricted nonuniform oracle, a fourth experiment, sampling an
occupied bin uniformly, gives Borel(1) contents by the upstream count
theorem. In particular, the mean occupancy of order $n^{1/3}$ under
uniform bin sampling is neither of the two typical scales.

## Lower tail of length

First suppose $0<b\le f\le M$. For fixed small $\rho>0$, let $S$ be
the union of bins of width at most $\rho h$. We show that for any $R>0$
$$
\limsup_n E[|S|^2\mathbf1_{L\le Rh^2}]\le C_{b,M}(1+R)\rho^{1/6}.
$$
Here and below $|S|$ is Lebesgue length.

Set $t=\sqrt\rho$. Subdivide the unit interval into $J=\lceil1/(th)\rceil$
equal deterministic blocks of length $a=1/J\in[th/2,th]$. Choose a
block uniformly, then draw $U,V$ independently and uniformly within
that block, independently of the data. Conditionally on the data,
the probability both fall in $S$ is the average of the squared block
fractions, hence at least $|S|^2$.

Write $Z(x)=F_n(x)-F(x)$ and $D(x)=\int_0^x(H-f)$. At bin endpoints
$Z=D$ up to $1/n$ almost surely, allowing either assignment of a knot
observation. On $U,V\in S$, for $B$ the chosen block enlarged by
$\rho h$ at both ends and clipped to the support,
$$
|Z(U)-Z(V)|\le O_U+O_V+2/n+\sqrt{|B|\int_B(H-f)^2},
\qquad O_x=\sup_{|y-x|\le\rho h}|Z(y)-Z(x)|.
$$
This follows by going to a nearby endpoint of each bin. The supremum
uses only points on the support. Put $s=\sqrt{a/n}$ and $u=\rho^{1/6}$.

1. For deterministic $x$, $EO_x^2\le C M\rho h/n$. On each side
   condition on the count $K$ in the deterministic window of mass $p$.
   The centered partial count is bounded in supremum by $K$ times the
   conditional empirical CDF discrepancy plus $|K-np|$. The first
   term has conditional second moment $O(K)$ by integrating the DKW
   bound (zero for $K=0$). The second has second moment at most $np$.
   Divide by $n^2$ and add both sides. Thus the probability either
   oscillation exceeds $us$ is $O(M\rho/(tu^2))$.
2. For small $\rho$, $|B|\le3a$ and the enlarged blocks have bounded
   overlap. Given the data, the mean over the blocks of
   $|B|\int_B(H-f)^2$ is at most $C a^2 L$. On the good loss event
   the probability the square root exceeds $us$ is thus at most
   $C R a n h^2/u^2\le C R t/u^2$.
3. For fixed distinct $U,V$ the intervening count is binomial with
   mass $p$ between $b|U-V|$ and $Ma$, with $Ma\le1/2$ eventually.
   Its largest atom is at most $C/\sqrt{np}$ by the standard binomial
   point-mass bound. The event $|Z(U)-Z(V)|\le4us$ admits at most
   $8nus+1$ integers. Average over $U,V$ using
   $E|U-V|^{-1/2}=8/(3\sqrt a)$. This gives
   $C_b(u+1/\sqrt{na})$.

For fixed $\rho$, eventually $2/n\le us$. Summing proves the display.
Take $R$ large and then $\rho$ small. This rules out a positive fraction
of the support being covered by arbitrarily short bins.

If $f$ has zeros, discard blocks where $\inf f<b$ in step 3. For
fixed $b>0$, uniform continuity puts their union inside $\{f<2b\}$
eventually. This adds at most $|\{f<2b\}|$ to the squared-fraction
bound. Send $b$ down to zero last. The short-bin argument needs no
derivative assumption.

## Upper tail and changes of sampling law

At a differentiability point $x$ with $f'(x)\ne0$, every sufficiently
short interval $I$ containing $x$ satisfies
$$
\inf_c\int_I(f-c)^2\ge |f'(x)|^2 |I|^3/48 .
$$
Indeed the affine tangent has distance $|f'(x)||I|^{3/2}/\sqrt{12}$
from constants in $L^2(I)$ and the remainder is $o(|I|^{3/2})$ uniformly
over such intervals. Outside a set of arbitrarily small length take a
common radius $r$ and positive lower bound on $|f'|$ by exhaustion
(use rational radii and the measurable supremum of the tangent remainder).
Any bin meeting this good set with length at least $r$ costs a fixed
positive amount by restriction to a subinterval of length $r/2$.
With high probability there are none. The remaining bins meeting the
good set and longer than $Ah$ have total length at most
$C L/(Ah)^2$. This proves the upper tail for uniform locations.

The independent draw inherits both tails by boundedness of $f$.
Conditionally on the data, the total variation distance between the
training and independent **bin-index** laws is at most
$\tfrac12\int|H-f|\le\sqrt L/2$. Thus the same conclusions hold for
training observations. Uniformly over bins,
$|N_I/n-\int_I f|\le2\|F_n-F\|_\infty+2/n=O_P(n^{-1/2})$.
Dividing by $h$ and using uniform continuity and tightness of $W/h$
gives the occupancy relation. All three marginal laws of $X$ give
$f(X)>0$ almost surely, proving the asserted lower tail for occupancy.

## Width under uniform occupied-bin sampling

Suppose additionally $0<b\le f\le M$, $m/n^{2/3}\to c>0$ in
probability, and the empirical occupied-bin contents converge in
probability to Borel(1). Let $I$ be a uniformly sampled occupied bin,
$Y$ its midpoint and $j=N_I$. Then
$$
n f(Y)|I|-j\to0 \quad\text{in probability},\qquad
n f(Y)|I|\Rightarrow\mathrm{Borel}(1).
$$
Indeed put $a=j/(n|I|)$ and $v=|I|^{-1}\int_I f$. For every occupied
bin with $|a/v-1|\ge\eta$, $0<\eta<1$, Jensen gives
$$
\int_I(H-f)^2\ge |I|(a-v)^2
=\frac{jv}{n}\frac{(a/v-1)^2}{a/v}
\ge\frac{b\eta^2}{n(1+\eta)}.
$$
There are at most $O_P(n^{1/3})$ such bins. Their fraction tends to
zero. Thus $a/v\to1$ and tightness of $j$ gives $n|I|=O_P(1)$.
Uniform continuity yields $v-f(Y)\to0$ and the claim follows.
In particular the unscaled width is of order $1/n$ in probability.
This statement uses a positive lower bound on the density. It does
not assign a spatial distribution to $Y$.

## What a limit theorem should identify

On the linear example $f(x)=1/2+x$, spatial sampling weights locations
by $dx$ and training sampling asymptotically by $f(x)dx$. For the joint
law of scaled bin length and location, the latter change of measure
follows for bounded continuous tests by bin-index total variation,
shrinking typical widths and truncation. The conjectural universal
local length is $n^{1/3}W(X)(|f'(X)|^2/f(X))^{1/3}$. A full law for this
quantity, its dependence on the empirical discrepancy and adjacent bins,
and a justification of the limiting partition remain separate questions.
An optimal limiting cumulative curve alone may not specify all its knots.
