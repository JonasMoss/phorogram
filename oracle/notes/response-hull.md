# Gaussian scale score seen through a lower convex hull

Finite-dimensional alternative for [the cut tubes](response-tubes.md).
Let $n$ be the number of equal mesh steps in a cell. Put
$H=\mathbf1^\perp\subset\mathbb R^n$ and let $Z$ be standard
Gaussian in $H$. Observe $X=Z+\mu$ with deterministic
$\mu\in H$, $\|\mu\|\le C$. Form the lower convex hull of the
polygonal cumulative sums of $X$, including the two endpoints.
Write $\mathcal H$ for the information in that hull. Then
$$
 \Big\|\mathbb E[\|Z\|^2-(n-1)\mid\mathcal H]\Big\|_{L^2}
 \le C'\log(2n).                                               \tag{1}
$$
The score is exactly centred. The result is trivial when $n=1$.

## Face decomposition

Fix a possible list of $j$ successive faces, that is, a composition
of $n$ into $j$ positive lengths in mesh steps. Let $S$ consist
of elements of $H$ constant on each face and $T=S^\perp\cap H$.
Thus $\dim S=j-1$ and $\dim T=n-j$. For this fixed composition,
the face event is precisely the intersection of two conditions,
up to null sets.

* $X_S$ has strictly increasing face averages.
* $X_T$ belongs to the cone $K$ of residuals whose partial sums
  within each face are nonnegative.

The proposed chords then lie below the path, form a convex
line and meet the path at each indicated contact. Degeneracies
are finitely many Gaussian hyperplanes. The two tests involve
independent Gaussian projections. The hull gives the composition
and $X_S$. What remains, conditional on the hull, is $X_T$ with
law $N(\mu_T,I_T)$ restricted to $K$.

For $R=X_T$ in this cone, radial integration of the Gaussian density
gives
$$
 \mathbb E[\|R\|^2-\mu_T\cdot R\mid R\in K]=\dim T.
$$
In polar coordinates integrate the derivative of
$r^{\dim T}\exp(-\|r\theta-\mu_T\|^2/2)$ from zero to infinity
along each ray. The zero-dimensional case is immediate. Hence
on this face event the conditional score in (1) is
$$
 \|Z_S\|^2-(j-1)-\mathbb E[\mu_T\cdot Z_T\mid\mathcal H].
$$
Although the projection spaces now depend on the observed hull,
$\mu_T\cdot Z_T=\mu\cdot Z-\mu_S\cdot Z_S$. Jensen and
$\|\mu\|\le C$ therefore reduce (1) to bounding
$\|j\|_2+\|\|Z_S\|^2\|_2$ by $O_C(\log(2n))$.

## Centred moments and change of law

Under the centred law the radius of $X_S$ conditional on the
composition has squared law $\chi^2_{j-1}$, since the order
condition is a cone and the other test is independent. Also
$$
 \mathbb E_0 t^j=[z^n]\exp\left(t\sum_{r\ge1} z^r/r\right)
 =\prod_{i=1}^n(1+(t-1)/i).
$$
For completeness, add an independent common average of variance
$1/n$ to realise the centred increments as independent standard
normals. This preserves all face events. For a given composition,
the residual test has probability equal to the product of inverse
face lengths: on each Gaussian bridge exactly one cyclic rotation
starts at its unique minimum and has nonnegative partial sums.
For a multiset of lengths, sum the independent order-test
probabilities over distinct orderings. Label all lengths first.
The $j!$ probabilities sum to one by ordering the independent
labelled averages, which have no ties. Thus the unlabelled sum
is $1/\prod_r m_r!$, where $m_r$ is the multiplicity of length
$r$. Multiplying by the residual probability and summing gives
the generating function. It identifies $j$ with a sum of independent
Bernoulli variables of means $1/i$, whose fourth moment is
$O(\log^4(2n))$ by expanding the first four factorial moments.
The same fourth moment bound follows for $\|X_S\|^2$ by the
chi-square formula.

Finally the translated density relative to the centred one has
second moment $e^{\|\mu\|^2}$. Cauchy–Schwarz gives the required
second moments under the translated law, using
$\|Z_S\|^2\le 2\|X_S\|^2+2C^2$. This proves (1).

## Applying the lemma to cut prediction

Use the notation and prediction estimate of [the tube argument](response-tubes.md).
Subdivide each coarse cell of length $A$ into equal dyadic
subcells of length $a\asymp p^{-1/3}$. Conditional on all subcell
increments, the centred $Y$ increments inside a subcell, divided
by $\tau\sqrt d$ for fine mesh $d$, have the above law with
$n=a/d$. Subtracting the endpoint chord removes the linear
part of the parabolic drift. Therefore
$\|\mu\|^2\le 6 a^3/\tau^2=O(1)$ uniformly. Subtracting a chord
and scaling positively preserve the contact times.

Keep all integrated subcell increments. For the additional bridge
scores replace each by its conditional expectation in (1).
Indeed the exact optimiser is measurable from these hulls except
on the high-confidence failure of regularity: every optimising
cut has a supporting line throughout its subcell by the local
cut test, hence is a hull vertex or endpoint almost surely.
Restricting optimisation to the available vertices thus gives
the same count on success. Both original and projected scores
have polynomial second moments, so this replacement costs
negligibly by Cauchy–Schwarz and the count bound $2m$.

Within each coarse cell the intermediate scale score (subcell
increments orthogonal to their sum) has variance $2(A/a-1)$.
Add to it the independent centred projected scores of the
$A/a$ subcell bridges. The resulting coarse-cell variable is
centred conditional on all coarse data and the independent pilot,
and has conditional variance $O((A/a)\log^2 p)$. In fact the
subcell bridges after chord removal are independent of all
subcell totals. Cells are conditionally independent. Thus
selected and unselected score sums have respective second
moments $O(kb\log^2 p/a)$ and $O(k\log^2 p/a)$, since the
pilot selects at most $Ckb/A$ coarse cells. Use the **original**
counts against these projected scores. Subtract the independent
refresh counts exactly as in the tube proof. The two terms
together are bounded by
$$
 C(\log p)^2\sqrt{k/a}\,(\sqrt b+p^{-c/2})=o(k).
$$
This gives the same derivative estimate using hull conditioning
in place of predictable pruning.
