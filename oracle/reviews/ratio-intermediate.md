# Review of the matching argument

**Verdict.** I accept [the ratio extension](../notes/ratio-intermediate.md)
conditional on its quoted transfer and previous branch. This is a
review of a computer-assisted paper argument. I inspected and reran
[the certificate](../sim/transition/dimer_check.py) with Python 3.
It returned 26, 71 and 18 regions at lengths one through three, with
neither a fourth edge nor a zero alternating coefficient vector.

## Reduction

An inserted equal-slope knot preserves the full cost by additivity of
all three affine coefficients. Once no such insertion is possible,
every skipped return gives a nonzero fractional part with denominator
dividing $k$. The stated ceiling bound excludes $k\ge6$, and the
inner offsets at $k=4,5$ fail even at the limiting $z=1/6$.
For $k=3$ simultaneous outer offsets have complementary distances
$1/3,2/3$, so one fails for every $z>1/6$. For $k=4,5$ the sum of
their required distances would exceed one. This exhausts the cases.

The gain of a refined pair must be positive off finitely many exceptional
phases at fixed irrational $z$. For identity of affine coefficients its
increment must be the sum of the singles, and equality of the constant
terms forces proportional increments. In that case the pair admits
equal-slope insertion. A zero coefficient of $U$ alone cannot create a
new identity at an irrational $z$, since both remaining coefficients
are rational. The matching can thus be restricted to positive edges.
Flipping a symmetric-difference component is feasible for either
matching and forces zero alternating gain for two optima.

## Enumeration and conclusion

The two rounding inequalities in the code have the correct opposite
signs. The score vector omits only a common additive contribution,
which cancels on each pair. Every polygon starts with rational vertices,
so intersection uses exact division of fractions. Clipping by closed
half-planes followed by a strict vertex test is valid inductively since
a strictly feasible point in the old polygon can be mixed into any
boundary point. The recursion includes all four possible initial gaps,
both orientations, and the correct alternating sign. Shifting rank
origin by $i$ translates the phase by $-zi$. Reducing it modulo one
changes all rounded increments by an integer multiple of their lengths,
which leaves pair gains invariant.

Boundary decisions depend on at most four gaps on each side since a
positive component meeting any of the three incident candidate edges
has length at most three. Any composite involving a gap of six or more
has rank length at least seven and can be strictly split at the adjacent
return. Thus a separator's exact length is immaterial when the phase is
anchored at the tested boundary. The reduced count is determined by
the unique refinement. The two envelopes in the pilot note coincide
after spatial averaging because $ds/f^3$ is strictly monotone at each
fixed positive finite $d$. The implication for $s=1$ starts at
$(3/2)^3/6=9/16$, as stated.
