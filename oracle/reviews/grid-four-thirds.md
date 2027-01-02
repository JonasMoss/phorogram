# Review of the four-thirds argument

**Verdict.** I accept [grid-four-thirds](../notes/grid-four-thirds.md)
conditional on the cited crossing law, pilot construction, chain bound
and drift lemma. I checked the large-block sampling, the overlap with
the short-block chain argument and the wide-interval bound. This is
a paper review. I did not reprove the background crossing theorem
or cross-validation bounds.

## Sampling on the larger blocks

The stronger height cutoff is compatible with the persistence
argument of [PI](../notes/pilot-intermediate.md). The number of
offending cells is $O_P(n^{.52-1/3})=o_P(T)$, and the sampling block
has length $o(1/T)$ in $x$. Deletions expanded to whole cells thus
cost $o_P(T^2)$ crossings by the absolute leaf errors of the modified
fit. Use the tube lemma itself at radius $C\sqrt{b\log n}$. Indeed
$d_n\sqrt b=n^{-.0175}$, so the entire block around a crossing is
in the tube on the uniform oscillation event. No $b\le T$ hypothesis
is needed.

For each fixed clock the predictable check at $t_i-5\rho$ uses a
fixed integer tolerance $D_0$ exceeding every window occupancy on the
simultaneous event. Such a constant exists because
$\rho=O(n^{-.02})$ and there are only polynomially many windows.
Apply the binomial bound to a stopped list of predictable trials
before intersecting with the occupancy event. Multiply the resulting
bound $O(\rho\sqrt b\log^2n+\log n)$ by the active block bound.
The normalized cost is
$O_P(\rho\log^{5/2}n+b^{-1/2}\log^{3/2}n)=o_P(1)$.
This pays for both nominal-only and actual-only indices. On each
short boundary segment use IT item 1 **with the fixed tolerance
$D_0$**, even for contaminated ranks. This gives the claimed
$O(h^{3/2}\log^2 n)$ since the segment contains $O(h^3)$ possible
ranks. Its normalized total tends to zero by $.405<.485$.

On the complete-bin span the rank clock has affine error
$O(b^2/n)=O(n^{-.03})=o(\rho)$. The likelihood transfer uses
$b d_n^2=n^{-.035}$. Nominal chunks of $M$ consecutive points use
disjoint sets of internal gaps, so the indicators are independent
before prefix selection under the changed law. The unused gaps
between chunks do no harm. For the largest allowed $R$ the two
normalized prefix errors are at most
$O_P(n^{-.005}\sqrt{\log n})$ and
$O_P(n^{-.0025}\log^{3/4} n)$. Both survive logarithmically many
sums. The nominal list must stay intact for these tests. Removing
every chunk touching a contaminated point would have an unjustified
additional factor $M$. The text correctly charges contaminated
points individually and uses the original nominal chunk bounds
for their surviving subset.

## Rotation and incidence counts

In the collinear case $m-l\alpha=l(p/q-\alpha)$. For small $q$ this
implies $l\le B_0q^2$ outside (1). Summing over multiples of $q$
therefore gives at most $2\sqrt{B_0}$. For larger $q$ the bound is
$2/\eta$. The two-dimensional shells cost a geometric sum since each
contributes $O(B_0\sqrt D/h)$. The first Dirichlet denominator can
be taken reduced and cannot be below $\eta h$ outside (1).

For large denominators choose the allowed loss and hence $\delta$
first, then $L$, then $\eta$. The slope span plus twice the largest
radius is $O((L/\eta+1)h^{-2})$, below the center spacing for small
$\eta$. The exponential in (2) has exponent of order
$\delta/\sqrt\eta$. The long-bin threshold is fixed independently
of $\eta$ as required. For smaller denominators with $D<n^{.47}$
one actually has $R=D n^{.003}$, and the cluster exponent dominates
$n^{.0015}/\log^2 n$ up to a constant factor. Span failures cost
$O((\log n)^{-3})$ per group. The drift lemma's updated floor
$2h^{5/2}$ is covered by the larger $h^3$ used here.

For wide intervals take **maximal surviving cell runs**, keeping all
complete bins therein, including those crossing internal sampling-block
boundaries. Splitting at every sampling block instead would lose the
$O(T)$ bound. All short bins still under consideration lie in these
runs. Their endpoints either belong to a retained span or have
already been excluded. Summing the adjacent merge bounds across
these disjoint runs counts each physical width at most twice.
Enlarging a run's slope range by the rational radii adds $O(1)$
centers because radius times $Q^2$ is $O(1/h)$. The total number
of incidences is consequently $O(T+Q^2n/h^5)$. The simultaneous
crowding corollary of [drift](../notes/grid-gap.md) applies on the
weaker margin $B'^2/n$. Since $D\ge B'$, the product divided by
$T^2$ is bounded by a constant times
$$
\log^2 n\left(\frac{h^4}{Q^2T\sqrt{B'}}
                  +\frac{n^{1/3}}{h\sqrt{B'}}\right).
$$
Both exponents are strictly negative even dropping $Q^{-2}$.
The second has extra slack because $D\ge n^{.47}$ implies
$h\ge n^{.1175}$.

Finally the [short-chain reduction](../notes/gap-chain.md) explicitly
allows the overlap down to $h=n^{.095}$. Its good-crossing implication
is simultaneous, so intersecting that event with the long-block
supply event is legitimate. For CV use truncation as in
[linear CV](../notes/linear-cv-grid.md).
