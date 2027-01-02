# Review of the direct Poisson chain test

**Verdict.** I accept [tube chain](../notes/tube-chain.md) and its
use in [the middle range](../notes/grid-middle.md) conditional on
the cited paper results, in particular D2, (J), and the modified-fit
tube estimates. No blocking issue found. I authored
[the deterministic drift input](../notes/tube-drift.md), so this
does not count as a separate review of that lemma. This is an AI
paper review without formal verification.

## Arithmetic and windows

For $W\sim L h^2/\nu$ and $\beta=D\nu/h$ the D2 conditions give
$\mu\sim D\sqrt L$, $\beta W\sim DLh$, $\nu W\sim Lh^2$.
Since $\nu/h=h^4/n=o(1)$ and $v\asymp\nu$, both the strip and its
ratio to $v$ vanish. The D2 bad set is contained in the assumed one
as soon as $4/D\le C_0$ and $32/(DL)\le C_0$. Fractions with a common
factor reduce to a smaller denominator with a wider exclusion. For
precision one may round $W$ up to an even integer and take the next
$W$ sites in the chosen direction. The far half then has exactly
$W/2$ sites. All bounds survive that rounding.

For a left split the difference of fitted right and left heights
equals $(vi-U_i)q/(\nu i(q-i))$. For a right split it uses $U_i-vi$.
Twice the target difference is at least $sq/(2G)$ by coupling
uniform points on both pieces. This proves the signed strict gain
test even for the same-sample pilot on the specified runs.
The energy bound gives $\int(a-f)^2dt=O(1/T)$ there, so the
$1/h$ cutoff loses $O(h^2/T)=o(h)$ time. End and middle losses are
$O(m^- L A w)$ with $Jw=h$. The polynomial interval for $h$ ensures
$H(1/h+H/n)=O(h)$, so a prescribed count at a candidate site is
within $O(h)$ of a fresh mean comparable to $h^2$ after conditioning
on the past. D2(b) applies to differences between candidate indices.
The long-bin extension independently works because $d\ge2v$ implies
a cell separation at least $d/(2v)$ and hence a Poisson mean at least
$c d$. Distinct ranks assigned to the same site are incompatible,
as required by that second moment bound.

## Survival and summation

Using the local count from the chosen end avoids conditioning on the
bin total at the time of the trial. On prescribed counts the two
tests agree, since cumulative fitted and empirical totals agree at
every knot. The deterministic chain includes no tests depending on
the random pilot outside these count increments. Eligibility is
known at each trial time and the window ends by the next time.
Thus for fixed offset the exponential survival factor has conditional
expectation at most one at each step. Tests use only one spatial
half of each bin. Its untouched half has Poisson mean comparable to
$\nu q_i$, giving the required maximum mass bound even for bins
without trials. Disjoint runs do not require prescribing any outside
count.

For a realized minimizing chain, strict gains are forbidden at every
eligible site. The average over offsets of the number of usable
trials equals usable duration divided by the spacing, by integration
over translates of the time lattice. Jensen therefore gives a lower
bound exponential in $J$ on the averaged survival factor on the
event being bounded. This direction of the inequality is essential.
There is no need to identify a deterministic favorable offset after
seeing the sample.

The determinant bound uses the actual positive integer determinant,
including when the initial bin is empty. Its step is $\gcd(k,q)$,
so after multiplying by the Poisson weight the sum over a dyadic
class is bounded by the claimed expression because
$(n/G^2)(H/\nu)^3/\sqrt H=1$. For long bins their left endpoints
are spaced by at least a constant times $Yw$, so (J) applies to
the modified histogram containing those knots. Summing
$\min(M,CJ2^{-j/2})$ over positive levels gives
$O(M\log(CJ/M))$. Every positive level enters the transition weights
at most twice. Nonpositive levels have a geometric sum. The first
bins and run boundaries cost $O(T\log n)$ in the exponent, negligible
because $J/T=T/h\ge n^{1/9}$. Taking the small-count cutoff last
therefore wins over all chain choices.

## Integration

The surviving tube in the middle-range proof is a subset of the
tube allowed by the chain claim, with $C_2=1$. Encode the original
complete retained spans, without cutting bins at surviving cell
boundaries. In the overlap of the two notes $n^{.135}\le h\le n^{2/9}$.
The width $S/(nh)$ and denominator range used in the dyadic argument
are exactly those of the chain claim after dividing by $\nu$.
At $S\le n^{.69}$ the choice of $A$ gives
$d/h=O(n^{.01}h^4/n+n^{.38}/h^3)=o(1)$,
$A/U\gtrsim h^{1/2}n^{-.005}\to\infty$ and
$A/L=O(n^{-.06})$. At larger $S$ the deterministic set bound
vanishes even after a logarithmic sum. The oscillation event reaches
the grid strip since $P-N$ increases by at most $C\nu$ per cell
and only jumps down. The times near the resulting run ends cost
$o_P(h)$, leaving the positive duration required by the chain claim.
Taking the larger neighborhoods for any fixed $C_0$ changes only
constants in this argument.

## Extension to the three-quarter power

I also accept the final extension in the middle-range note. With
$D=1/8$ take fixed $L>64$ large. Then $4/D=32$,
$32/(DL)=256/L\le32$ and $\mu\sim\sqrt L/8>1$.
At $G=n^{3/4}$ one has $\nu=h$, so $\beta$ need not tend to zero,
but $\beta\le1/8$ and $\beta/v=O(1/h)$ suffice throughout §§1–3.
The long-bin extension is unnecessary. In particular the elementary
test's target rounding still costs at most one count, and
$T\log n/J\le n^{-1/12}\log n$. For $S\le n^{.69}$ the lower
spacing bound forces $h=O(n^{.23})$, whence
$A=O(n^{.58})$, $d/h=o(1)$ and $A/L=O(n^{-.05})$ for the local
block length. For larger spacings deterministic deletion alone
applies. The frequency error vanishes even at $h=n^{1/4}$ since
$.01-1/36<0$. The earlier pilot theorem covers the joining endpoint.
