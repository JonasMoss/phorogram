# Review of the shorter renewal word

**Verdict.** I accept [intermediate-transfer](../notes/intermediate-transfer.md)
including the logarithmic refinement, conditional on the cited crossing,
tube and renewal inputs. I concentrated on sampling and physical moves.
I found no blocking objection. This is an independent reading, with
no formal verification.

## Sampling

1. The block size may exceed $T$. Use the tube lemma in
   [BL](../notes/borel-law.md) §4 directly. The specific block
   hypotheses in BL §5 are unnecessary. Indeed $b\le n^{2/5}$
   eventually and $n^{-2/9}\sqrt b\log n=o(1)$, so one downcrossing
   puts the entire block into the tube of radius $C\sqrt{b\log n}$
   on the simultaneous Poisson oscillation event. Localize the energy
   at $\Lambda T$, then let $\Lambda$ grow.
2. For a deterministic clock the first possible hit after starting
   an index interval costs at most $C/\sqrt{1+j}$ at offset $j$
   by Poisson increments, including $j=0$ trivially. Subsequent hits
   have the stated gap bounds. Expanding $\mathbb E(1+t)^X$ with
   $t$ a small multiple of $l^{-1/2}$ proves the exponential tail.
   Use this for fixed tolerance $D$ after choosing $D$ to dominate
   the polynomial union over windows. Eligibility is predictable.
   Stop at the deterministic number of eligible trials without
   conditioning on the event controlling that number. Any crossing
   in a window with at most $D$ observations implies eligibility.
   No adaptedness of an actual fitted crossing is required.
3. For time length $B=O(b)$ the second moment of the likelihood
   ratio of rate one relative to rate $1/\lambda$ equals
   $\exp[B(\lambda-1)^2/\lambda]$. Change only the increments after
   the first test time. Conditional on its initial count, stop at
   the first zero and continue a unit-mean skeleton for the prefix
   estimates. A block without a zero has no completed words.
   Cauchy–Schwarz transfers the failure event on the finite interval.
   Prefix lengths, index intervals, clocks and mesh values form a
   polynomial union, allowing the final sample conditioning penalty.
4. Each boundary segment uses its own affine clock. A long bin permits
   a split at every uncontaminated interior crossing outside its two
   end strips. Its endpoint ranks cost at most two. The boundary cost
   is negligible since $h^{3/2}\log^{5/2}n/\sqrt b=o(1)$. For complete
   bins the adjacent width bounds sum to height range $O(b/n)$.
   Integrate $dy/dP=f/H_{\rm fit}$ over $O(b)$ ranks for the claimed
   $O(b^2/n)$ affine error. Contamination matters only for the union
   of the two return lists. A discrepancy in a closed word span
   deletes at most two words per index.

## Moving a string of knots

For a translation by one cell the left outer bin grows and the right
shrinks. The first-order change of $\sum k^2/l$ is $v_j^2-v_i^2$.
The exact remainders are $v_i^2/(l_i+1)$ and $v_j^2/(l_j-1)$.
The reverse translation negates the linear part and interchanges
the denominator signs. The target contributes
$-(ns/G^2)(k_i+2\sum_{i<p<j}k_p+k_j)$ in the first direction.
The coefficient in parentheses equals twice the midpoint-rank
distance, including adjacent outer bins. Dividing the optimality
inequalities by $v_iv_j(v_i+v_j)$ gives the comparison with sign
$\alpha_i-\alpha_j$. All moves preserve counts because each moved
knot is a listed crossing in a clean word and $\nu/\rho=o(1)$.
The split margin uses at most two cells, also covered. Both outer
widths exceed one. For the anchor near each large gap the split test
uses only its endpoint crossing, even if the covering bin starts
outside the word. The interval count bound puts the nearby forced
knots inside the word.

## Logarithms

With $L=\log n$ and $h^e=L^2$, one has $M\asymp h^2L^4$,
$b\asymp h^4L^{12}$, $h\le n^{1/10}L^{-18/5}$ and
$b\lesssim n^{2/5}L^{-12/5}$. Thus
$\rho\sqrt b L^2=O(L^{-4})$ and $M L^{3/2}/\sqrt b=O(L^{-1/2})$.
The relative summed Hoeffding error is bounded in probability by a
constant times the square root of the latter quantity. On an arc of
length comparable to $L^2/h$, the rational exclusion error from the
term with $1/D$ is $O(\log h/L^2)$ by the dyadic sum. The short-index
test costs $O(h^{-1/2}+L^{-2})$. The uniform-component failure need
only be $o(1)$ before applying the martingale bound to classes of
size comparable to $L^2$. These estimates suffice.

## Gaussian pilot extension

For bandwidth $w\asymp n^{-1/5}$ a polynomial mesh in location and
bandwidth and Bernstein's inequality give centered suprema
$O(n^{-2/5}\sqrt L)$ for the estimate and $O(n^{-1/5}\sqrt L)$ for
the derivative with high probability. For derivative order $j=0,1$,
the single-observation bounds are $C w^{-1-j}$ in supremum and
$C w^{-1-2j}$ for second moments. Location and bandwidth derivatives
are bounded by $C w^{-2-j}$. Summing reflected images preserves the
orders. The bias for linear $f$ is exponentially small away from end
strips of width $\delta=n^{-1/10}$ and globally $O(n^{-1/5})$ in
value by Lipschitz continuity.

A regular comparator gives oracle risk $O_P(n^{-2/5})$ for the pilot
fit. The cubic bias gives maximal bin width $O_P(n^{-2/15})=o_P(\delta)$.
Retain the span between knots in $[\delta,2\delta]$ and its reflection,
filling the remainder regularly. On the span
$n\|g-f\|_2^2=O(n^{1/5}L)=o(T)$ on the stated event. Use the regular
fit everywhere if the bounds or knots fail. This supplies the integrable
energy comparator and vanishing omitted length in
[pilot-second](../notes/pilot-second.md). Local comparisons there apply
on the retained span. It contains the central interval with a fixed
margin, so the height and sampling estimates apply.

For the move let $\eta=\sup|g'-s|$ on the interior. The pilot term
relative to the linear target in grid objective units changes by at
most $2(n/G)$ times the sum of counts times absolute changes in bin
means of $g-f$. Each mean changes by at most $\eta/G$ by the affine
parametrization of each bin, and the total rank span is $O(b)$.
After division by the velocity product this gives $O(h^{-5}\eta b)$,
which is $o(1/H)$ since $\eta b/h^3=O(n^{-1/5}\sqrt L\,hL^{12})$
in the logarithmic version. The split and adjacent comparisons need
only fixed upper and positive lower bounds on $g'$. This supplies
the pilot-specific error estimate for the same shorter word test.
