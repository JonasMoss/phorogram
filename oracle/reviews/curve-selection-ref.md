# Referee report on fixed-offset selection

**Verdict.** I found no fatal gap in [Sections 3–5](../notes/critical-curve.md#3-candidate-sequences-that-can-actually-compete). This assessment takes the scan and bridge laws of Sections 1–2 and the global first-order estimates as inputs. I checked the changes of scale, the counting argument, and the transfer to arbitrary one-unit near maximisers.

## Can two translated events overlap?

Fix the rounded pair and shift. Write $m=k-1$, $c_0=2a\bar r_z$ and $e_0=C L^{-1/5}$ for the coefficient error. A competitor missing $s\ge1$ chosen cells gains only on the $m-s$ shared cores. The difference of gains in units of $\delta\sqrt L$ is at least
$$
 s(c_0-e_0)-2(m-s)e_0\ge c_0-2me_0.
$$
The ramps lie outside all cores and avoid the exterior endpoints. Thus the difference dominates the entire $O(kl)$ slack, even when all but one of the cells agree. The strict winner identifies the tuple in the image.

For the two successive ramp increments $x,y$ of one chosen cell, the log density ratio at the translated increments is $\delta(x-y)/b-\delta^2/b$. On the ramp cap the total negative part is bounded by
$O(l^{17/2}L^{-1/20}+l^{14}L^{-1/10})=o(1)$.
Decompose at all ramp endpoints into increments and independent residual bridges. Those bridges are invariant under each translation, so this bound applies to the entire event even though it refers to minima. Disjointness proves (6). The ramp cap is essential to this particular comparison.

## What survives selection?

The covering shift can depend on the entire sample. The concentration bound must first be proved for each deterministic shift and pair. For those fixed choices the revealed information determines all the near ties and endpoint bounds. It leaves independent conditioned bridges in distinct cores and independent scan increments across boxes. Conditioning additionally on successful coupling or on actual selection would invalidate this reasoning.

With actual endpoints held fixed, rounding in the long score costs at most
$O(k^2 L L^{-4}+k\sqrt{L l}L^{-2}+l L^{-4}+\sqrt l L^{-2})=o(1)$
by the modulus and bounded inverse spacings. Within cores the deterministic variation is $O(k L^{-1/10})$. In the cross term one can change each sum of adjacent coordinates to its centre value **before** collecting the coefficients of the path heights. This costs $O(kp\sqrt{Ll})$ because it multiplies long increments. Thus the separate suprema in (7) are simultaneously attainable to the stated accuracy. The number of deficits above fixed $\eta$ is bounded by $(O(1)+O(k\epsilon_L)+o(1))/\eta=o(k)$.

When the minimum nearly touches an endpoint, an empty decision still requires a low **trimmed** point. For central minima the untrimmed compact scan suffices to bound emptiness, even if the compact interval misses the trimmed set. Hence the two one-sided bounds in (8) suffice. A deficit of marks forces an excess of empty tests, and conversely for an excess of marks. Summing the two conditional Hoeffding tails against (6) costs $O(k^3 L^8)e^{-c k}=o(1)$. No lower conditional bound or independence between the two test families is needed.

## Suggested clarification for the outer bound

One can avoid any ambiguity about null sets by working on canonical sample and path spaces. For tile $j$ let $Q_j(X)$ be the conditional probability given the sample of its measurable failure envelope, using a regular conditional law of the auxiliary paths. Any sample admitting even one bad eligible block in that tile forces the envelope for every auxiliary path, so its indicator is bounded by $Q_j(X)$ in this construction. There are $O(d/k)$ tiles of width $kh$, and at most a constant number of disjoint full blocks start per tile. Thus the total interfaces lost to these failures are bounded by $Ck\sum_j Q_j(X)$, with expectation $o(d)$. This gives a single measurable majorant for all choices of the histogram. The width exclusions cost $O_P(kde)=o_P(d)$ for each fixed width tolerance. Block boundaries separately cost $O_P(d/k)$.
