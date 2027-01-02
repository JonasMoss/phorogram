# Review of one-cell moves for the pilot

**Verdict.** I accept [pilot-intermediate.md](../notes/pilot-intermediate.md) conditional on its cited paper inputs. The same high-probability lower bound holds for **every measurable bandwidth in $[c n^{-1/4},C n^{-1/5}]$**. One should also extend the invocation of [pilot-second](../notes/pilot-second.md) (PS) Theorem 3 as detailed below. I checked the reduction to [intermediate-transfer](../notes/intermediate-transfer.md) (IT), including its scale restrictions and physical hypotheses. I take the PS crossing inputs and IT word test as paper results. I authored PS, so this review does not constitute a separate independent review of PS.

## Bandwidth

Write $\beta$ for the bandwidth and $b$ for the sampling length. In the proof of [grid pilots](../notes/grid-pilots.md) Corollary 3, the expected integrated squared cell suprema of the centered derivative noise, taking the supremum over $\beta$ as well, are $O((n\beta_{\min}^3)^{-1})$. The dyadic bandwidth estimates form a geometric sum, with bounded factor $1+(n\beta_{\min}^3)^{-2/3}$. Thus the larger bandwidth family costs $O(n^{-1/4})$. Outside the same end strips of width $n^{-1/5}\log n$, the slope bias remains smaller than any inverse power, since only $\beta_{\max}$ matters there. The slope cutoff $\eta=n^{-52/500}$ therefore loses
$$
O_P(a n^{104/500-1/4})=O_P(a n^{-21/500})=o_P(1)
$$
after enlargement to groups of $a$ cells. One can take $a=\lceil\log n\rceil$ here and in PS, since the global expected squared error in PS (1) is $O(n^{-1/5}\log n+n^{-1/4})$. The end-strip enlargement adds only $O(a/T)$ to the discarded length.

This is the only changed estimate in PS §5, which proves the wider-bandwidth version of its Theorem 3 for $G\ge n^{1.99}$. The objective error there still uses the same cutoff $P^{-52}$ and remains $O_f(P^{-13})$. For the lower range the translation estimate below also uses the same cutoff. Thus one can join the results on arbitrary deterministic subsequences on either side of $n^{1.99}$. The matching mean upper bound quoted for deterministic bandwidths still applies as $n\beta^3\gtrsim n^{1/4}$. No mean bound for an arbitrary selected bandwidth is needed for the claim.

## Retained spans and sampling

The three grid uses in PS §2 require $T/G=o(1)$, sufficient throughout this range. Deleting a cell with a deviation $d_n$ costs at least a constant times $d_n^2/T$ in a neighboring interval by monotonicity on the retained span and $s/T=o(d_n)$. One witness interval per cell suffices with bounded overlap. The normalized number of offending cells is $O_P(T^{-2}d_n^{-2})=o_P(1)$. Margin cells ensure every witness lies inside that same span. The discarded sets may depend on the observations. The absolute leaf-error sum in MC Theorem 2 pays for all selected roots at once, and the bounded smoothing kernel controls the mass in their union at fixed smoothing width. Alternation within each retained interval loses only bounded endpoint errors. This avoids any assumption that $Tb=o(T^2)$.

At the lower endpoint $h\le n^{1/10}(\log n)^{-18/5}$, so $b\lesssim n^{2/5}(\log n)^{-12/5}$, $b d_n^2=O(n^{-2/45}(\log n)^{-2/5})$, and $b^{5/2}/n=O((\log n)^{-6})$. Also $\nu/(b^2/n)\lesssim h^{-3}(\log n)^{-24}$. Thus the affine-clock change of measure, contamination and cell-motion margins all have the required slack. The block cost $M\log^{3/2}n/\sqrt b=O((\log n)^{-1/2})$ vanishes. The clock slope stays in the deterministic range by the surviving height bound, and the entire complete-bin span has height variation $O(b/n)$ by telescoping the merge bound. All IT estimates over clocks, parameters and index intervals are simultaneous. Neither the bandwidth nor the selected spans are conditioned upon.

## Physical comparisons

On a surviving block the occupied heights are bounded above and away from zero. Each covering bin is inside a retained span because the span endpoints are knots. For any split in such a bin the difference of pilot means is at least $(s-\eta)w/2$, where $w$ is its full width. Thus the IT forbidden split, the removal of boundary bins and the two end-gap forcing tests work with $s/2$ and adjusted constants. For consecutive complete bins the signed difference of heights is positive by least count and at most $(s+\eta)(l_i+l_{i+1})/G$. Conversion to reciprocal heights gives the first inequality in IT (1).

For the simultaneous translations the two outer bins keep positive widths and every moved knot stays in its clean observation-free margin. Coupling points at the same relative coordinate bounds each change in the mean of $g-f$ by $\eta/G$ even when the width changes. With total affected count $O(b)$, the perturbation in units $n^2/G$ is $O(n\eta b/G^2)$. Division by $v_iv_j(v_i+v_j)\asymp(n/G)^3$ gives $O(\eta bG/n^2)$. Relative to the permitted $1/H$ this is at most
$$
C n^{-52/500}h(\log n)^{12}
\le C n^{-1/250}(\log n)^{42/5}=o(1).
$$
The remaining coefficient change in IT is $O(h^{-5}b^2/n+b n^{-5})=o(H^{-1})$. Hence the mesh parameter based on the first complete height remains valid. No comparison of two total losses at macroscopic scale or regularity of the second derivative of the pilot is required.

I find no substantive repair necessary. The wider bandwidth range needs the explicit PS §5 substitution above wherever that theorem is cited with its originally narrower interval.
