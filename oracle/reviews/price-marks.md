# Check of the rare-mark contribution to the optimal price

I checked [the rare scan](../notes/critical-rare.md),
[exterior optimisation](../notes/rare-exterior.md),
[geometry and aggregation](../notes/critical-geometry.md) and
[short-bin surcharge](../notes/response-pressure.md).
I found no blocking error in this part of the paper argument.
The checks below specify the error scales and conditioning needed.
This review uses the cited compact Gaussian scan law, the Brownian
minimum disintegration and interval KMT as inputs. It does not
verify the long-only pressure approximation or its curvature bound.

## Relative accuracy of the scan

Let $l=\log L$, $x=\lambda-L-(5/3)l$, $y$ be the extra surcharge
and $\rho_y=\exp(-(x+y)/2)$. For a fixed compact microscopic start
window and a constant height offset $u$, the block calculation gives
$$
 (Lq)^{-1} z^3 e^{-z^2/2}/\rho_y
 = (z^2/L)^{3/2} e^{-u/2},\qquad
 z^2=L+(5/3)l+x+y+u .
$$
Thus at $x+y\to\infty$, $x+y=o(L)$, the opposite-sign correction
remains negligible relative to $\rho_y$. This uses the same compact
coefficient as the [local review](curve-local-ref.md).
The sum-to-union correction on independent blocks is
$O(\rho_y^2)$ before division. The omitted gaps for durations at
most $Mq$ require enlargement by $Mq$ only. Charging $L^{-6}$ at
every gap would invalidate the estimate. The draft enlarges once
by $L^{-6}$ for the longer durations, which is sufficient.

Conditionally on the core summaries, a minimum at least $b$ from
the endpoints leaves both radial durations at least $Lb$. The
terminal-vector drift per time is at most
$O((\log L)^{5/2} L^{-1/20})$. In the tail bound this makes
the terminal correction uniformly negligible even when one
endpoint height is arbitrarily close to the minimum. The density
bound for the vector at time $j$ and the independent subsequent
bridge fluctuation give the stated summable estimate. An almost
boundary minimum uses the long side only in the trimmed upper
bound. Equality for the full core would be false uniformly. It
is important that the lower comparison uses only a lower bound
there. The coefficient is
$$
 16 c_* /(2ar)^2= 4 c_* r/6 = r/(3\sqrt{2\pi}).
$$

## Selection under changes of the Brownian path

* Use half-open tiles $[0,\tau)$ for counting and the closed interval
  for testing competitors. A cut at $\tau$ leaves the open tile
  empty. A short starting to the left and ending in the interior
  can be merged rightward for the empty competitor. Deterministic
  tile endpoints have zero sample mass almost surely. A random
  cut can lie at a deterministic endpoint, so this distinction
  is useful.
* Conditioning on the exterior and the inside count leaves the
  inside positions iid with the restricted CDF. For labelled data
  include the outside labels, or independently randomise the
  inside labelling after coupling. Choose the conditional uniform
  coupling for each integer count and complete it to a motion.
  Its marginal motion law is the same at every count. At exceptional
  counts including zero take independent motions and charge failure.
  Bridge exchange therefore gives the requisite independence of
  the two motions from the exterior data. No independence of
  the sample selector from either motion is used.
* For a selected cut the deterministic imbalance contribution to
  a motion across a core is
  $O(Lp((l/L)^{1/4}+p))=o(1)$. The leading linear coefficient
  is $-a(B-A)\sqrt L$. In particular the first downward translation
  raises the empty proxy by order $l^4$ uniformly in *every*
  admissible anchor pair, which is stronger than knowing this for
  the selected anchors. Exterior terms and competitors outside
  the cell remain fixed. The near-optimality comparison uses the
  target coupling only after the images have been made disjoint.
* The reverse shift needs the original selected anchors only.
  The displacement $\delta=l^4/\sqrt L$ overwhelms $l/\sqrt L$
  and obeys $\delta\sqrt{l/b}+\delta^2/b=o(1)$.
  A translated minimum must therefore be in $K_1$. Use the
  preimage of the strict event under translation in the marginal
  exterior-and-motion law. Conditioning a bridge on empirical
  coupling success instead would change its law.
* The strict-competitor loss $F_T$ is paid once per tile. At most
  two parity classes of selected interfaces are needed because
  replacements preserve both anchors. Thus $\sum_T\Pr(F_T)$
  costs $O(1/\eta)$ for fixed tolerance $\eta$, even though a
  different coupling is used to prove each tile inequality.
  This applies to the perturbed criterion as well, with $F_T$
  defined anew for that criterion.

## Geometry and the surcharge range

The pair threshold in the surplus estimate is per pair. Inward
rounding gives disjoint Gaussian cores and the overlay of the two
grids leaves only one free shared-endpoint coordinate. Integrating
the tail after the factor $1+1/L$ changes the leading exponential
by a bounded factor. Absorption in the merge estimate uses
$0.9>1.2/2$. The claim on selected bad tiles of mean size
$O(dL^{-D})$ should be read with $D>1$ for $o(d/L)$ count cost,
and $D\ge6$ with a large surplus exponent for the surcharge
argument. When counting complete bins, take containment in a
single tile and charge crossing bins separately. This also avoids
applying the width-restricted surplus bound to bins spanning a
large union of tiles.

One potential circularity is choosing $K$ for the terminal surcharge
after fixing the cutoff $C_0$ above which $s+y>C_0 l$ eliminates
regular slope marks. Fix the confidence exponent and local scan
cap first. At every fixed $K$, $Kl=o(L)$, so the upper and lower
regular-length constants and enlargement can be chosen independently
of $K$, with the starting sample size allowed to depend on it.
Deletion of one isolated short saves $\lambda+y$ in frozen units up
to $O(1)$ since the surcharge weight error is $O(Klh)=o(1)$
and the capped tilt changes by at most a constant. The local
scan cap now supplies a common $C_0$, permitting $K>C_0+3$.

For the upper bound through $s+y\le C_0l$ the shifted threshold
can have $\rho_y\ll L^{-6}$. Do not divide the empirical failure
or the one-unit slack by $\rho_y$ before summing. The raw upper
bound after phase averaging, at fixed tolerances, is
$$
 m(y)\le C\rho_y+O(L^{-6})+O(1/d)+O(L^{-3}).
$$
The last term includes flats. The pressure draft retains these
errors. It would be incorrect to invoke the relative-error form
of the unperturbed tile inequalities outside its stated range.
Only the bounded-$y$, bounded-above-$s$ equivalence needs the
stronger relative precision, where $\rho_y\gtrsim L^{-1}$.
Averaging the *raw* counts avoids any joint measurability issue
with auxiliary phase-dependent couplings.

## Removing the terminal penalty

With $B$ terminal shorts, group complete runs to lengths in
$(u,3u]$ or attach residual runs of total length at most $u$ to
existing longs. An all-short partition necessarily produces a
complete group since its total length exceeds $u$.
Use the original height of an attached long as reference even
if it receives two attachments. With $a=hL^{-3}$ the large-long
charge is at most
$$
 O\left((u/a)\,dL + nua^2\,\mathbb E B\right)=O(d/L^2).
$$
Here $u/a=L^{-3}$, $nua^2=L^{-11}$ and $\mathbb E B=O(d/L^3)$.
The small-long charge uses $u/|I|\le1$ and the uniform surplus
bound for distinct selected bins. An endpoint shared by two
attachments entails bounded multiplicity. Since $U$ is an
unrestricted long-only supremum, the terminal selector need only
produce one feasible long-only competitor. This gives the desired
upper bound plus the original $1/d$ allowance after normalisation.

Finally the surcharge sums have at most $O(l)$ one-unit errors
after the initial fixed mesh. Since $lL^{-3}+l/d=o(L^{-1})$,
their contribution vanishes at the required scale. Integration
of the leading mark frequency gives $2A_\alpha\rho$, independent
of a bounded long tilt. The positive tilt gives the lower risk
bound and the negative tilt gives the upper one. At negative
diverging offsets the transferred error is only $o(\rho)$,
which suffices for exclusion by the short risk itself.

For first-order localisation see the separate
[price comparison](../notes/price-localisation.md).
