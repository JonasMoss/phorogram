# Charging the realised long-bin loss in the price argument

This is a conditional paper reduction for the [optimal price](critical-optimum.md).
It uses the [positive piecewise-smooth model](critical-global.md#statement),
the same deterministic prices and measurable one-unit near maximisers, and
the [truth-first normalisation](power-penalties.md#1-one-score-two-independent-powers)
$\phi_j''(u)=2u^{j-1}$. The fitting power $\alpha$ and evaluation power
$\gamma$ are fixed and nonnegative. The extra charge below is a proof
device. Only the fit at zero extra charge enters the risk.

The idea is to charge both the projection error and the sampling error
of a long bin in one perturbation. The Brownian scaling of this charge
matches the noise-square coefficient to first order in the tilt.
A bound on the expected supremum of the noise squares per unit length
then suffices. A separate diagonal argument in §5 removes the need for
a rate on the benchmark long count.

## 1. The charge and its units

Use $L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$,
$h=(L/n)^{1/3}$, $d=1/h$, $u=hL^{-6}$ and
$$
 B=L+\tfrac53\log L,\qquad P=B+2\log L,\qquad
 \lambda=P+s,\qquad \rho=e^{-(\lambda-B)/2}.
$$
In §§1–4 take $s=o(L)$ and $\lambda-B\to+\infty$, including along
subsequences. In particular $\lambda\ge L$ eventually. On slopes let
$r=(6f/f'^2)^{1/3}$, and set
$$
 T_j=\int_{\rm slopes}f^j/r,\qquad
 A_j=\int_{\rm slopes} f^j/(3\sqrt{2\pi}),\qquad
 b=T_\gamma/3,\quad C=T_\gamma/2 .
$$

Write $g_I=N_I/(n|I|)$ and let $D_I$ be the contribution of $I$ to
$D_\gamma(f,\widehat f)$. Use the raw height for $\gamma>0$ and
$(1-1/n)g_I+1/n$ for $\gamma=0$. In particular $D_I$ uses only
the endpoints, the count in the bin, $n$ and the deterministic density.
For a partition $\pi$ define
$$
 J(\pi)=\sum_{I\ {\rm long,\ wholly\ on\ a\ slope}}
       \min\{C_0,nD_I/L\},\qquad
 M(\pi)=\sum_{I\ {\rm short}} f(\inf I)^\alpha ,
$$
where long means $|I|>u$. Use the continuous one-sided data of each
slope piece at its boundary. Choose a fixed $C_0$ as specified below.
With $S_\lambda$ the original doubled score, put
$$
 V(s,v,y)=d^{-1}\mathbb E\sup_\pi
       \{S_\lambda(\pi)-vJ(\pi)-yM(\pi)\},\qquad
 U(s,v)=d^{-1}\mathbb E\sup_{\pi\ {\rm all\ long}}
       \{S_\lambda(\pi)-vJ(\pi)\}.
$$
The suprema use the original minimum width. We take $|v|\le 1$ and
$0\le y\le K\log L$ for fixed $K$. The finite-dimensional scores
are Borel on each partition space, including the strict long test.
The completed-law approximate selection argument of
[the surcharge draft](response-pressure.md#two-perturbations) applies
also to this bounded per-bin charge.

The normalisation is exact before clipping and restrictions on location,
since $n/(Ld)=d^2$. If $\widehat\pi$ is the actual fit and $H_n$ denotes
the expected scaled contribution of all long bins, we need
$$
 0\le H_n(\lambda)-d^{-1}\mathbb E J(\widehat\pi)=o(L^{-1}).       \tag{1}
$$

### Regular bins

On good slope tiles use the same uniform estimates as in
[the long calculation](critical-long.md#exceptional-regions) and
[the pressure comparison](response-window.md#comparing-the-long-only-score-to-brownian-pressure).
For any bin of length $H$ comparable to $h$, in a tile of length
$O(hL^4)$, freeze $f_0,f'_0,r_0$ at the tile reference point.
Put $z=H/(hr_0)$, $P(I)=\int_I f$ and $Z_I=(N_I-nP(I))/\sqrt{nP(I)}$. Uniformly
over these bins,
$$
 nD_I=f_0^\gamma(Lz^3/2+Z_I^2)+o(1).                            \tag{2}
$$
Indeed, with $\bar f_I$ the bin average, $nH(g_I-\bar f_I)^2=\bar f_I Z_I^2$.
The residual around the bin average integrates to zero, so the
cross term vanishes for a constant quadratic coefficient. The projection
part, multiplied by $n$, is $n f_0'^2 H^3/12+O(L(hL^4)^\eta)$ in squared-error units
for a Hölder exponent $0<\eta\le1$. Multiplication by
$f_0^{\gamma-1}$ gives the stated cubic since $r_0^3 f_0'^2=6f_0$.
On regular bins $|Z_I|=O(\sqrt{\log L})$ and the local height error
from $\bar f_I$ is $O(h\sqrt{\log L/L})$. The Taylor coefficient
differs from $f_0^{\gamma-1}$ by $O(hL^4)$, multiplying
$O(L+\log L)$. Uniform mixing changes the standardised noise by
$O(\sqrt{h/n})$ on these bins. All these errors are $o(1)$.

Choose $C_0>32\sup f^\gamma+1$ for $z\le4$. This covers the selected
regular bins, the frozen competitors $z\in t_v[1/2,2]$ of §3 and
the two long bins at the anchors of the exterior comparison. If
a larger fixed regular range is used, take $C_0$ above its largest
leading cubic by one. Fix the range first. The local length tests
use only that the extra cost is bounded per term at each fixed $C_0$.
Their eventual fixed accuracy and range can therefore be chosen
independently of $C_0$. By (2), clipping is inactive on these good
regular bins for all sufficiently large $n$. Repair bins at tile edges
can always be charged the full cap.

### Discarded loss

For (1) use only the exceptional-region estimates of the long calculation.
In detail, the flat and junction contributions to scaled long loss are
$o(1/L)$. On flats the expected noise sum is $O(L+d/L^2)$ by merging
in tiles of size $hL^3$ and a dyadic bound for larger bins.
At finitely many junctions the scaled projection cost is $O(1/d)$
by the slope length moments and the noise cost is $O(\log n/(dL))$.
Both are $o(1/L)$. On slopes one may use fixed multiples of $h$ as
the basic tiles with fixed buffers and local failure $O(L^{-12})$.
Every long meeting a retained tile is regular on its enlargement.
The remaining slope longs are contained in discarded regions of
expected length $O(h+L^{-12})$. Their normalised cubic sum is
$O((h+L^{-12})^{1/2})$ by the fixed-point length moments and
Cauchy–Schwarz. Their noise is controlled by
[the simultaneous count and surplus bounds](critical-geometry.md#2-no-concentration-on-bad-tiles),
including edge bins and the dyadic bound beyond $hL^3$.
In particular the expected noise sum is $o(d)$, enough after division
by $dL$. A compact-range quadratic upper bound controls the loss on
these regions. Outside the global good event the polynomial loss bound
uses the positive-power convention at zero or the $1/n$ KL floor.
Arbitrarily high polynomial confidence makes this negligible.
This proves (1) under those estimates. It requires no limit for the
average $Z_I^2$ on the selected regular bins.

## 2. Checking the short-bin comparison under this tilt

Use [the exterior comparison](rare-exterior.md) and
[the surcharge argument](response-pressure.md) with the following
modifications. The required conclusion is
$$
 V(s,v,0)-U(s,v)=2A_\alpha\rho+o(\rho+L^{-1}).                  \tag{3}
$$

* The merge, split, fixed-count and local shape tests each pay at most
  $C_0$ per affected long. This is absorbed in the original estimates.
  The terminal construction that eliminates $B'$ short bins changes
  at most $O(B')$ long terms. Its additional cost is $O(C_0 B')$,
  absorbed in $O(LB')$. The terminal comparison still needs the
  moment bound $\mathbb E n\int(g-f)^2=O(dL)$ for the perturbed fit.
  The bounded charge leaves the deterministic-chunk proof of the
  slope length moments and the count and surplus bounds unchanged
  in order.
* Keep all exterior charges exact, including $H_\varnothing$ for
  partitions having no open-tile cut. Those counts are known given
  the exterior data and the number of points in the tile. In the
  two interior longs of each empty proxy, include only the deterministic
  charges $-v f_0^\gamma z_i^3/2$ in original score units, dividing
  by $f_0^\alpha$ when normalising the proxy. Equation (2) and the
  simultaneous $Z_I^2=O(\log L)$ on these candidate longs bound the
  omitted charge by $O(\log L/L)+o(1/L)=o(1)$. This holds for every
  admissible anchor pair. Shifting a regular cut across a core or
  inserting a short changes the deterministic charges by
  $O(L^{-9/10}+L^{-6})$ at frozen coefficients. The proxy charges
  are fixed under the two translations of the Brownian motion at
  each fixed candidate position. Thus the proxy gain computations
  and the comparison thresholds survive with the original $o(1)$
  accuracy. Only the unconditional coupling failure is charged.
  In particular the minimum law is used before imposing success or
  the event that the empirical fit chose the given cell.
* For $m(y)=d^{-1}\mathbb E M$ at the perturbed fit one still needs
  $m(y)\le C'\rho e^{-y/2}+O(L^{-3})$ throughout the surcharge
  interval and $m(y)=A_\alpha\rho e^{-y/2}+o(\rho)$ for bounded
  $y$ when $s$ is bounded above. The rare coefficient is independent
  of $v$ by the preceding proxy estimate. Choose the local cap and
  confidence exponents before $K$. Keep the failure and one-unit
  slack costs additive for large $y$ where $\rho e^{-y/2}$ may
  be much smaller than a failure probability.

Conditional on these mark estimates, integrate by testing the two
approximate fits at consecutive surcharge values. Use a fixed mesh
on a bounded range, then unit steps up to $K\log L$. The tail beyond
$y_0$ costs $O(\rho e^{-y_0/2}+L^{-3}\log L+d^{-1}\log L)$, and
terminal merging costs $O(L^{-2})$. Taking the sample limit before
refining the mesh and sending $y_0$ to infinity gives (3). For
$s\to+\infty$ the upper bound alone gives $o(1/L)$.

## 3. The long-only pressure

Let $K_n$ be the expected pointwise tangent baseline divided by $d$ as
in [the pressure comparison](response-window.md). Let $F(\tau)$ be
[the homogeneous minimum cost per length](response-dilation.md) with
normalised spacings in $[1/2,2]$ and cost
$z^3/2+1-\tau X_I-\tau^2 Q_I$, where
$$
 X_I=2\sqrt6\int_I(\operatorname{mid}(I)-t)\,dW(t),\qquad
 Q_I=(\Delta_I W)^2/|I|.
$$
For the frozen piecewise coefficients write
$$
 k=f^{\gamma-\alpha},\qquad c=L+vk,\qquad
 t_v=(\lambda/c)^{1/3},\qquad \tau_v=\sqrt{L/(c\lambda)}.
$$
We obtain
$$
 K_n-U(s,v)=
 \int_{\rm slopes}\frac{f^\alpha}{r}\frac{\lambda}{t_v}
     F(\tau_v)+o(1/L).                                         \tag{4}
$$

To see the coefficient, freeze on a pressure tile of length comparable
to $hL^4$. Subtract the random tangent baseline before discarding
any part of a tile. On a regular bin the negative centred empirical
score divided by $f_0^\alpha$ in units $hr_0$ is, including the charge,
$$
 (L+vk)z^3/2+\lambda-\sqrt L X_I-(1-vk/L)Q_I+o(1/L).
$$
Here the original score approximation uses the uniform macroscopic
coupling and tangent expansion. Equation (2) divided by $L$ gives
the charge. The same coupling gives $Z_I^2=Q_I+o(1)$ uniformly on
the regular bins, from the path error $O(\log n/\sqrt{nh})$ plus
positive powers of $h$ times polynomials in $L$, and the local noise cap.
The error is per bin and $O(d)$ bins occur on the regular chains.
No conditioning on the chosen partition enters this calculation.

Dilation by $t_v$ multiplies the cubic by $t_v^3$ and $X$ by
$t_v^{3/2}$, preserving $Q$ in law for the whole field of competitors.
After division by $\lambda$, the two noise coefficients are $\tau_v$
and $q_v=(1-vk/L)/\lambda$. The key identity is
$$
 q_v-\tau_v^2
 =\frac1\lambda\left(1-\frac{vk}L-\frac1{1+vk/L}\right)
 =-\frac{(vk/L)^2}{\lambda(1+vk/L)}.                             \tag{5}
$$
Since $k$ is bounded and $\lambda/L\to1$, (5) is $O(v^2 L^{-3})$.
The supremum over admissible chains of the sum of $Q$ has expected
value at most a constant times the horizon for horizons above one.
Each unit interval contains at most three starts, each length is at
least $1/2$, and the oscillation on a fixed enlargement has bounded
second moment. The cost of replacing $q_v$ by $\tau_v^2$ is therefore
$O(v^2 L^{-2})$ per original length after restoring $\lambda/t_v$.

For the remainder of (4) use the tile comparison and the
[pressure error ledger](../reviews/price-window.md#error-ledger-at-pressure-precision).
The long-only lower comparison uses $z\in t_v[1/2,2]$ on each
tile. The upper comparison uses the regular fit and repairs a
bounded number of edge bins. The charge on discarded or repaired
bins is bounded by $C_0$ per bin. The same tilt-independent bounds
on their counts suffice, including bad tiles, flats and junctions.
The required precision in expected unnormalised score is $o(d/L)$.
The repair and finite-horizon errors each cost $O(L^{-3})$ after
normalisation by $d$. Unfreezing costs $o(1/L)$ by Hölder continuity,
bounded reciprocals and the Lipschitz bound on $F$. This identifies
the remaining inputs to (4), independently of the selected-noise
convergence lemma.

## 4. The two secants and the risk increment

Fix $0<a\le1$ independently of $n$, and write
$$
 E_v(s)=-\frac{U(s,v)-U(s,0)}v,\qquad v=\pm a.
$$
Testing the actual one-unit fit at the tilted prices gives
$V(s,v,0)\ge V(s,0,0)-1/d-v\mathbb E J(\widehat\pi)/d$.
By (1) and (3),
$$
 E_a(s)-o(\rho+1/L)\le H_n(P+s)\le E_{-a}(s)+o(\rho+1/L).        \tag{6}
$$
The slack $1/(ad)$ is negligible. The leading term in (3) cancels
because the same coefficient holds at either tilt. The sampling
part of long risk is already inside (6).

Set $\tau_0=\lambda^{-1/2}$ and let $p_{s,v}$ be the secant slope of
$F$ between $\tau_0$ and $\tau_v$ at each slope location. The quotient
of the integrand in (4), suppressing the factor $f^\alpha/r$, is
$$
 k(\lambda/L)^{2/3}
   \left[F(\tau_0)/3-\tau_0 p_{s,v}/2\right]+O(|v|/L).
$$
This follows by expanding $(1+vk/L)^{1/3}$ and $(1+vk/L)^{-1/2}$,
using the exact secant for the change of $F$. All secants are bounded.
In particular $F(0)=3/2$ gives $H_n(P)\to C$ already at fixed $a$.
The short loss at $P$ is $O(1/L)$ by the rare-mark input.

For increments assume the [unit-price slope estimate](response-tubes.md)
for $j(q)=F'_-(q^{-1/2})$,
$$
 \sqrt q\,[j(q+1)-j(q)]\to0 .
$$
Concavity and telescoping, enlarging the interval by one price unit
on either end for corners, give
$p_{s,v}=j(P)+o((1+|s|)/\sqrt L)$ uniformly in location.
Indeed the two price arguments are $\lambda$ and $\lambda(1+vk/L)$.
Both are within $O(1+|s|)$ of $P$ and lie in $[L/2,2L]$ eventually.
Inside the brackets, replacing $\tau_0$ by $P^{-1/2}$ after this
slope replacement costs $O(|s|L^{-3/2})$. The common bracket tends
to $1/2$. Expanding the prefactor about $s=0$ therefore gives
$$
 E_v(s)=c_n+bs/L+O(a/L)+o((1+|s|)/L),
$$
where $c_n$ is independent of $v,s$ and the big-O constant is uniform
for $0<a\le1$. The little-o in (4) was divided by a fixed $a$.

Use (6) at offsets $s$ and zero. Divide the error in the resulting
increment by $(1+|s|+e^{-s/2})/L$ and take the limit superior before
sending $a$ to zero. Since $L\rho=e^{-s/2}$, this gives
$$
 L[H_n(P+s)-H_n(P)]=bs+o(1+|s|+e^{-s/2}).
$$
This has the precision required by the
[argmin theorem](critical-optimum.md#risk-differences-and-the-argmin).
For $s\to-\infty$ it allows errors small relative to the rare term.
A statement uniform in shrinking tilts is unnecessary.

## 5. Localisation with a qualitative count estimate

Use the first-order ratio exclusions and the ratio-one geometry of
[price localisation](price-localisation.md). Let $W(q)$ denote the
expected empirical penalty weight divided by $d$ at price $q$.
Write $W_{\rm long}(q)$ for its contribution from long bins wholly
on slopes. For any $q/L\to1$, geometry, exceptional counts and the
uniform empirical height bound give
$$
 W_{\rm long}(q)\to T_\alpha .
$$
For the total scaled risk $R_n$ of the actual fit, suppose
$R_n(\lambda)\le C+o(1)$. The first-order arguments
give $\lambda/L\to1$ and $W(\lambda)\to T_\alpha$. In particular
the good long bins already cost at least $C-o(1)$, forcing the
expected normalised count of good shorts to tend to zero.

For $t\in[L^{-1/4},1]$ put $Q(t)=B-2\log t$. Define the deterministic
quantity
$$
 e_n=\sup_{L^{-1/4}\le t\le1}
      |W_{\rm long}(Q(t))-T_\alpha|.
$$
Then $e_n\to0$, since any sequence of approximate maximisers gives
$Q(t)/L\to1$. Each expectation is finite and uniformly bounded at
fixed $n$ by the minimum width. This is a supremum of numbers, so
joint sample-price measurability is unnecessary. Choose
$$
 t_n=L^{-1/4}+\sqrt{|W(\lambda)+2/d-T_\alpha|+e_n}.
$$
Eventually $L^{-1/4}\le t_n\le1$ and $t_n\to0$. At this probe,
$Q(t_n)-B\to\infty$ and $Q(t_n)-B\le(\log L)/2$.
The [weighted rare-count formula](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
at zero tilt gives $A_\alpha t_n+o(t_n)$ in normalised expected
slope-short weight. Replacing left-end by empirical weights costs
$o(t_n)$ by the global height bound, short widths, bounded expected
normalised counts and the $O(1/d)$ mass discount. Assign any junction
shorts once, or discard them at negligible cost. Thus
$$
 W(Q(t_n))\ge T_\alpha-e_n+(A_\alpha/2)t_n
$$
eventually. If $\lambda+1\le Q(t_n)$, the two one-unit comparisons
give $W(Q(t_n))\le W(\lambda)+2/d$. Hence
$$
 (A_\alpha/2)t_n\le |W(\lambda)+2/d-T_\alpha|+e_n\le t_n^2,
$$
impossible eventually. It follows that
$\lambda-B>-2\log t_n-1\to\infty$.
Only the qualitative long-weight limit entered this step.

## 6. Scope of the reduction

The new calculation is (5) combined with charging the realised loss
and the diagonal argument of §5. It avoids a quantitative rate on
the benchmark long count, a translated-grid estimate for the selected
noise squares, and the limit of the noise squares on homogeneous
near minimisers. The translated-grid estimate for the **linear**
Brownian term is still used in the proposed unit-price slope proof.

The [first-order ratio bounds](price-localisation.md#first-order-risk) and
[unperturbed short-loss theorem](critical-geometry.md#expected-short-bin-loss) now
hold in Lean. This capped route still needs the exceptional-region
estimates at the required precision, the perturbed comparison in §2,
the centred pressure approximation with repairs, and the homogeneous
pressure and unit-price slope estimates.

The [Lean pressure reduction](response-profile.md#pressure-comparison) charges
all long-bin loss without clipping. It verifies measurable selection
and the passage from fixed-tilt comparisons to the optimal penalty.
Its negative-tilt bound concerns a potentially larger supremum than
the one in this draft. That comparison remains open. The
[direct tests](response-profile.md#from-regular-tiles-to-the-proposed-price)
avoid this supremum and give the [sharp price](critical-optimum.md)
in [SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean)
(**Lean**). No human has read this proof.
Two earlier Lean results apply to the draft directly.

* [FastLossTilt](../lean/Penalised/FastLossTilt.lean) proves (5) and
  bounds its effect on the infimum of the cost, allowing a random
  envelope for the noise squares. Under the stated integrability and
  boundedness hypotheses the expected error is negligible after
  multiplication by $L$.
* [LossProbe.localise](../lean/Penalised/FastLossProbe.lean) proves
  the conclusion of §5 from qualitative convergence of the long
  weights, the rare short-weight limit, the decomposition inequality
  and the price comparison. It obtains the uniform error over the
  probe interval from sequential convergence.
