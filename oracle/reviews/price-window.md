# Adversarial check of the long-only pressure and price transfer

I checked [the long-only pressure approximation](../notes/response-window.md)
and [the all-sequence profile](../notes/response-profile.md) against
[the short surcharge](../notes/response-pressure.md), [the long risk](../notes/critical-long.md)
and [homogeneous scaling](../notes/response-dilation.md). I found no
blocking error in the transfer under their stated inputs. This review
does not certify the stochastic inputs, first-order localisation, or the
separate proof of the unit-increment bound.

## Error ledger at pressure precision

The comparison needs an error $o(d/L)$ in the expected unnormalised
score. It is important to remove the true pointwise tangent before
dropping any part of a tile. The empirical perturbation of that baseline
has mean zero globally but need not have mean zero on a discarded set.

* For a regular bin of length $H\asymp h$ in a good tile of length at
  most $2hL^4$, set $\bar f=H^{-1}\int_I f$, $M=N-nP$ and
  $g=N_I/(nH)$. Before subtracting the penalties, the exact difference
  of empirical score and baseline is
  $$
    nH D_\phi(g,\bar f)-n\int_I D_\phi(f,\bar f)
        +\int_I(\phi'(\bar f)-\phi'(f))\,dM ,
  $$
  where the first argument of $D_\phi$ is evaluated against the
  tangent at the second. Thus the cross term has the sign of
  $f'_0(\mathrm{mid}(I)-x)$. In units $hr$ the deterministic cost
  divided by $f_0^\alpha$ is $Lz^3/2$ since $a^2r^3=6$. The stochastic
  terms have coefficients $1$ on $Q$ and $\sqrt L$ on $X$.
* Freeze the test function in the last integral to
  $2f_0^{\alpha-1}f'_0(\mathrm{mid}(I)-x)$. On $I$ the sum of the
  endpoint error and total variation of the remainder is
  $O(h(hL^4)^\eta)$ for $0<\eta\le1$, by integrating the derivative
  and using the definition of the average. Integration by parts
  against the **increment starting at the left endpoint** bounds
  the remainder by $O(\sqrt L(hL^4)^\eta\sqrt{\log L})$ at the stated
  local confidence. Use the left-continuous count convention at
  sample-dependent endpoints. Integrating over the whole uncentred
  prefix would not justify this estimate. Replacing the remaining
  process by motion costs $O(h\log n)$ from KMT in the linear term,
  plus clock and bridge errors of polynomial order in $L$ times a
  positive power of $h$. The quadratic plug-in term requires the
  normalised KMT error $O(\log n/\sqrt{nh})$ times a local noise
  bound. These errors are $o(L^{-2})$ because $L=O(\log n)$.
* Tiled regular chains have $O(d)$ bins. The repair cost of order
  $L$ per boundary totals $O(d/L^3)$. For geometry restricted to
  lengths strictly above $u$, the split of a huge bin must leave
  buffers longer than $u$ on both sides of both chunks together.
  This holds by choosing the chunks strictly inside the fixed
  enlargement as in the geometry argument. The replacements of
  bounded regular chains have a fixed positive lower length in
  local units. For bad interior tiles the per-tile bound
  $O(L^{10}(1+\log L)L^{-15})$ on the expected positive contribution
  of bins up to $hL^3$ gives $O(L^{-9}(1+\log L))$ after summation
  and division by $d$. Here $L^{-15}$ follows from Cauchy–Schwarz
  and does not require independence between bins and failure.
  Longer bins on slopes also have a bounded additive tilt per bin,
  covered by their deterministic count $O(d/L^3)$.
* For the finitely many junctions, splitting a bin for the upper
  estimate should affect only the unpenalised tangent comparison.
  Do not charge new penalties or use the global minimum width on
  the artificial fragments. Bound the original tilt by a constant
  and drop its nonpositive penalty. For fragments shorter than
  $(\log n)^2/n$ the original fitted height stays in the positive
  compact range on the global event. For larger fragments use
  KMT down to this threshold and the tangent estimate on each
  piece. The upper loss $O((\log n)^2/d)$ is $o(1/L)$.

## Clock perturbation and the sign of the risk bounds

With $c=L+vk$, $k=f^{\gamma-\alpha}$ and $t_v^3=\lambda/c$,
Brownian scaling multiplies $X$ by $t_v^{3/2}$ and preserves $Q$.
The transformed score cost is multiplied by $\lambda$ per bin,
and there are $1/t_v$ normalised units per old length. The noise
coefficient on $Q$ is $1/\lambda$, while $F$ uses $L/(c\lambda)$.
Their difference is $O(|v|/L^2)$. The near-optimiser noise lemma
is needed even though these are small numbers. Multiplication
by $\lambda/t_v$ makes this a first-order term on the $1/L$
risk scale. The finite horizon itself contributes $O(L^{-3})$.

For $\tau_0=\lambda^{-1/2}$ let $p_v$ be the actual secant slope
between $\tau_0$ and $\tau_v$. In the difference quotient the
three terms inside the bracket are
$$
 F(\tau_0)/3,\qquad -\tau_0p_v/2,\qquad -1/\lambda.
$$
Multiplying the third term by $LT(\lambda/L)^{2/3}$ gives
$-T(L/\lambda)^{1/3}$, cancelling $T$ up to $o(1)$ for
$\lambda/L\to1$. The correction cannot be omitted in the absolute
minimum formula. The positive tilt gives the lower risk bound
because the empirical maximised score subtracts the tilt.
For $|s|=o(\sqrt L)$ the errors from replacing the smooth prefactor
and the value of $F$ in the baseline are
$O((|s|+\log L)/\sqrt L+s^2/L)=o(1)$. The same additive error is
not available for general $s=o(L)$, where the relative version
in the window argument is needed.

## Corners and minimisation

Concavity gives $j(q)=F'_-(q^{-1/2})$ nondecreasing and right
continuous. The secant at tilt $v$ uses the two price arguments
$\lambda$ and $\lambda(1+vk/L)$. At lower price $P+s$ and higher
price $P+s_*$, separated by at least $\delta$, the secants for the
forward and backward tilts are ordered whenever
$a<\delta/(4\sup k)$ eventually. This verifies the lower comparison
even if $F$ has corners. The bounded derivative of $g$ on the
right-hand window costs $O(\delta)$ when converting to the scalar
profile. The pressure error divided by $a$ is only established for
fixed nonzero $a$. Take the large-sample limit before sending $a$
to zero, or use the stated diagonal choice.

In the converse obstruction, picking a subinterval with at least
$\eta/k$ slope increase and placing the proposed offset one such
interval to its left costs $O(k^{-2})$ in the smooth component
versus a gain of order $1/k$ in the correction. The actual lower
and upper secants straddle that subinterval for fixed
$\delta<1/(4k)$ and sufficiently large indices. A further decrease
of $\delta$ absorbs the $O(\delta)$ term. This argument needs no
continuous dependence of the histogram selector on its price.
