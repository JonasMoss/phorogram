# Competing-peak payments at four intermediate CART nodes

*Computer-assisted paper argument. The incoming contact laws, analytic error bounds and computation await independent review. The deterministic long-root comparison remains open.*

## 1. Result

The [separate payment proposal](cart-witness.md) earns strictly positive credit above the signed floor on four [exported nodes](../sim/cart/gate/mid_states.csv). The calculation uses continuous monitoring for the signed winner and a sufficient test at **34 points** for the opposite peak. The table gives lower bounds on conditional probabilities and expected **local** payments. Costs are raw, with no child payments, forced tips or root noise.

| Path | Length | Witness probability | Floor | Witness with height alone | Witness with location bounds | Gain over actual floor |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3.5 | 0.534669 | 0.308630 | 1.223867 | 1.292314 | 0.700098 |
| 93 | 4.5 | 0.041951 | 0.190404 | 0.301912 | 0.347512 | 0.108120 |
| 114 | 2.5 | 0.987560 | 0.380589 | 1.009784 | 1.034259 | 0.502219 |
| 260 | 3.515625 | 0.244805 | 0.170285 | 0.586397 | 0.625687 | 0.331553 |

The floor column includes location bounds. Both witness columns bound the same signed two-test payment $q$. Adding two location tests raises the lower bound in every example. The final column bounds $E(q-F)$ **directly**. Subtracting two lower bounds would not give that conclusion. All figures are rounded down from the [twelve-place results](../sim/cart/gate/witness_bound.csv).

The four states were chosen for length and geometry from the length-33 state-9 pilot. Path 114 has three inherited constraints. Path 260 has no inherited ceiling on $(561/256,81/32)$ inside its search window. The table assigns no population weights. Comparing its entries directly with the normalized eight-cut target of 3.001 would mix two different quantities.

## 2. Contact laws and ties

Use the [restored contacts](cart-contact-sign.md#2-contact-masses) on the exact decimal rows. Write $U$ for the inherited upper envelope and $D_U$ for its double entrance mass. In noise coordinates $W$ with the chord removed, set
$$
 r(x)=\sqrt{x(\ell-x)/\ell},\quad Z(x)=(W(x)+x(\ell-x)/2)/r(x).
$$
On $[\ell/4,3\ell/4]$ write $m=\max Z$, $v=\max(-Z)$. The stopping threshold is $\tau=\sqrt{b}/4$ for $b=\ell^3/12$. Use the [floor $F$ and ideal payment $I$](cart-witness.md#1-two-marginal-calculations-suffice-for-a-lower-bound).

Under either the incoming contact law or its polygonal restriction below, the path on this closed search interval is absolutely continuous with respect to an ordinary pinned bridge restricted to the same interval. Indeed the exterior pieces supply entrance densities at the two interior boundary values, and the remaining restrictions multiply the ordinary bridge kernel by indicators. The free exterior densities are strictly positive. This uses the [contact construction](cart-contact.md#3-deriving-the-entrance-weight).

Regress a free bridge on its value at $\ell/4$. On the search the coefficient is $(\ell-x)/(3\ell/4)\ge1/3$. Conditional on the independent residual, increasing that scalar strictly increases both $\max Z$ and $\min Z$ by at least the increase times a positive constant. The scalar has a density, so the event $m-v=0$ has probability zero. The same argument excludes atoms in $m$. Thus $q\ge F$ almost surely, and $q=I$ on $v>\max(m,\tau)$.

## 3. Continuous upper tests and finite lower tests

[The generator](../sim/cart/gate/witness_mass.py) inserts every inherited domain edge and both search endpoints. It divides a gap of length $d$ into $\lceil64d/\ell\rceil$ equal pieces. The four meshes have 65 to 67 segments each. Each uses all knots in the closed search as witnesses.

For the inner incoming polygon $P$, interpolate the minimum lower endpoint values of the active walls, dropping each end by $h^2/8$ on a segment of duration $h$. At a contact keep the pin fixed and drop the other end by $h^2/2$. For the outer polygon use the upper chord of a single active wall minimizing the sum of upper endpoint estimates. These are ordered by the [curvature argument](cart-positive.md#2-a-joint-height-and-location-test). Where no wall is active use a free transition. Enforce both adjacent limits at each knot.

Compute $D_P$ in both directions and an upper bound for $D_U$ from the outer polygon. For all remaining tests fix the **same** inner polygon $P$. Its unnormalized contact measure on the search is dominated by that of $U$. One may compare at positive pin gaps and pass to the interior entrance laws, or compare the exterior entrance densities and interior indicators separately. The lower bounds on $D_P/D_U$ range from 0.981496 to 0.992454. The lost mass earns zero in the lower estimate.

Let $T(u)$ be the mass under $P$ with $m\le u$. On the search add the ceiling $C_u=ur-x(\ell-x)/2$. The code checks $u^2\le64(3\ell/16)^3$, so $|C_u''|\le1$. The lower polygon uses the lesser of $P$ and the search chord lowered by $h^2/8$ at each endpoint, interpolating between the resulting minima. The upper polygon selects one entire segment, either $P$ or the search chord raised by $h^2/8$, choosing the smaller midpoint. For a convex search ceiling no upward shift is needed.

Use the height bands in the [mass table](../sim/cart/recovery/README.md#lost-files) (lost), with the first ending at zero and the last unbounded. Let $y_0$ be the first thousandth strictly above $\tau$. For $a<m\le c$ with $c\le2.5$ take $y=\max(y_0,c)$. The event $E$ that some witness has $-Z>y$ suffices. Above 2.5 omit the bonus. Write $T_N(u,y)$ for $T(u)$ with the additional lower cutoff $W(x)\ge-yr(x)-x(\ell-x)/2$ at each witness. The crossing mass on the band is
$$
 [T(c)-T(a)]-[T_N(c,y)-T_N(a,y)].
$$
Use zero for both terms at $a=-\infty$. Take opposite directed endpoints for each subtraction and clip probability lower bounds at zero. The [knot error analysis](cart-knot-error.md) allows $10^{-10}$ per mass in addition to directed integer rounding.

For positive bands bound the mass with shorter fraction at least $s=5/16$ or $6/16$. Use the [mixed height test](cart-positive.md#2-a-joint-height-and-location-test) relaxing the cap from $a$ to $c$ only on whole segments contained in the desired central interval. Subtract the upper mass $T(a)$. Repeat on the two outer intervals to get an upper bound by subtraction from the band mass. A segment straddling a dividing point stays at the stricter cap. When a dividing point is a knot, the adjacent unrelaxed side enforces that same cap there. Hence an exceedance certifies strict membership, including for the outer test.

## 4. Pricing and transfer

[The price calculation](../sim/cart/gate/witness_price.py) sorts each positive band's mass in decreasing order of shorter fraction, splitting atoms if necessary. If the central mass at $s$ is in $[l,h]$, ranks below $l$ have shorter fraction at least $s$, and ranks above $h$ have shorter fraction at most $s$. Split at all such endpoints and at the lower and upper band masses. Ranks potentially exceeding the true band mass are optional.

At shorter fraction $t$ the gain is $G=3bt(1-t)$, increasing through $1/2$. For a band entirely above $\tau$ the floor $\min(G,(m-\sqrt G)^2)$ is bounded below by the minimum of the lower gain and the squared distance between the height and signal intervals. Allow zero floor on any positive band intersecting $(0,\tau]$. The nonpositive band has constant $F=9b/16$ and $I=b$.

With $f_i,g_i$ lower bounds on $F,I$ for rank layer $i$, mass $w_i$ and certified crossing mass $z$ on the band, use
$$
 q\ge\min(F,I-p)+p1_E,\qquad
 \sum_i w_i\min(f_i,g_i-p)+pz.
$$
The sum bounds the unnormalized contribution from below when $f_i$ is replaced by zero on optional ranks. This retains negative payments. The slope drops by $w_i$ at $g_i-f_i$. Choose the first breakpoint where cumulative weight reaches $z$, or zero if $z=0$. With prices fixed, restore the actual lower floors on optional ranks and impose the known interval for the total $D_P$. Fill optional masses in increasing order of their first-term cost, relaxing their rank order. The ratio to total mass is monotone or constant between consecutive breakpoints. Check all endpoints in the allowed interval, including its boundaries. Multiply the resulting nonnegative lower estimate by $D_{P,-}/D_{U,+}$. This transfer uses nonnegativity of $q$ outside the inner polygon, even when the priced expression can be negative.

**Direct gain.** On $E$, $q-F=I-F$. This equals $7b/16$ on a stop, and $G$ for $0<m\le\tau$. Above $\tau$ it equals $(m(2\sqrt G-m))_+$. Lower $\sqrt G$ to a rounded lower bound $s_0$ on $3\sqrt b/4=3\tau$. The remaining quadratic is concave in $m$, so use the smaller value at $\max(a,s_0/3)$ and $c$, clipped at zero. This also bounds the small-positive part of a straddling band since the quadratic is at most $s_0^2$. Multiply by the lower crossing mass, sum, and divide by the upper $D_U$. Outside the witness events $q-F\ge0$.

[CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the separate payment inequality, the gain reduction, the quadratic endpoint bound, the mass identity and the finite price optimality criterion. The probability laws, rank construction, quadrature and numerical tables remain outside Lean. A uniform result still needs control of the conditional child states and their visit frequencies across the starting family.
