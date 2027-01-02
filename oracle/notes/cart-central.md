# A restricted lower sum through the large CART cuts

*Paper calculation conditional on the [prefix argument](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix). Rational arithmetic, no sampling. This test is far too lossy to prove the desired gap.*

The purpose here is to check a class of contributions with many inherited constraints at actual starting lengths. The result is a lower sum just above $1.29\cdot10^{-37}$, negligible compared with 3.040. The [short-interval argument](cart-short.md) gives a much better standalone lower bound. The two bounds cannot simply be added under the cap.

## 1. Prefixes and slopes

Fix $R\in[2^{20},2^{21}]$. Take $m=16$ if $R\le56\cdot2^{15}$, otherwise $m=17$. Follow any $m-1$ turns. In each of the $m$ nodes require displacement $|\delta|<0.4$ from the midpoint and standardized noise $|z|<1$ at the winner. Index cuts **backwards**, from $m-1$ at the root to 0 at the last. At level $k$ the nominal length is in $[28,56]2^k$ and the error is less than 0.8, by halving and adding the displacement. All cuts are interior. Put
$$
 l_k=28\cdot2^k-2,\qquad d_k=14\cdot2^k-2 .
$$
A cut at this level leaves one discarded gap of length at least $d_k$, or two gaps when $k=0$. Both endpoints of each gap are earlier winners or original root endpoints. All gaps have length at least 12. The last node has length in $[26,58]$ within the charged band, and $z^2\le1$ is below its bias gain. Its contribution guarantees a capped score at least $3.63z^2/58$.

Join all specified noise values linearly, giving a polygon $\mu$. Each split of length $l$ changes the chord slopes by magnitudes at most
$\sqrt{(l+2)/(l(l-2))}$, since the changes are $|z|\sqrt{(1-p)/(lp)}$ and its reflected version. Thus on a gap created at $k$, the slope differs from that of every relevant ancestor chord by at most
$$
 E_k=\sum_{j=k}^{16}\sqrt{\frac{l_j+2}{l_j(l_j-2)}}.
$$
Use $M_k=E_k+0.224<0.92$. On more deeply refined pieces of the same ancestor one may always use $E_0$.

## 2. Inside all walls

For an ancestor of length $l$ let $y$ be its cut, $x$ a site in its middle half, and $r$ its contrast normalizer as in [(1)](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix). All observed winners are positive. The upper wall relative to its chord changes from $y$ to $x$ by
$$
 C\big((x-y)^2+2\delta(x-y)\big),\qquad
 C=\frac{r(x)/2-z/l}{r(x)+r(y)} .
$$
This follows by differencing the squares of $r$. Since $r/\sqrt l\in[\sqrt3/4,1/2]$, $l\ge26$ and $|z|\le1$, one has $0.21\le C\le0.28$. For the lower bound use that $(a/2-26^{-3/2})/(a+1/2)$ increases with $a$. The linear term therefore costs at most $0.224|x-y|$.

On a gap of length $D$ with endpoint $y$, it suffices to keep the residual $\xi=W-\mu$ below
$$
 F(t)=0.21t^2-M_k t,\qquad t=|x-y|.
$$
Impose the analogous constraint from the other end. At an original root endpoint use $F(t)=2+0.21t^2$. For any nonadjacent contact the distance from $x$ is at least $12+\min(t,D-t)$. The same calculation with $E_0$ gives an upper wall relative to $\mu$ at least $2+0.21\min(t,D-t)^2$, so these restrictions suffice.

The opposite wall is at least $0.18l^2$ **below** its own chord, since $3l^2/16-\sqrt l/2\ge0.18l^2$. The polygon differs from that chord by at most $E_0l$. Thus $\xi\ge-14-\min(t,D-t)$ suffices for every lower restriction. In particular unrelated wall tests at the specified sites have strict slack.

## 3. A lower bound for one gap

Use $F(t)=h+0.21t^2-Mt$ with $(h,M)=(0,M_k)$ at a contact and $(2,0)$ at a free end. In the first two units inward from each end use the parallel strip with upper line $h-Mt$ and width 9. The opposite upper restriction is slack here since its distance is at least 10. At distance 2 integrate the residual value $-u$, $0\le u\le6$, and require $b=h-2M+u>0$.

For a contact the inward coefficient of this strip is at least
$$
 b-18e^{-9(9-b)} .
$$
Indeed use the [image derivative](cart-spine.md#evaluating-a-gap-coefficient) with duration 2 and widths 9. The terms $k=0,-1$ give the bound. Pair $k=j$ with $k=-j-1$ for $j\ge1$. Their sum is nonnegative by decrease of $x e^{-x^2/4}$ for $x\ge18$. For a free end use $1-e^{-2b}-e^{-7(9-b)}$ by two reflections and a union bound. Replace negative lower bounds by zero.

The middle has length $d=D-4\ge d_k-4$. For $t\ge2$ the upper line $U+0.65(t-2)$ lies below $F(t)$, where
$$
 U=h+0.84-2M-(M-0.19)_+^2/0.84 .
$$
Keep only $u$ with $U+u>0$. For the bridge between $-u$ and $-v$, reflection at this line bounds the crossing probability by
$$
 q(u)=\exp\left(-2(U+u)\left(0.65+\frac{\min(U,0)}{d_k-4}\right)\right).
$$
Indeed the other endpoint has clearance $U+0.65d+v$. Use the corresponding line from the other side. The two lower lines $-14-t$ from either end together cost at most $2e^{-20}<10^{-7}$ by the same argument. With $\eta=10^{-7}$ the middle survival is at least the product of the two factors $\sqrt{(1-2q-\eta)_+}$, by the arithmetic-geometric mean inequality when both are positive. Otherwise the product vanishes.

Finally the density for the two interior ordinates is
$$
 \phi_2(u)\phi_2(v)\frac{\phi_d(u-v)}{\phi_D(0)}
 \ \ge\ \prod_{x\in\{u,v\}} \left[\phi_2(x)e^{-x^2/(2(d_k-4))}\right]
$$
with both factors counted also when $u=v$. This uses $u,v\ge0$. Integrate the product of density factor, initial strip bound and middle factor separately at each end. Take the smaller of the free and touching bounds, denoted by $e_k$. Each gap contributes at least $e_k^2$.

## 4. Product and scope

In the [prefix integral](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix) use physical displacements, which are a triangular translation of the positions with unit Jacobian. Each position interval has length 0.8 and contributes 0.4 after the factor $1/2$. At fixed displacements and noises the sum of the turn weights over all addresses is one, since sibling fractions sum to one at each prefix. Write $P_j=\int_{-1}^1 z^j\phi(z)\,dz$. The lower sum is at least
$$
 \frac{3.63}{58}\,0.4P_2 e_0^4
 \prod_{k=1}^{16}(0.4P_0 e_k^2).
$$
For 16 cuts the extra factor $k=16$ only weakens the bound. Use the computed lower factors here.

[central.py](../sim/cart/spine/central.py) uses 128 subintervals per unit of $u$ or $z$. It bounds square roots with integer square roots and exponentials by $(1-x/n)^n\le e^{-x}\le(1+x/n)^{-n}$, $n=2^{22}$, rounding each squaring outwards. Every factor is rounded in the lower direction for the product. This verifies only the arithmetic of the restriction. The simultaneous cell argument and the probability estimates remain on paper. The computation demonstrates why imposing narrow independent restrictions at all high levels is impractical.
