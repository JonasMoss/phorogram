# A cut comparison on a shared window

*Paper argument, awaiting review. This is the local step in [the cancellation proof](cart-cancel.md).*

The centers of two score curves can have a large common random tilt. Paying for that tilt twice loses precision even if both curves are identical. Here we keep the exact random height of the first maximum, then bound the probability of a change by the **difference** of the two supporting slopes. The estimate applies conditional on the history before the next window is sampled.

## 1. A jump estimate uniform in the drift

Let $V$ be two-sided standard Brownian motion on the line and let $f$ have absolutely continuous derivative on compact intervals, with $-0.6\le f''\le-0.4$ almost everywhere. For the leftmost maximizer
$$
 F(t)=\arg\max_z \{V(z)+f(z)+tz\}
$$
and deterministic $a<b$ we have
$$
 \Pr(F(a)\ne F(b))\le30(b-a). \tag{1}
$$

Here are the changes to the [lattice proof for a parabola](cart-jumps.md). The map is nondecreasing by comparing the two winning values. If $d=(b-a)/0.4$, the difference $f(z-d)+a(z-d)-f(z)-bz$ is nondecreasing. Thus the maximizer for the translated objective, using the same $V(z)$, lies at or to the right of $F(b)$. By stationarity of increments its law is that of $F(a)+d$. Consequently $E(F(b)-F(a))\le d$. Existence, uniqueness at fixed tilt and uniform integrability of the approximating lattice winners follow as in the parabolic case. Indeed at distance $r$ from the deterministic maximizing point the deterministic loss is at least $0.2r^2$, while the nearest lattice point to that maximizing point loses at most $0.3\delta^2$ for mesh $\delta$.

Count jumps of size $l=k\delta\le1/4$ on the lattice $\delta\mathbb Z$, $\delta=1/N$. For a tie between $x$ and $x+l$, the critical tilt has density bounded by $\sqrt l/\sqrt{2\pi}$, since it is minus the chord slope of $V+f$. The centered bridge between the tied points must stay below zero at the interior lattice sites by convexity of $-f$. Its conditional probability is at most $1/k$ by cyclic exchangeability.

At the critical tilt $t$ let $m$ maximize $f(z)+tz$ and put $y=x+l/2-m$. For $y\ge0$ the derivative at the left contact is at most $-0.4 y+0.6l/2$, and the negative derivative at the right contact is at most $0.6(y+l/2)$. Over the next unit of distance outward, the bound on curvature adds at most $0.3$ to the outward supporting slopes for $V$. For $y<0$ interchange sides. Therefore the two exterior walk probabilities are bounded by
$$
 p_N((0.375-0.4|y|)\sqrt\delta)\,
 p_N((0.375+0.6|y|)\sqrt\delta)
$$
in the [walk notation](cart-jumps.md#1-a-walk-surviving-on-one-side). The exterior increments are independent of the gap and its bridge. By the same translated Riemann sums as in that proof, the upper limit of the sum of these products over $x$ is at most
$$
 2\int_0^\infty
 (1+(0.75-0.8z)_+)(1.75+1.2z)e^{-(0.4z-0.375)_+^2/2}\,dz<44 .
$$
Indeed split at $c=0.375/0.4$. The upper bound
$2[1.75c(1.75+1.2c)+(1.75+1.2c)\sqrt{\pi/2}/0.4+1.2/0.4^2]$
suffices. The extra terms at finite mesh are bounded by a polynomial times the same Gaussian tail and tend to zero uniformly on compacts.

Multiply by the density and bridge bounds and integrate over $t$. Since $\sum_{k\le1/(4\delta)}\sqrt{k\delta}/k\le1$, the expected short-jump count has upper limit at most $44(b-a)/\sqrt{2\pi}$. The probability of a longer jump is bounded in the limit by $4d$, using the mean displacement above. Lattice winners converge at both endpoints, so Fatou gives (1) since $44/\sqrt{2\pi}+10<30$.

## 2. Coordinates and hypotheses

Use $h=\log_2 R\ge24$, $u=h^{1/3}$, $r=8u$, $w=2r$ and nominal length $s\ge128r$. Denote the two incoming lengths by $l_i$, with $|l_i-s|\le2r$. In experiment 1 the window coordinate $z\in[-w,w]$ measures displacement from the midpoint. In experiment 2 the displacement is $z+e$ with $|e|\le r$. Write
$$
 x_1=z,\quad x_2=z+e,\quad p_i=1/2+x_i/l_i,\quad
 v_i=\sqrt{1-4x_i^2/l_i^2},\qquad
 S_i=(l_i^2/8)v_i+B_i/v_i.
$$
Here $B_i$ is the Brownian chord residual and $T_i$ the whole incoming increment. We use the following bounds on the event to be estimated, with $H_i=\max S_i$ over the window.
$$
 |T_i|\le4\sqrt{hs},\quad |B_i|\le8\sqrt{hs},\quad
 |H_i-l_i^2/8|\le10\sqrt{h l_i}.
$$
The scores are positive under these bounds. The two window increments agree, and the differences between the corresponding left and right exterior increments have sum of absolute values at most $E$. Thus $|T_1-T_2|\le E$. Both $E$ and $d=|l_1-l_2|$ are known or bounded before the draws. No probability of success is conditioned upon here.

Multiplying $S_i\le H_i$ by $v_i$ replaces both scores by the **same** rough path plus smooth functions whose derivatives are
$$
 G_i'=-T_i/l_i-x_i+k_i x_i/v_i,\qquad k_i=4H_i/l_i^2 .
$$
We claim
$$
 |G_1'-G_2'|\le
 \eta=2|e|+2E/s+8\sqrt h\,d/s^{3/2}+2r^2d/s^2 . \tag{2}
$$

For detail, $v_i\ge0.995$, $0.498\le k_i\le0.502$, $l_i\ge0.98s$ and $\sqrt h/s^{3/2}\le1/32768$. Put $P=1.03|e|/s+2.1rd/s^2$. Then $|p_1-p_2|\le P$, $|v_1-v_2|\le0.1P$ by differentiation, and $|B_1-B_2|\le E+4\sqrt{hs}P$ by subtracting the chords. Compare the two maxima in the form
$$
 k_i=\max_z\{v_i/2+4B_i/(l_i^2v_i)\}.
$$
Here $j=s^2/(l^2v)\le1.06$ and $|j_1-j_2|\le2.3d/s+0.11P$. The uniform difference is at most $0.06P+5E/s^2+80\sqrt h\,d/s^{5/2}$, using $|l_1^{-2}-l_2^{-2}|\le2.2d/s^3$. Thus
$$
 |k_1/v_1-k_2/v_2|
 \le0.13P+6E/s^2+90\sqrt h\,d/s^{5/2}.
$$
The chord slopes differ by at most $1.03E/s+4.2\sqrt h\,d/s^{3/2}$. Add $|e|$ for the change of coordinate and multiply the last ratio bound by $|x_1|\le2r$. Using $128r\le s$ gives (2). In particular there is no additive error when the inputs agree.

## 3. Integrating over the height

In experiment 1 the unexamined gap has length $g$, total increment $D$, and leaves exterior gap lengths $a,b$ on the two sides of the centered window. Assume $a,b\ge0.44s$, $0.93s\le g\le1.02s$, and $|D|\le4\sqrt{hs}$. Use the exact conditional bridge law from [the exposure procedure](cart-recovery.md#2-expose-only-what-the-next-search-uses). Write
$$
 B_1(z)=Y+\beta z+V(z),\qquad
 \beta=D/g-T_1/l_1,\qquad |\beta|\le 9\sqrt{h/s}.
$$
Here $Y$ is the residual at zero, $V$ the increments around zero after subtracting the gap slope. Under a reference measure $V$ is standard two-sided Brownian motion on the window. Under the actual conditional law the joint density with respect to $dY$ and this reference measure is
$$
 \frac{\phi_a(Y-\mu+V(-w))\ \phi_b(Y-\mu+V(w))}{\phi_g(0)}, \tag{3}
$$
where $\mu$ is the conditional mean of $Y$ and $\phi_t$ is the centered normal density of variance $t$. Indeed, subtract the straight line between gap ends. The two outer pieces must connect the values in the window to zero, and the denominator conditions the whole path to return to zero. This is the usual bridge density, also obtained by multiplying the finite-dimensional increment densities.

For fixed $V$ change variable from $Y$ to $H=H_1$ by the inverse
$$
 Y=H-l_1^2/8-\max_{|z|\le w}\{V(z)+f_H(z)\},\qquad
 f_H(z)=\beta z-z^2/2+H(1-v_1(z)).
$$
The inverse is a minimum of affine functions of $H$ of slopes in $[0.995,1]$. Use the minimizing constraint at each of two heights to bound the secant slope between 0.995 and 1. Thus $Y$ is a strictly increasing bijection with Lipschitz constant one. In particular for each fixed rough path and measurable $F\ge0$,
$$
 p(y)\le F(H(y))\quad\Longrightarrow\quad
 \int p(y)\,dy\le\int F(x)\,dx
$$
for nonnegative measurable $p$. Indeed the preimage under $H$ of a Borel set $A$ equals $Y(A)$ and has Lebesgue measure at most that of $A$. This avoids differentiating through a change of winner.

The first maximizer is the maximizer of $V+f_H$. For heights under consideration,
$$
 f_H''=-1+k_1/v_1^3\in[-0.6,-0.4].
$$
Extend $f_H$ beyond the window with matching first derivatives and second derivative $-1/2$.

On the event in question also require $\sup_{|z|\le w}|V(z)|\le18u^2$. Since $|\beta|\le9u/32$, the maximum subtracted in the inverse lies between zero and $19u^2$ by strong concavity and comparison with zero. Complete the square in (3). Its exponent is at most
$$
 -\frac{(Y-\mu+\bar V)^2}{2ab/(a+b)},\qquad
 \bar V=\frac{bV(-w)+aV(w)}{a+b}.
$$
At fixed $H$ the expression being squared is $H-l_1^2/8-\mu$ plus a term in $[-37u^2,18u^2]$. Thus a deterministic density envelope in $H$ is obtained by taking the supremum of the Gaussian over this interval of shifts. Its integral, including the prefactor and using the integral comparison, is at most
$$
 A_s=\ 1.1+55u^2/\sqrt s ,
$$
since $\sqrt{g/(a+b)}\le1.1$ and $\sqrt{g/(2\pi ab)}\le1/\sqrt s$. This step permits a uniform jump bound for fixed curvature without assuming that the random height is independent of the maximizing path.

## 4. The paired cut bound

On the event of common increments, all the stated bounds, and different winners, the winning points of $V+f_H\pm t z$ must differ or one must fall outside the window, for any $t>\eta$. Indeed if both agree inside, strict slope comparison using (2) forces both original winners there. The additive change from using the gap slope in $V$ is common and cancels in the derivative difference.

For $t\le1$, $|z|\ge w$ we have $f_H(z)\pm tz\le-z^2/8$, since $|\beta|+1\le9u/32+1$ and $w=16u$. Extend $V$ by independent increments under the reference measure. Comparing to zero on dyadic annuli and using reflection bounds the two escape probabilities together by $16\exp(-w^3/256)$. Apply (1) for fixed $H$, integrate the envelope above and let $t\downarrow\eta$. When $\eta\ge1$ the following bound is already trivial.

**Conditional on the incoming states and choice of turn**, the probability of a cut mismatch together with common window increments and all the stated bounds is at most
$$
 \boxed{\displaystyle A_s\left(60\eta+16e^{-w^3/256}\right).} \tag{4}
$$
Only experiment 1's marginal was used to bound this joint event. Conditioning that marginal on a successful coupling of the increments would be unjustified.

[CartWindow.lean](../lean/HaarRisk/CartWindow.lean) checks the height algebra, comparison of maxima, propagation of errors through the normalized scores and slopes, and the final deterministic secant comparison. Given the affine constraints and attainment, it also proves the inverse height map is a strictly increasing Lipschitz bijection. The theorem `height_integral` proves the nonnegative integral comparison from the contraction and inverse identities. The Brownian bridge density, envelope estimate and jump bound remain on paper.
