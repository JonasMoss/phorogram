# What a distant CART winner must pay

*Computer-assisted paper argument in the Brownian model, awaiting review. The strict risk comparison remains open.*

The [joint extrema bound](cart-wedge.md) prices every signed split using the worst pair of child lengths. We can improve this even with **arbitrary inherited upper tests**. A winner far from the midpoint either carries a substantial payment or requires a rare Brownian crossing. Conditioning on the midpoint makes that crossing an increasing event. At a specified terminal state there is a second improvement from a Gaussian shift.

| Lower bound in units of $L=2\sqrt[3]6$ | With the midpoint calculation |
|---|---:|
| Eight-cut mean, every contact state with $32<s\le96$ | 0.4747 |
| Eight-cut mean, every state at $s=33$ | 0.6349 |
| Full pruning excluding common noise, $LC_0(R)$ for $R\ge24$ | 0.7730 |
| Same, $R\ge96$ | 0.7850 |
| Full pruning including common noise, $LC(R)$ for every $R>0$ | 0.7919 |

Here $C(R)$ is [expected cost per length](cart-long.md#1-statement-and-consequence-for-equal-bins) and $C_0(R)=C(R)-1/R$. Both have the same asymptotic lower bound of 0.7919. The sufficient eight-cut target is **3.001**.

## 1. A distant split with little noise

Use the [signed tree](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees) and the [partial payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) $q$ without compensation at lengths $l\ge7$. Thus for $r^2\le A^2/6$, $A=l^{3/2}/4$, failure $q<r^2$ forces the signed winner's noise to satisfy $|Z_*|<r$. Ties have zero probability.

Write $y=2|p-1/2|$, $h=\sqrt{1-y^2}$ and $Z_0=Z(1/2)$. On either side of the midpoint set
$$
 u=\frac{2y}{1-y},\qquad H=\sqrt{1+u},\qquad B(u)=H Z(p)-Z_0 .
$$
On a free bridge the two processes $B$ are independent standard Brownian motions up to time 2, independent of $Z_0$. Indeed the correlation of standardized bridge values at $p\le p'$ is $\sqrt{p(1-p')/(p'(1-p))}$. Substitution gives covariance $\min(u,v)$ on each side and zero cross covariances.

The signed winner satisfies $Z_*-Z_0\ge A(1-h)$. If $y\ge d>0$ there and $|Z_*|\le r$, its residual satisfies
$$
 B(u)\ge A(1-h)-r(H-1)
 \ge u\left(\frac{A d(1-d)}4-\frac r{H_d+1}\right)=u\,a_d,
 \qquad H_d=\sqrt{1+u_d},\quad u_d=\frac{2d}{1-d}.
$$
Here $1-h\ge y^2/2=u\,y(1-y)/4$, and $y(1-y)$ is increasing up to $1/2$. We obtain
$$
 \Pr(y_*\ge d,\ q<r^2)\le
 t(d,r)=\min(1,4\overline\Phi(a_d\sqrt{u_d})) \tag{1}
$$
when $a_d>0$, and use 1 otherwise. On a free bridge, $B(u)/u$ has the covariance of Brownian motion at time $1/u$. Enlarge its time range to $[0,1/u_d]$, apply reflection and sum over the two sides.

**Selection matters.** The event of a distant winner alone need not be increasing. Instead fix the midpoint and test for a crossing of the displayed linear boundary somewhere on either side. This event is increasing in the remaining path. The [bridge association argument](cart-signed.md#2-an-upper-restriction-and-an-increasing-event) on the two pinned pieces bounds its probability under any upper tests by its unrestricted probability at that midpoint.

For a random address use the [exterior construction](cart-signed.md#3-why-this-applies-at-a-selected-node). After reconstruction also expose the midpoint, which is determined as a time by the exterior. The unrestricted comparison now uses the core pins **and** the observed midpoint. Multiply by the conditional probability of passing the omitted tests before summing over cores. On the realized address, as the core expands, its two outer chord residuals tend to zero. Couple the two free pinned pieces by rescaling unit bridges. The residual paths on the search interval converge uniformly, including at the fixed midpoint. The crossing test is closed, so the limiting upper probability is at most the free bound above, independent of the realized midpoint value. Bounded reverse Fatou suffices. This proves (1) in the integrated sense on each length cell. The same lifting of contact walls as in the signed argument transfers the bounds to the terminal law.

## 2. A smaller interval for the noise test

Write $C_d(r)$ for the free probability that $Z(p)\le-r$ everywhere on $y\le d$. Then
$$
 \Pr(q\ge r^2)\ \ge\ \frac{C_d(r)}{\Phi(r)}-t(d,r). \tag{2}
$$
Indeed $q<r^2$ implies $Z_0\le Z_*<r$. If the central low event holds, only a distant winner can fail. For the other failures clip at $Z_0\le r$ and use the increasing complement of the central low event. Its clipped probability is $1-C_d(r)/\Phi(r)$. For this comparison use only the exterior **before** exposing the midpoint. The test on $Z$ has a null boundary under the free bridge since conditional on both residual motions the midpoint has a continuous density and moves every ordinate strictly upwards. Use the same core limit as for the [strip ratios](cart-signed.md#3-why-this-applies-at-a-selected-node).

For $d=1/2$ omit the distant term and use $F(-r)$ from the strip table as a lower bound for $C_d(r)$, since $Z=Y/h$. For smaller $d$, conditioning on $Z_0=-z$ and imposing the constant ceiling $z-rH_d$ on both residual motions gives
$$
 C_d(r)\ \ge\ \int_{rH_d}^\infty \phi(z)
   \left[2\Phi\left((z-rH_d)/\sqrt{u_d}\right)-1\right]^2 dz.
$$
The square is from the two independent sides. Use the best of (2), the whole-window bound and the previous strip bound at each layer.

## 3. Paying for the two children

For each length cell let $b(d)$ be the minimum of the sum of the two child table values for $y\le d$, rounding the allowed child range outwards. Let $b=b(1/2)$ and choose $0\le k\le r^2\le A^2/6$. Take the usual integral of the noise layers only up to $k$. The rest can improve the floor for the children. In decreasing order $d=1/2,31/64,\ldots,1/64$ put
$$
 e(d)=\min(b(d)-b, r^2-k).
$$
Credit each consecutive increase $e(d)-e(d+1/64)$ with probability at least $1-t(d,r)$. In fact if $q\ge r^2$, $q-\min(q,k)$ pays **all** increases. Otherwise credit only increases with $y_*\le d$, which telescope to at most the actual child table sum minus $b$. This is a pointwise allocation. It needs no independence between location and noise.

As in the [signed recursion](cart-signed.md#4-summing-the-charges), differences of actual child costs from their table values transfer unweighted. In particular we never restrict a child's error to the event that the parent passed a test. This allows the same method at every large address. Below 7 keep the joint extrema calculation unchanged.

For full pruning use the table up to 96. All nodes above 96 have an expected payment of at least $\delta=0.181$ in the same integrated sense. For this use (1) and (2) at length 96, omit the length-dependent strip ratio, and note that $a_d$ only increases with length. The table gives
$$
 L\,\frac{\mathrm{value}(l)+\delta}{l}\ge0.7919,\qquad 24\le l\le96 .
$$
Above 96 use the linear lower value $0.7919\,l/L-\delta$. Both children are at least 24 and the extra copy of $\delta$ is paid by the parent. Summing the errors gives $LC_0(R)\ge0.7919-L\delta/R$ for $R\ge24$. This exceeds 0.785 for $R\ge96$ since $L<3.64$. The unshifted table bound 0.7730 for $R\ge24$ also extends directly, dropping payments above 96.

For the original cost the common term $(W(R)-W(0))^2/R$ has expectation one and occurs in every pruning. Restoring it gives
$$
 LC(R)\ge0.7919+(1-\delta)L/R>0.7919\qquad(R\ge24).
$$
In fact $LC(R)>0.7919$ for **every** $R>0$. For $1.75\le R\le24$ use the [previous bound](cart-wedge.md) $LC_0(R)\ge0.7508$ and add at least $3.63/24$. Below 1.75 the common term alone suffices. This last improvement at finite lengths disappears asymptotically.

## 4. Keeping an actual pair of endpoint constraints at length 33

There is a separate way to integrate the **root** payment for a class of [contact states](cart-contact.md#1-state-and-score). Put the latest cut at the left. At $s=33$ its reach is strictly below 1. Suppose the right wall is absent, ends by 3, or satisfies
$$
                 U(t)\ge 0.90t+0.245t^2
$$
on its remaining active portion $t\ge3$, in inward coordinates. No lower bound on the left wall or the first 3 units of the right wall is needed.

In particular this covers [pilot states 9 and 12](../sim/cart/gate/pilot.cpp) at 33, including the state with the lowest recorded coarse mean. The last parent has length 98, displacement 16 and zero reach. The older parent has length 200 and displacement 2. Its inward slope parameter is
$$
 \beta'=\pm\left(\frac{\sqrt{50-4/200}}{98}
                     -\frac{\sqrt{98/4-256/98}}{33}\right)\ge-0.08 .
$$
For $0\le t\le14$ the older radius lies between 6.97 and 7.08. Hence the factor multiplying $t(t+4)$ in the wall is at least $(6.97/2-1/200)/(2\cdot7.08)>0.245$, as required.

Lift the walls by $\epsilon>0$ and first impose just their restrictions in the endpoint strips of widths $g$ and 3, where $g=1$ or $g=0$ for zero left reach. For a standard duration-$s$ bridge $W$ let $f(t)=\sqrt{t(s-t)/s}$ on the middle half, zero in the strips and linear on the two intervening segments. Its energy is
$$
 E=\int_0^s (f')^2
  =(\log 3-1)/2 + \frac{3s}{4(s-4g)}+\frac{3s}{4(s-12)}.
$$
Write $W(t)=B(t)-t B(s)/s$ for Brownian motion $B$. Then $X=\int f'\,dB/E$ is centered normal of variance $1/E$ and independent of $W-fX$, by covariance. Conditioning on the strip tests leaves this independence and the distribution of $X$ intact. On the whole search interval adding $fX$ adds exactly $X$ to every standardized noise and contrast. Thus the **signed location is unchanged**, including the tie convention. Its squared noise is $(c+X)^2$ for a residual-dependent $c$.

Take $v=0.45$ for $g=1$ or $v=0.50$ for $g=0$. Then $Ev\le1$ by $\log 3<1.1$. At this length $9v<A^2/6$, so the partial payment truncated to $9v$ dominates the squared signed noise truncated to $9v$. A centered interval has greatest Gaussian mass among translates of the same length. Integrating the tails and using the variance lower bound gives a conditional expectation of at least
$$
 v\,E[\min(N^2,9)]
 =v(1-6\phi(3)+16\overline\Phi(3))\ge0.9946v
$$
for standard normal $N$. Use $\overline\Phi(3)\ge3\phi(3)/10$ by integration by parts and $\phi(3)<0.0045$.

The remaining wall failure is increasing, so its probability given the strip tests is no larger than its free probability. In inward coordinates $W(t)/t$ has Brownian covariance at time $1/t-1/s$. By reflection this probability is at most $2\overline\Phi(x)$ with $x=1.635\sqrt{99/30}$. Since $x>2.96$ and $x^2>8.8$, it is below $0.8/(2.96\cdot80)<0.0034$ by Mills' bound. The positive exponential series through degree 14 gives $e^{4.4}>80$, $e^{4.5}>90$ and $e^{1.1}>3$.

Subtract at most $9v\cdot0.0034$ and use that the remaining survival probability is at most one. The full conditional lower payment is at least $0.964v$, uniformly in the lift. Pass to the contact limit. Use this **in place of** the root integral in Section 3 with $k=9v$ and $r=9/4$. The child bonus still uses (1) under all the tests. All lower levels use the ordinary midpoint calculation.

This yields **0.6749** throughout the stated length-33 class and **0.6802** with zero left reach, including states 9 and 12. The zero-reach cases by themselves would say little about an average over continuously distributed cuts. The positive-reach estimate covers a family of neighboring states as well.

## 5. Reproduction and scope

Run from the repository root

```sh
python3 -B oracle/sim/cart/gate/midpoint.py
lake build HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

[The script](../sim/cart/gate/midpoint.py) recomputes the small-length table. It uses the [strip arithmetic](../sim/cart/gate/README.md#strip-arithmetic) and the same integer cost units and length cells as [the signed calculation](cart-signed.md#4-summing-the-charges). For $l\ge7$ round the length down to whole units in (1), use $d$ in steps of $1/64$ and integrate in radii $j/64$ through $7/4$. For the child bonus try $(\sqrt{k},r)$ equal to $(1,1.5),(1,2),(1.75,2),(1.75,3)$ when $r^2\le A^2/6$. Always allow zero bonus. For $y\le d$ the shorter child cell is at least $\lfloor i(1-d)/2\rfloor$ when the parent is in cell $i$.

The exponential table underestimates $e^{-x^2/2}$ by at most $2/P$, $P=10^7$. For upper tails round $x$ down and use $4\overline\Phi(x)\le1.6e^{-x^2/2}/x$, allowing $1/P$ from $x=6$ onward. For lower normal integrals take the multiplier 0.3989, step $1/128$, right endpoints and stop at 6. Subtract a lower tail from one for the upper bound on $\Phi(r)$. In the integral of Section 2 use the right endpoint for the density, the left for the increasing squared factor and round $rH_d$ up. All credited quantities round down.

The unshifted full minimum from 24 is 773007 millionths at cell 4899. Adding the offset gives 791960 at cell 11807. At eight levels the minimum is 474757 at cell 18431. Cell $33\cdot192$ gives 634929, or 674990 and 680291 for the two Gaussian calculations. Its unadjusted seven-level child subtotal alone gives 616573.

[CartMidpoint.lean](../lean/HaarRisk/CartMidpoint.lean) proves the crossing inequality, the layer and reserve algebra, the linear recursion step and long-root arithmetic. It also checks shift invariance of comparisons, the energy inequalities given the logarithm bound, and the truncated moment arithmetic given the Gaussian estimates. The bridge laws, selection and limiting arguments, and integer computation remain outside Lean.
