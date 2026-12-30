# A finite test for the starting octave of CART

*Paper argument by an AI agent, awaiting review. The numerical hypotheses below have not been verified.*

The [long-root reduction](cart-long.md#6-what-would-certify-the-sign) asks for a lower bound valid throughout an octave, along with an upper bound on the total downward correction from all later doublings. Here is one way to do the first part with finitely many expectations. Two grids play different roles. A **signal grid** covers all physical lengths. At a fixed signal, a **path grid** can give a one-sided bound even when CART searches the continuum.

A [second finite test](#a-finite-test-with-arbitrary-incoming-laws) prices all upper histories in a bounded length range and requires no subsequent tail budget.

## 1. A concrete target

Put $L=2\sqrt[3]6$, $x=R/L$ and $\theta=2x^{3/2}$. Thus $x(\theta)=(\theta/2)^{2/3}$. Let $K_\theta$ denote the optimal total cost **excluding** root noise on length $R$, and define
$$
 F_M(\theta)=1+E_\theta\min(M,K_\theta),\qquad
 L C(R)=\frac{1+E_\theta K_\theta}{x(\theta)}.
$$
The expectation uses the data distribution at signal $\theta$.

**Sufficient finite test.** Fix $b\ge32$, take $M=8b$ and grid the interval $[2b^{3/2},2(2b)^{3/2}]$ including both endpoints with gaps at most $1/4$. If at each grid point
$$
 F_M(\theta_i)\ge 3.20\,x(\theta_i), \tag{1}
$$
then $LC(Lx)>3.15$ for **every** $x\in[b,2b]$. At $b=32$ one can take 2,648 equal subintervals, hence 2,649 expectations. At $b=128$ one can take 21,183 subintervals. These choices are examples. The interpolation below works with other caps, grids, targets and positive lengths.

For instance, a further uniform bound on total downward corrections of at most $0.14$ in units per $L$ would then leave at least $3.01$. Neither (1) nor such a bound on corrections follows from the [simulations](../sim/cart/README.md#one-root-across-a-doubling-of-length).

## 2. Fix the data while varying the truth

Work on $[0,1]$ with $g(t)=\sqrt{12}(1/2-t)$, of mean zero and squared integral one. After removing a linear term in the cumulative data and scaling by $\sqrt R$, the observations are
$$
 X(t)=W(t)+\theta\int_0^t g(v)\,dv.
$$
Indeed $\theta=R^{3/2}/\sqrt{12}$, and the deterministic chord residual on a unit-coordinate interval of width $l$ is $R^{3/2}l^2p(1-p)/2$. The CART score is the absolute chord residual of **$X$** divided by $\sqrt{lp(1-p)}$. Thus for a fixed observed path every cut at every depth is fixed as $\theta$ varies, including tie choices.

For a finite pruning $\pi$ define the step function $A_\pi X$ by $\Delta_J X/|J|$ on each leaf $J$, and $A_\pi^0 X=A_\pi X-X(1)$. Its cost excluding root noise is
$$
 f_\pi(\theta)=\|A_\pi^0 X-\theta g\|_{L^2[0,1]}^2 .
$$
Indeed the two orthogonal parts before subtracting the constant are the empirical noise in the leaf means and the approximation error for $\theta g$. The latter has squared norm $\theta^2\sum |J|^3=R^3\sum |J|^3/12$. Removing the constant deletes exactly $W(1)^2$. Hence $K_\theta(X)=\inf_\pi f_\pi(\theta)$, with the same countable family of shapes for all $\theta$. Each quadratic has $f_\pi''=2$ and $|f_\pi'|\le2\sqrt{f_\pi}$.

## 3. Interpolating a lower bound despite changes of optimal pruning

Write $\phi$ for the standard normal density. Take $Z=\int g\,dX$, so $Z\sim N(\theta,1)$. The residual $X(t)-Z\int_0^t g$ is independent of $Z$ and has law independent of $\theta$ by Gaussian projection. With this residual and $Z=z$ fixed, the full data path is fixed. Put $\lambda(\theta)=\phi(z-\theta)$.

On any piece where $f_\pi\le M$ the second derivative of $\lambda f_\pi$ is at most
$$
 H_z(\theta)=\lambda(\theta)
 \left(2+4\sqrt M\,|z-\theta|+M((z-\theta)^2-1)_+\right).
$$
Use $\lambda'=(z-\theta)\lambda$ and $\lambda''=((z-\theta)^2-1)\lambda$. The same upper bound holds for $\lambda M$. At a switch of the minimum between $f_\pi$ and $M$ the slope of the product with $\lambda$ jumps down or agrees. Subtract from $\lambda\min(M,f_\pi)$ any second antiderivative of $H_z$. This gives a concave function. Taking the infimum over all finite prunings preserves concavity since the subtracted function is common to all of them.

Integrate over the residual law and $dz$, choosing the second antiderivative with zero initial value and derivative at the left endpoint of the grid cell. All terms are integrable on a compact parameter interval by the cap and Tonelli. In fact
$$
 \int H_z(\theta)\,dz
 = 2+4\sqrt{2M/\pi}+2\phi(1)M
 \le 2+4\sqrt M+M/2=:A_M
$$
by integration by parts. Thus $F_M(\theta)-A_M\theta^2/2$ is concave. For a cell $[u,v]$, $t=(\theta-u)/(v-u)$, this gives the lower interpolation
$$
 F_M(\theta)\ge(1-t)F_M(u)+t F_M(v)
                 - A_M t(1-t)(v-u)^2/2. \tag{2}
$$
No continuity of the winning pruning in the data is required.

On the specified octave $|x''(\theta)|=2x(\theta)/(9\theta^2)\le1/(18 b^2)$. Apply (2) with the extra curvature allowance for subtracting $3.20x$. Under (1) this yields
$$
 LC(Lx)\ \ge\ \frac{F_M(\theta)}{x(\theta)}
 \ \ge\ 3.20-\frac{A_{8b}+3.20/(18b^2)}{128b}>3.15.
$$
The last error decreases in $b$ and at 32 it is below $0.04737$.

## 4. One-sided path approximation at each grid point

Here is a convergent lower approximation to each expectation in (1). This gives a finite integration problem in principle. Its dimension and the cost of optimizing over possible cuts may be large.

Fix $\theta$, a depth $d$ and a uniform grid of $m$ intervals for $W$. Let $w$ be its linear interpolant, or the interpolant of representative values in boxes covering the grid values with coordinate error at most $\rho$. Keep the deterministic drift exact. On the event that every conditional bridge stays within $a$ of its chord we have $\|W-w\|_\infty\le e=a+\rho$. Conditionally on the grid, the failure probability is at most $2m\exp(-2ma^2)$ by the two-sided union bound for a Brownian bridge. Use a box containing only paths starting at zero, with the interpolant also fixed at zero there.

For a candidate interval $I$ of unit-coordinate width $l$ and fraction $p$ put
$$
 z_w(p)=\frac{B_I^w(p)}{\sqrt{lp(1-p)}},\qquad
 d_w(p)=\left|z_w(p)+\sqrt3\,\theta l^{3/2}\sqrt{p(1-p)}\right|,\qquad
 \eta_l=\frac{8e}{\sqrt{3l}} .
$$
Here $B_I^w(p)$ is the chord residual of $w$ at fraction $p$. The two endpoints together contribute at most $e$ to the chord error, so the true noise and absolute score differ from these expressions by at most $\eta_l$. Every true CART cut lies in the closed set
$$
 S_I=\{p\in[1/4,3/4]: d_w(p)\ge\max_{q\in[1/4,3/4]}d_w(q)-2\eta_l\}.
$$
Define $U_0(I)=0$ and recursively
$$
 U_{j+1}(I)=\min\left\{\theta^2 l^3,\
 \inf_{p\in S_I}
 \left[(|z_w(p)|-\eta_l)_+^2+U_j(I_{\rm left}(p))+U_j(I_{\rm right}(p))\right]\right\}.
$$
At the true cut, the first term of the sum bounds its squared split noise from below and the children obey the same band. Induction and [the pruning inequality](cart-blocks.md#the-recursive-problem) give $U_d([0,1])\le K_\theta$ on the event. Thus a valid lower estimate is
$$
 1+(1-2m \exp(-2ma^2))_+
 \sum_{\rm boxes}\Pr(\text{grid in box})\min(M,U_d([0,1])) . \tag{3}
$$
Use disjoint boxes and the representative for each box. Omitted boxes cost zero in the sum. The candidate sets may be enlarged when doing rigorous interval computations. For algebraic inputs, including representative grid values and band parameters, the infimum involves only finitely many real polynomial inequalities after introducing square roots. One can test a proposed rational lower bound by real quantifier elimination, without claiming this would be fast. Gaussian box masses can be bounded by integrating the product of increment densities over the boxes.

### Why the lower approximation converges

For fixed depth, almost surely every actual winner is unique, including at selected nodes. Here are details for this use of uniqueness. Induct on the depth and fix an address with unique ancestral winners. If it has a tie, choose a rational open interval around one winner whose closure lies inside the node and excludes a second winner. Take the symmetric piecewise linear tent of height one on that interval, zero at its ends, strictly positive inside, and choose its sign to raise the absolute score at the first winner. This is a countable family of Cameron–Martin directions. Each perturbation leaves the path values at all ancestor endpoints and winners, and at both node endpoints, unchanged. For sufficiently small perturbations the ancestor decisions stay unchanged because on the compact bump support intersected with each search window their unperturbed scores have a strict gap. Empty intersections impose no condition.

For a fixed bump decompose the Brownian path into the Gaussian coefficient along it and the independent residual. For any coefficient giving the stipulated tie, throughout some neighborhood all ancestors stay fixed. The maximum outside the bump is constant there, and for every slightly larger coefficient the first winner's absolute score strictly exceeds that constant. Hence the coefficients giving such a tie with that bump and sign are isolated on the right. They form a countable set, since the right-hand empty intervals can be chosen disjoint. The conditional Gaussian coefficient hits it with probability zero. The countable union proves the assertion.

Now take $m\to\infty$, for example $a=m^{-1/4}$, $\rho\to0$ and boxes covering grid values up to a growing cutoff. The representatives converge uniformly to the path almost surely and the band radius tends to zero. At fixed depth all widths are bounded below by $4^{-d}$. Compactness of the cut fractions and uniqueness imply that every sequence of allowed cut trees tends to the true depth-$d$ tree. Indeed each subsequential limit must maximize the true score at each node, starting from the root. Therefore $U_d$ tends to the exact depth-$d$ free-refinement value. Bounded convergence applies after clipping. Finally the gap to the full pruning infimum is at most $(7/16)^d\theta^2$ by the depth bound. Taking $d$ large and then the path grid fine gives arbitrarily close lower bounds in (3).

The [alignment comparison](cart-align.md#1-bounds) gives a 0.036 tail budget at $b=2^{26}/L$, since the physical length is $R=Lb$. Thus (1) there would give a lower bound of 3.114 at every subsequent length. For the smaller examples one still needs a usable tail budget. The integrations remain open at all these scales.

## Lean scope

[CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks inclusion of the true cut from a uniform score error, the split noise floor and the recursive lower bound given the comparison at the true cut. It also checks the numerical curvature budget and the cell inequality given the endpoint bounds and interpolation inequality for the difference. The Gaussian calculation, construction of the bands and convergence argument are on paper. The numerical integrations remain to be done. Use the [CART build and axiom check](cart-long.md#lean-scope).

## A finite test with arbitrary incoming laws

**Paper.** There is a finite deterministic test for [the uniform interval criterion](cart-barrier.md#a-bounded-length-range-is-enough). A pass needs **no tail budget** for later doublings. The test includes all earlier upper restrictions, even contacts of zero ordinary probability. It is much larger than the fresh calculation above. The proof has not had independent AI review. No human has read this.

Use $x=R/L$, $\theta=2x^{3/2}$ as in §1, with $b\le x\le4b$. For a fixed raw cap $M$, put
$$
           V_M(\theta)=\inf_U E_U\min(K_\theta,M).
$$
Here $K_\theta$ is the full actual residual cost as in §2. The infimum uses the [upper tests](cart-walls.md#the-measure-at-the-winning-cut), allowing individual interior point tests too. The sufficiency test asks for $V_M(\theta)/x>3$ with a uniform margin. Below we give numerical allowances, then prove that the tests with variable parameters are also necessary for a strict gap under the [fixed-root estimates](cart-barrier.md#full-pruning-under-arbitrary-incoming-upper-tests).

### A signal grid for all incoming laws

The function
$$
                V_M(\theta)-(2+4\sqrt M+M)\theta^2/2             \tag{4}
$$
is concave. To prove this, keep the upper tests fixed in **data coordinates** $X$ of §2. Subtracting the signal from the tests leaves the same family for the infimum, since its shift is smooth and vanishes at the ends. It suffices to use positive-probability tests. Contact laws at fixed $\theta$ are limits by positive gaps and chord removal, with convergence of the bounded expected cost. Indeed a fixed depth only uses a compact interior and the root pins. The uniqueness argument of §4 applies there by absolute continuity on the interior, also at contacts by [interior domination](cart-barrier.md#testing-a-whole-window). Then take the uniform depth limit.

For fixed data tests the normalized density relative to the law at zero is an exponential tilt by $\theta Z$, restricted and renormalized, with $Z$ as in §3. The first two derivatives of the normalized density are the density times
$$
           Z-E Z,\qquad (Z-E Z)^2-\operatorname{Var}(Z)
$$
respectively at the current signal under the restricted law. The variance is at most one by log concavity of the Gaussian passage probability as a function of $\theta$ (equivalently (10) of [the bridge comparison](cart-barrier.md#from-the-grid-to-continuous-cart)). With the cap and $f_\pi$ of §2 the upper second derivative therefore integrates to at most $2+4\sqrt M+M$. Use the centered square alone as the upper bound on the last multiplier. The common majorant before integration is the restricted density times $2+4\sqrt M|Z-E Z|+M(Z-E Z)^2$, integrable on compact signal ranges for each fixed test. Subtract a common second antiderivative before taking the infimum over prunings as in §3. After integration and subtraction of the displayed quadratic, take the infimum over tests. This gives (4).

**Example of a sufficient test.** Take $b\ge32$, $M=16b$, and a signal grid covering $[2b^{3/2},16b^{3/2}]$ including both endpoints, with gaps at most $1/8$. At each grid point it suffices to certify a clipped raw expectation of at least $3.10x$ for every **rounded** test below, with
$$
                     a\le1/(64b),\qquad e\le1/500.
$$
The signal values need not use the same rounded families. By (5)–(8) below the loss is at most $0.032b+1/8$. The interpolation of $V_M-3.10x$ uses curvature at most
$$
          2+4\sqrt{16b}+16b+3.10/(18b^2)\le20b .
$$
Thus between the grid points the additional loss is at most $20b/(8\cdot64)$. This leaves **more than 3.025** per block. None of the required expectation inequalities is asserted here.

### Removing the two end strips

Work at a signal grid point on the unit bridge $Y$ in **noise coordinates**. Fix $0<a\le1/4$. Stop the comparison with zero residual price at the first nodes whose search leaves $[a,1-a]$. This defines a lower cost depending only on the path there and the fixed root pins. The total loss is at most
$$
                            8(4ax)^3.                             \tag{5}
$$
Indeed all stopped intervals are disjoint and lie in $[0,4a]$ or $[1-4a,1]$. Sum their biases and use the minimum recursion. The bound also holds with clipping. At the parameters above it is at most $1/8$.

For this lower cost, imposing any tests outside the retained interval just multiplies the interior law by a product of two decreasing functions of its end values, up to normalization. Condition on those values and couple the two exterior bridges by interpolation. By layers each factor is a mixture of upper cutoffs, so the resulting expectation is at least the infimum for upper tests confined to $[a,1-a]$, including its endpoints. Use positive gaps first and then pass to contacts. For the confined tests one can use a bound on the full clipped cost and subtract (5) only once.

Assume $R^3\ge96M$ and put $h=4\sqrt M$. If any imposed upper bound is at most $-h$, the full clipped expectation is at least
$$
                         M(1-2\exp(-M/2)).                         \tag{6}
$$
Condition on the ordinate there. Given a value below $-h$, the interpolated mean on the middle half is at most $-h/4$ before further restrictions. The two residual free bridges, of durations at most one, stay below $h/8$ with probability at least $1-2\exp(-h^2/32)$ by reflection. Further upper tests can only help this decreasing comparison. Then the signed noise everywhere on the search is at most $-h/4$ and the [signed payment](cart-walls.md#a-capped-payment-on-the-signed-tree) reaches $M$. In the example $R^3=48x^3$ and (6) exceeds $3.10x$ throughout the range.

### Rounding the upper tests

Use rational $a$ with $ma$ integral, mesh $1/m$ and levels on $[-h,H]$ including the endpoints with gaps at most $\rho>0$, $H>0$. A rounded test specifies one such upper level or no bound at each mesh site in $[a,1-a]$. Set, for $mv^2/2\ge16$, $v>0$,
$$
       \delta=\rho+4v+(h+2)/(ma),\qquad
       e=3m\exp(-mv^2/2)+\exp(-2H^2)+\frac{2(h+2)\delta+\delta^2}{a}.        \tag{7}
$$
For every confined test remaining after (6), there is a rounded test whose law on the **whole** path differs in total variation by at most $e$. In particular if $G$ is the smallest certified lower expectation of the full clipped cost on the rounded tests, then
$$
        V_M(\theta)\ge \min\{M(1-2\exp(-M/2)),\ G-Me\}-8(4ax)^3.     \tag{8}
$$
The probability error is relative to the accepted mass. No division by a small uniform passage bound enters (7).

Here are the details. Under any confined tests with levels at least $-h$,
$$
                         -h-2\le E Y(u)\le0 .
$$
For the lower bound first impose the constant cap $-h$ on the full retained interval by association. Add the piecewise linear function equal to $h$ on the interval, zero at the root ends and affine on the two end strips. The resulting law is the bridge under the zero cap on the retained interval tilted by $\exp((h/a)(Y(a)+Y(1-a)))$, using $Y$ now for the shifted path. This increasing tilt can only raise its mean. Under the zero cap the mean is at least $-2$. Indeed on uniform meshes aligned with the endpoints of the cap, impose the zero cap at every mesh ordinate, which decreases the mean. The mesh law is the bridge cyclically translated to start at its maximum by the same cyclic shift as in [the knot calculation](cart-barrier.md#a-bridge-under-arbitrary-upper-tests). Its mean at any ordinate is at least minus the expected free range, bounded by $2\int_0^\infty e^{-2u^2}\,du<2$. Interpolate and pass to dense meshes in the comparison with the retained cap, which has positive passage probability. The upper bound is by association. Convexity of the mean now bounds its slopes on the retained interval by $(h+2)/a$ in absolute value.

On either the original or the rounded law, except with probability at most $3m\exp(-mv^2/2)$ the centered increments from each left mesh endpoint to every point of its cell are at most $4v$ in magnitude. At dyadic refinement $j\ge0$ require all adjacent centered increments at spacing $1/(m2^j)$ to have magnitude at most $v(3/4)^j$. By (10) of [the bridge comparison](cart-barrier.md#from-the-grid-to-continuous-cart) the sum of failure probabilities is at most
$$
          \sum_{j\ge0}2m2^j\exp(-(mv^2/2)(9/8)^j)
                                     \le3m\exp(-mv^2/2).
$$
Use $(9/8)^j\ge1+j/8$ and sum. Chain from the left and add the mean increment. Also $\sup Y\le H$ except with probability $\exp(-2H^2)$ by association and reflection.

Round each nonempty cell's smallest imposed level up to the next available level at its left endpoint, dropping levels above $H$. Include the last right endpoint, with a separate test there if needed. Use closed cells for taking minima. If an accepted path has slack $\delta$ at every active test and satisfies the two good events just given, it passes the other tests too. This works in both directions, including the constraint in a cell with the smallest original level.

To price slack, translate the free bridge up by $\delta$ on the retained interval with linear end strips. Relative to either test, the conditional probability of passing it with slack $\delta$ is
$$
 E\left[\exp\left(\delta(Y(a)+Y(1-a))/a-\delta^2/a\right)\right]
        \ge 1-\{2(h+2)\delta+\delta^2\}/a .
$$
This uses only the Gaussian density change for the pins. Thus the intersection has at least fraction $1-e$ of **each** mass. The normalized restrictions are identical on that common part up to a constant, giving the asserted distance. This proves (8).

### Completeness and scope of the finite calculation

**Paper, conditional on the fixed-root estimates for necessity.** A strict long-root gap holds if and only if some finite calculation of this form certifies a strict uniform margin. For sufficiency use (4)–(8) with the signed frontier in [the interval criterion](cart-barrier.md#a-bounded-length-range-is-enough). For necessity take $M$ a sufficiently large fixed multiple of $b$ so that the clipped comparison (20) applies on $b\le x\le4b$. For all sufficiently large $b$ the expectation of every rounded law beats $3x$ by a fixed fraction of $x$, and (6) does too. Use a target strictly between 3 and that lower rate. Choose the signal spacing small using (4), $a$ small using (5), then make (7) small, for example with $v=m^{-1/4}$, $H\to\infty$ and $\rho\to0$.

Each rounded expectation admits finite lower sums by §4. Include the rounded sites on the path grid, use the pinned bridge with its endpoints zero and split the grid boxes at the imposed coordinate bounds. Integrate with the normalized Gaussian density on the accepted box, or divide a lower numerator by an upper mass bound. Conditional bridge errors given the ordinates are unchanged. For each of the finitely many tests the denominator is positive. The convergence argument of §4 works by absolute continuity. Algebraic parameters and directed approximations suffice with a strict margin. Nothing here bounds the size of a passing calculation in advance, and the number of possible upper boxes is exponential in the mesh size.

**Lean, conditional.** [CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks the coupling arithmetic in `Long.common_restriction` and the numerical signal cell implication in `Long.tested_cell`. It checks the unsaturated displacement algebra used in [the phase estimate](cart-barrier.md#accounting-for-the-phase-at-the-frontier) in `Long.displacement_charge`. The conditional probabilities, curvature bound and the input lower expectations are outside Lean.
