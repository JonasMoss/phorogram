# A finite test for the starting octave of CART

*Paper argument by an AI agent, awaiting review. The numerical hypotheses below have not been verified.*

The [long-root reduction](cart-long.md#6-what-would-certify-the-sign) asks for a lower bound valid throughout an octave, along with an upper bound on the total downward correction from all later doublings. Here is one way to do the first part with finitely many expectations. Two grids play different roles. A **signal grid** covers all physical lengths. At a fixed signal, a **path grid** can give a one-sided bound even when CART searches the continuum.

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

The [one-pass comparison](cart-cancel.md#1-result) gives a 0.06 tail budget already at $b=2^{40}/L$, since the physical length is $R=Lb$. Thus (1) there would give a lower bound of 3.09 at every subsequent length. For the smaller examples one still needs a usable tail budget. The integrations remain open at all these scales.

## Lean scope

[CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks inclusion of the true cut from a uniform score error, the split noise floor and the recursive lower bound given the comparison at the true cut. It also checks the numerical curvature budget and the cell inequality given the endpoint bounds and interpolation inequality for the difference. The Gaussian calculation, construction of the bands and convergence argument are on paper. The numerical integrations remain to be done. Use the [CART build and axiom check](cart-long.md#lean-scope).
