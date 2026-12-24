# Coupling the greedy tree from large scales

See the [AMISE overview](greedy-amise.md) for the statistical conclusions and the [rate improvement](greedy-entrance-rates.md) for a stronger exponent.

This is a replacement for Section 6 of [the linear-density draft](greedy-risk.md), with a quantitative Brownian conclusion. It is a paper argument. It uses the gain identity, large-ancestor estimates and Brownian uniqueness facts from Sections 1–4 of that draft. For the empirical application it also uses the compactness and local continuity arguments in Sections 3 and 5. The main change is to bracket **all** possible incoming endpoints by two searches driven by independent innovations. This avoids assuming that actual endpoints are independent of the path near the split.

## Result

Let $C_v(R)$ denote the expected cost per unit length of the plain greedy tree on a Brownian interval of length $R$, with variance rate $v\in[1/2,3/2]$. The proof works with any fixed compact subinterval of $(0,\infty)$ in place of this range. For a bin of length $l$ the cost is $l^3/12+(\Delta Z)^2/l$. Then, uniformly in $v$,
$$
\sup_{m\in\mathbb N_0}|C_v(2^mR)-C_v(R)|=O(R^{-1/20}). \tag{A}
$$
In particular there is a continuous, one-periodic $P$ with
$$
 C_v(R)=v^{2/3}P(\log_2 R-\tfrac13\log_2 v)+O(R^{-1/20}).
$$
The exponent is deliberately conservative. The comparison also identifies any two Brownian entrances obtained in Section 5, conditional on their common path and nominal grid. Section 6 below also compares nearby phases. In particular (A) alone cannot distinguish a constant from a nonconstant periodic function.

The idea is that inside a large bin the random displacement of a greedy cut from the midpoint is governed by a tilted Brownian motion with quadratic drift. The location of its minimum increases with the center of the parabola and shifts by exactly the same amount **in expectation**. These two properties turn the random half-interval choice into an exact factor-of-two contraction of an expected diameter. A separate argument is needed to go from small diameter to equality of the two cuts.

## 1. A random monotone map

Let $G\sim N(0,v/4)$ and let $V$ be independent two-sided Brownian motion of rate $v$. Put
$$
 F(d)=\arg\min_{z\in\mathbb R}\left\{\frac{(z-d)^2}{4}+8GV(z)\right\}.
$$
Take the leftmost minimum if necessary. Minima exist by subquadratic growth and are unique almost surely at any fixed $d$. For uniqueness, two minima in disjoint rational compact intervals separated by positive distance would give equal minima there. Conditional on increments inside the two intervals, the difference has an independent nondegenerate Gaussian contribution from the gap when $G\ne0$. Adding the two optimality inequalities shows $F$ is nondecreasing. By translation of increments, reflection and Brownian scaling, conditional on $G$,
$$
 F(d)-d\ \stackrel{d}{=}\ (32|G|\sqrt v)^{2/3} X,\qquad
 X=\arg\min_t\{W(t)+t^2\},
$$
where $W$ is standard two-sided Brownian motion. Comparing to zero and applying reflection on dyadic annuli gives $\Pr(|X|>x)\le C\exp(-c x^3)$ for $x\ge1$. Consequently $E F(d)=d$ and all fixed moments of the centered displacement are bounded uniformly in $d,v$.

The following bound suffices for the coupling.
$$
 \Pr(F(d+h)\ne F(d))\le C h^{1/4},\qquad h>0. \tag{B}
$$
First consider $X(s)=\arg\min_t\{W(t)+(t-s)^2\}$. By monotonicity $E|X(h)-X(0)|=h$. For small $h$ let $\rho=h^{2/3}$, $A=h^{-1/100}$. A displacement larger than $\rho$ costs probability at most $h/\rho$, and $|X(0)|>A$ has a superpolynomial tail. On the event of a nonzero displacement at most $\rho$ with $|X(0)|\le A$, there are two distinct points in $[-A-1,A+1]$ at distance at most $\rho$ each satisfying
$$
 W(y)\ge W(x)-K|y-x|\quad (|y-x|\le1), \qquad K=10(A+1).
$$
This follows by comparison with its supporting parabola.

Here are details bounding the probability of these two contacts. Group their distance into dyadic ranges $[b,2b]$ with $b\le\rho$. At any scale use a mesh of width $b/8$. There are $O(A/b)$ possible ordered cell pairs. For a fixed pair, the cell minima must differ by at most $C K b$, since each contact bounds the path below throughout both cells. Given the increments within both cells this has probability at most $C K\sqrt b$ by the independent increment between the cells. On the outside of each cell the path, measured from the outer endpoint and run outward, must stay above a descending line of slope $-K$ for time $1/2$ with initial slack at most $\operatorname{osc}_{\rm cell} W + Kb$. The two outside processes are independent of the cells and gap and of one another. For initial slack $s$ the survival probability is at most $C(1+K)s$, by reflection with drift. Indeed the survival probability for duration $t$ equals
$$
 \Phi((s+Kt)/\sqrt t)-e^{-2Ks}\Phi((-s+Kt)/\sqrt t).
$$
Taking expectations of the two slack bounds gives a per-pair bound
$C K\sqrt b(1+K)^2(\sqrt b+Kb)^2\le C K^5 b^{3/2}$.
Summing the pairs and scales gives $O(A^6\sqrt\rho)=O(h^{1/4})$. This proves the bound for $X(s)$. Translate $d$ to zero and rescale $h$ by $(32|G|\sqrt v)^{-2/3}$ to get (B), using $E|G|^{-1/6}<\infty$ uniformly and the trivial bound for large $h$.

## 2. Resampling the microscopic windows

Take $L$ large and $r$ an integer with $2^r\asymp L$. Use a nested block of nominal intervals of lengths $l_j=2^jL$, $0\le j\le r$, around the same uniform mark. The choice going from $j$ to $j-1$ is a fair bit, independently over $j$. Conditional on $v$ the nominal grid is independent of the two-sided Brownian input $Z$ of variance rate $v$. One can also work inside a finite Brownian root by extending the increments beyond the root. The grid here may equally be the limiting grid of Section 5. Write $c_j$ for nominal midpoints and set $M=L^{1/100}$.

For $j=1,\ldots,r$, set
$$
 V_j(z)=\sqrt{l_j}\{Z(c_j+z/l_j)-Z(c_j)\},\qquad |z|\le 2M.
$$
The underlying physical windows have radii $2M/l_j$ and are disjoint since the dyadic midpoints are separated by at least $L$. Extend the $V_j$ independently beyond these windows to two-sided Brownian motions. In the original white noise $dZ$ replace the increments in the union of the windows by fresh independent Brownian increments of the same rate. For the resulting process $Z^*$ let $G_j^*$ be the nominal midpoint chord residual divided by $\sqrt{l_j}$. Equivalently it integrates the normalized Haar function $(1_{\rm left}-1_{\rm right})/(2\sqrt{l_j})$ against $dZ^*$. Thus, conditional on $v$ and the grid, the $G_j^*$ are independent $N(0,v/4)$ and independent of all $V_j$. Their joint law with the $V_j$ does not depend on the grid. In particular the triples $(G_j^*, V_j,\text{bit}_j)$ are independent across $j$, with independent components conditional on $v$.

Write $G_j$ for the same residual from $Z$. The windows have total length $O(M/L)$, hence
$$
 E[(G_j^*-G_j)^2\mid v,\text{grid}]\le C M/(L l_j).
$$
Except on an event of probability $O(L^{-3/20})$, all $r$ levels satisfy the following bounds.
* $L^{-1/5}\le |G_j^*|\le M$ and $|G_j-G_j^*|\le M/L$.
* The oscillation on the nominal interval enlarged on both sides by its own length is at most $M\sqrt{l_j}$.
* On each window of radius $2M/l_j$ about either nominal endpoint or the nominal midpoint, the oscillation is at most $M/\sqrt{l_j}$.

For the lower bound on $|G_j^*|$ use $O(rL^{-1/5})$. All other failures have probability $O(r e^{-cM})$ by Gaussian tails and reflection. None of these bounds conditions on a selected interval.

## 3. Bracketing the original objective

Consider any actual branch traversing the block which takes the nominal halves and whose two signed endpoint errors, in units of $1/l_j$ at level $j$, are at most $M$ in absolute value at all levels $0,\ldots,r$. Fix one step and write $l=l_j$, $c=c_j$, $(a,b)$ for the incoming signed scaled errors and $d=(a+b)/2$. Let the actual endpoints be $s,t$ and $l'=t-s=l+(b-a)/l$. The cut is $c+q/l$ with $|q|\le 2M$ by the next level error bound. The outgoing errors are either $(a,q)/2$ or $(q,b)/2$.

For $x=c+z/l$ put $u=x-s$, $\kappa(z)=l'/[u(l'-u)]$ and
$$
 R(z,w)=Z(c)-Z(s)+w/\sqrt l-\frac{u}{l'}(Z(t)-Z(s)).
$$
By the gain formula (2) in the draft, $q$ minimizes $H(z,V_j(z))$ on $[-2M,2M]$, where, up to constants,
$$
 H(z,w)=\frac{l'}{4l}(z-d)^2+l\kappa(z)R(z,w)^2.
$$
All these candidates are inside the interval. On the event in Section 2 above, uniformly for $|z|,|w|\le 2M$ and all such input errors,
$$
 \left|\partial_z H-\frac{z-d}2\right|\le C M^2/L,\qquad
 \left|\partial_w H-8G_j^*\right|\le C M^2/L. \tag{C}
$$
Indeed $R/\sqrt l=G_j^*+O(M^2/L)$ by the endpoint, midpoint and resampling bounds, $\partial_z R=O(M/l^{3/2})$, $l\kappa=4+O(M^2/l^2)$, and $l\kappa'=O(M/l^4)$. Here the $z$ derivative holds $w$ fixed. These are deterministic estimates even if the endpoints depend on every microscopic window.

Let $J_d(z)=(z-d)^2/4+8G_j^* V_j(z)$. Integrate the two partial derivatives on the straight segment from $(q,V_j(q))$ to $(z,V_j(z))$. The average $w$ derivative divided by $8G_j^*$ is positive and equals $1+O(M^2 L^{-4/5})$. Divide the comparison $H(z,V_j(z))-H(q,V_j(q))\ge0$ by this ratio. The $V_j$ increment then has exactly the desired coefficient. Thus
$$
 J_d(z)-J_d(q)\ge -C M^3 L^{-4/5}|z-q|,\qquad |z|\le2M.
$$
In particular, for $\delta=L^{-3/4}$ and $L$ sufficiently large, within $[-2M,2M]$ every $z>q$ has $J_{d-\delta}(z)>J_{d-\delta}(q)$, and every $z<q$ has $J_{d+\delta}(z)>J_{d+\delta}(q)$. This last conclusion also holds for larger tilts in the indicated directions. Denote the map of Section 1 from $G_j^*,V_j$ by $F_j$. Whenever $d^-\le d\le d^+$ and $F_j(d^--\delta), F_j(d^++\delta)$ are in $[-2M,2M]$, we have the deterministic bracket
$$
 F_j(d^--\delta)\le q\le F_j(d^++\delta). \tag{D}
$$

## 4. Collapse of the brackets

Start the upper and lower chains at $(M,M)$ and $(-M,-M)$ at level $r$. At level $j$ use the two incoming midpoint errors $d_j^\pm$ and cut at $Q_j^\pm=F_j(d_j^\pm\pm\delta)$, retaining the endpoint prescribed by the bit and dividing both outgoing coordinates by two. These are unrestricted real-valued recursions with ordered coordinates by monotonicity. Because the incoming states depend only on triples at levels above $j$, Section 1 applies conditionally to each cut. In particular, outside an event of probability $O(L^{-3/20})$, every $|Q_j^\pm-(d_j^\pm\pm\delta)|\le M/2$, by high moments and a union bound. This ensures by induction that the chains stay in $[-M,M]^2$ and that their cuts are within $[-2M,2M]$. On the intersection with the event from Section 2, (D) brackets **every** actual branch satisfying the conditions in Section 3 simultaneously, all the way down the block.

To bound the bracket width work under the original unrestricted probability law, without conditioning on any of those good events. Let $W_j$ be the sum of the two coordinate gaps. Given the higher triples the expected retained gap before division by two is $W_j/2$ by the fair bit. The expected gap between cut locations is $W_j/2+2\delta$ by unbiasedness. Hence
$$
 E W_{j-1}=\tfrac12 E W_j+\delta,\qquad
 E W_j\le4M\,2^{-(r-j)}+2\delta. \tag{E}
$$
For $1\le j\le\lfloor r/4\rfloor$ this is $O(L^{-37/50})$. By (B) and Jensen,
$$
 \Pr(Q_j^+\ne Q_j^-)\le C E[(W_j/2+2\delta)^{1/4}]=O(L^{-37/200}).
$$
The probability of any unequal bracket cuts in this bottom quarter is $O(r L^{-37/200})$. The chance that all the bits there agree is at most $2^{1-\lfloor r/4\rfloor}$. Two consecutive common cuts with opposite bits remove **both** old endpoints. Combining these estimates, with probability $1-O(L^{-3/20})$ every pair of admissible branches has exactly the same pair of endpoints at level zero. This is a simultaneous statement about all branches on the same input. The use of the independent extensions and resampled noise to prove it is harmless since the original path has been left intact.

## 5. Consequences

**Finite Brownian roots.** Couple a root of length $2^m R$ to the nominal dyadic subinterval of length $R$ containing the same independent uniform mark. The smaller root has Brownian increments with a uniform independent relative mark, by conditioning on the subinterval index. Take $r=\lfloor(\log_2 R)/2\rfloor$ and $L=R/2^r$. The nominal block for both roots is identical. Each actual branch takes the right nominal choices with scaled errors at most $M$ throughout this block except with probability $O(L^{-3/20})$, uniformly in $m$. To check this explicitly use the geometric envelope of (5) in the draft for each root, at every level of nominal length $l\ge L$.
* Require both the envelope and the square of the draft's oscillation bound to be at most $\sqrt l$, and the mark farther than $C/\sqrt l$ from each nominal midpoint. The excluded probabilities sum to $O(L^{-3/2})$ using high moments and the uniform mark. This gives the correct half choices and existence of the splits.
* Require the envelope at the $r+1$ common levels to be at most $M$. The extra loss is $O((r+1)M^{-p})$ for every fixed $p$, by the uniform moment bounds. No uniform $M$ bound is required above the common block.

By Section 4 above both actual intervals at level zero coincide except with probability $O(L^{-3/20})$. Their descendants then agree by the Brownian uniqueness statement in Section 3 of the draft. The averaged output $Y$ at the mark has uniformly bounded fourth moment. This is the same estimate as at the end of Section 2 in the draft. On a first bad interval of length in $[b,2b)$ the eighth moment of the majorant $C(b^2+\operatorname{osc}^2/b^2)$ is $O(b^{16})$, and the bad-event probability is $O(b^{-3p/2})$ for any fixed $p$. Cauchy–Schwarz with $p>12$ suffices to sum the dyadic contributions to $E Y^4$. On a first short interval the length is in $[1/4,1]$, so the same moment bound is immediate on the fixed window. Applying Hölder to the exceptional event gives
$$
 |C_v(2^mR)-C_v(R)|\le C L^{-9/80}=O(R^{-1/20}).
$$
This proves (A). Uniform convergence along dyadic multiples gives the profile. Continuity on finite Brownian roots follows from the local continuity argument in Section 3 of the draft with deterministic outer endpoints and a uniform relative mark. For clarity, a terminal positive-length interval cannot have a fixed outer endpoint because Brownian motion near that endpoint intersects the chord arbitrarily close to it by two-sided sign fluctuations relative to every finite slope. Such an intersection gives a positive split. Thus the sharp-endpoint argument applies whenever needed. On a compact range of root sizes, the root slope bound yields a common integrable majorant. Continuity of the limit and Brownian scaling now give the displayed profile formula.

**Entrances from Section 5 of the draft.** Couple two limiting branches conditionally on the common Brownian path, variance, nominal grid and mark data. For any fixed phase $s_0$, take $L=2^{k+s_0}$ and $r=k$. The event that both branches are in their successful tails throughout this block has probability tending to one. The error envelope there has bounded moments uniformly at each deterministic level when multiplied by the indicator of the successful tail. Indeed the bound for the approximating sequences passes by truncation at each such level, including the least successful index as a discrete random coordinate. A union bound over $k+1$ levels gives the required $M$ bound with probability tending to one. The block argument therefore gives agreement at level $k$ with probability tending to one. In particular the probability of disagreement at every level above any fixed threshold is zero. Arbitrarily high agreement gives identical outputs by the local uniqueness and continuity result of the draft.

This yields the entrance identification without an additional shifted subsequence, marked cone indicators or an ergodic theorem. No polynomial rate of empirical convergence follows here, since passing from the empirical process to the Brownian input still uses compactness. For the linear density, if the remaining steps of the draft hold, the unique-AMISE-constant question is exactly whether the resulting $P$ has a nonzero Fourier mode at some nonzero integer frequency.

## 6. Phase regularity and absolute convergence

**Nearby phases.** The same argument also works for Brownian roots $[0,R]$ and $[0,(1+\epsilon)R]$ if $0\le\epsilon R^2\le1$. Use the nominal dyadic grid and uniform mark of the shorter interval for **both** trees. The longer root has initial scaled discrepancy at most one. Thus one only adds $(3/4)^{r-j}$ to the geometric envelope at level $j$ in Section 5 above. Enlarge the deterministic oscillation windows past the shorter root rather than intersecting with that root. The probability of disagreement is still $O(R^{-3/40})$. In the longer tree the mark averaged only over the shorter root has density bounded by $1+\epsilon$ relative to its ordinary mark. Its moments are uniformly bounded, and the difference of its expectation from $C_v((1+\epsilon)R)$ is $O(\epsilon^{3/4})$ by Hölder on the omitted part. Thus
$$
 |C_v((1+\epsilon)R)-C_v(R)|=O(R^{-1/20}).
$$
Given a small $h>0$ and any phase $s$, set $\epsilon=2^h-1$ and choose $R=2^{j+s}$ in $(\epsilon^{-1/2}/2,\epsilon^{-1/2}]$. Equation (A) at both roots now gives
$$
 \sup_s |P(s+h)-P(s)|=O(h^{1/40}).
$$
For $f(x)=1/2+x$ the coefficient of the linear-density risk as a function of phase is
$$
 B(s)=\int_0^1 f(x)^{2/3} P(s-\tfrac13\log_2 f(x))\,dx
 =3\log 2 \int_{\log_8(1/2)}^{\log_8(3/2)} 2^{5u}P(s-u)\,du.
$$
Substitute $w=s-u$ and differentiate the limits to see $B\in C^{1,1/40}$. Thus $\widehat B_k=O(|k|^{-1-1/40})$ by differencing $B'$ at half a wavelength and integrating by parts. The Fourier series is absolutely convergent.

**The octave contrast.** For $g(R)=C_1(R)-1/R$ put $d(t)=g(2^t)-g(2^{t-1})$ as in [the periodicity note](greedy-period.md). The elementary bound $0\le g(R)\le R^2/12$ controls the lower tail, and (A) controls the upper tail. Consequently
$$
 \int_{\mathbb R}d(t)2^{-zt}\,dt\quad\text{is absolutely convergent and holomorphic for}\quad
 -1/20<\operatorname{Re} z<2.
$$
The identity $P(s)=\sum_{j\in\mathbb Z}d(j+s)$ follows by telescoping and holds with absolute and uniform convergence on $[0,1]$. At $z=2\pi i k/\log 2$ the integral is $\widehat P_k$. Truncating it to $[-a,b]$ incurs error $O(2^{-2a}+2^{-b/20})$ uniformly in $k$. The constants here have not been optimized or computed. This is analytic control of the tails and does not certify a numerical sign.
