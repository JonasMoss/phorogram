### A sharper bound for the noise

Keep the large-$t$ estimate from Brascamp–Lieb. For $0<t\le4$ we replace $1/720$ in (3) by a smaller upper bound on $\mathbb E(D^2\mid L=t)$. Use $G=K_0$, so $J=\langle e,Ge\rangle$ by $(Ge)'=D-Z$. Start from the excursion tilted only by $\exp(-t^2 V)$, the norm of three centered Gaussian bridges of covariance $K_x$ with $x=\sqrt2t$. Write $\mathbb E_x$ for this expectation. The extra terms in the tilt split under time reversal. Write $e=e_++e_-$, where $e_\pm(s)=(e(s)\pm e(1-s))/2$. Then $A$ depends only on $e_+$, and $D$ only on $e_-$. Since $G$ commutes with reversal, the remaining factor in (1) is $\exp(-P_+-P_-)$, where
$$
 P_+=\tfrac12t^3 A^2+\tfrac12t^4\langle e_+,Ge_+\rangle,\qquad
 P_-=\tfrac12t^4\left(\langle e_-,Ge_-\rangle+\frac{D^2}{1+t/4}\right).
$$

**The even tilt.** Multiplication by $\exp(-P_+)$ and renormalization can only decrease the expectations of $D^2$ and $\|e_-\|_2^2$. To see this, start from a scalar Brownian bridge from $\varepsilon$ to $\varepsilon$, tilted by $\exp(-t^2 V)$. Use symmetric finite grids including the midpoint and impose positivity on the grid. Before imposing positivity, the even and odd parts are independent Gaussian processes. On the half-grid their densities have positive nearest-neighbor couplings, as is seen by adding the quadratic exponents from the two reflected halves of the Gaussian bridge. Indeed the OU transition between consecutive values $u,v$ a distance $\delta$ apart contributes $xuv/\sinh(x\delta)$ to the log density apart from terms in a single variable.

Put $r=|e_-|$. The joint density of $(e_+,r)$ on the half-grid is log-supermodular. For $e_+$ this follows from the positive couplings. For $r$ summing the signs on the odd chain, which has zero endpoints, replaces each interaction by a factor $\cosh(c_i r_i r_{i+1})$, $c_i>0$, whose logarithm has nonnegative mixed derivative. The constraints $e_+\ge r$ preserve log-supermodularity since their support is closed under coordinatewise minima and maxima. Thus increasing functions of $(e_+,r)$ have nonnegative covariance by FKG.

Conditional on these magnitudes and the even part, the sign correlation between two odd coordinates is the product of the intervening $\tanh(c_i r_i r_{i+1})$. Indeed adjacent sign products are independent under the chain weight. The half-interval representation $D=2\int_0^{1/2}(1/2-s)e_-(s)\,ds$ has nonnegative weights. The conditional expectation of its squared Riemann sum is therefore increasing in $r$, as is the sum for $\|e_-\|_2^2$. The factor $\exp(-P_+)$ is decreasing in $e_+$ since $G$ is nonnegative. FKG proves the assertion for the sums. Take nested dense grids and positive symmetric quadrature weights. Continuity and Gaussian moment bounds justify the limit at fixed $\varepsilon$. The positive bridges converge to excursion with uniformly bounded moments of the supremum as $\varepsilon\downarrow0$. Indeed, by the killed heat kernel they are three-dimensional Bessel bridges, hence mixtures of norms of Gaussian bridges with endpoint vectors of norm $\varepsilon$. The bounded tilts have positive limiting normalizers.

**The odd tilt.** Put $z=1-8/(3\pi)$ and $\beta=4/(3\pi)$. At two interior times let $\sigma(s)^2=K_x(s,s)$ and $\rho=K_x(s,u)/(\sigma(s)\sigma(u))$. Then
$$
 \beta\rho^2 \ \le\
 \frac{\operatorname{Cov}_x(e(s),e(u))}{\sigma(s)\sigma(u)}
 \ \le\ \beta\rho^2+(3z-\beta)\rho^4\ \le\ 3z\rho^2 .
$$
The centered norm of a standard Gaussian triple has only positive even degrees in the Hermite expansion. Each degree $j$ contributes its squared norm times $\rho^j$ to the covariance. The degree-two projection is proportional to $|Z|^2-3$ by rotation invariance. Its squared norm is $\beta$, since $\mathbb E[|Z|(|Z|^2-3)]=\sqrt{8/\pi}$ and $\mathbb E(|Z|^2-3)^2=6$. The full variance is $3z$.

Nonnegative covariance and $\int\sigma^2\le\operatorname{tr}K_0=1/6$ give $\mathbb E_x\|e_-\|_2^2\le3z/12$. Let $d$ bound $\mathbb E_xD^2$ from above. These two bounds still hold after the even tilt. On odd functions the norm of $G$ is $1/(4\pi^2)$ by the sine expansion. Drop $\exp(-P_-)\le1$ in the numerator and use Jensen in the denominator to obtain
$$
 \mathbb E(D^2\mid L=t)\le
 d\,\exp\left(\frac{t^4}2
     \left[\frac{3z}{48\pi^2}+\frac{d}{1+t/4}\right]\right).
$$

**Calculating $d$.** Put $b(s)=1/2-s$ and $H_x(y)=\sqrt{S(y)^3/(S(1-y)S(1))}$ with $S(y)=\sinh(xy)/x$ and $S(y)=y$ at $x=0$. On $s,u\in[0,1/2]$ the difference of the covariances at $(s,u)$ and $(s,1-u)$ enters with weight $2b(s)b(u)$. The factor $\sigma(s)\sigma(u)\rho^2=H_x(\min(s,u))H_x(1-\max(s,u))$ decreases with $x$. Indeed both the diagonal and the two ratios for $\rho^2$ in (4a) decrease. Thus over $t\in[t_0,t_1]$, writing $x_j=\sqrt2t_j$, we may take
$$
 d=2\left[3z\int_{[0,1/2]^2} b(s)b(u)
 H_{x_0}(\min(s,u))H_{x_0}(1-\max(s,u))\,ds\,du
 -\beta\left(\int_0^{1/2} b(s)H_{x_1}(s)\,ds\right)^2\right].
$$
In the exponential use $t_1^4$ and $1+t_0/4$. Use the same 512 groups as in the certificate and the 96 half-grid cells from (4a). For distinct cells in the double integral, integrate the secants of the convex $H$ factors against $b$. On the diagonal use $\rho^2\le1$ and bound each integral of $\sigma$ by weighted Jensen. For the subtracted term, bound the integral below by weighted Jensen applied to $H$. The certificate checks that the resulting bound is below $1/720$ throughout, so the omitted noise terms in (3) are still nonnegative.

### Strengthening (4a) using the same degree-two projection

Use the bound
$$
 P_x(s,u)=\sigma(s)\sigma(u)
    [8/\pi+\beta\rho^2+(3z-\beta)\rho^4]
$$
in (4a). For $s<u$ the additional factor $\sigma(s)\sigma(u)\rho^4$ splits as $H_{4,x}(s)H_{4,x}(1-u)$ where $H_{4,x}(y)=H_x(y)S(y)/S(1-y)$. It is again a product of increasing convex factors in each argument. Use the same secants as for $H_x$. On a single cell keep the bound $3\sigma(s)\sigma(u)$. Convex interpolation in $x^2$ remains valid because the additional power of $\rho^2$ is log-convex. With the same mesh sizes the certificate gives $b<0.062330$, $q<0.219178$ and $C<0.272394$ before any internal split.
