## 3c. A lower bound from chords over a parabola

**Computer-assisted.** $C>0.125759>1/8$. No human has read this. The [certificate](../sim/constc/chord.py) encloses a one-dimensional integral. The probabilistic argument up to that integral is analytic.

At a fixed time let $X,Y$ denote the independent Brownian motions looking left and right as in section 3a. Put
$$
 R(u,w)=\frac{wX(u)+uY(w)}{u+w},\qquad
 K_*=\mathbb E\sup_{u,w>0}\{R(u,w)^2-uw\}.
$$
The supremum tests **every** possible bin around this time. The two ends may be chosen using the whole path. Brownian scaling gives $K_*/\alpha$ when $uw$ is replaced by $\alpha uw$. The integral of $uw$ over a bin of length $l$ is $l^3/6$, so for every selected partition
$$
 \mathbb E D_v\le 2\alpha\,\mathbb E B+TK_*/\alpha .
$$
Taking $2\alpha=b^{-2}$ in (*) of section 3a gives $C^3\ge27/(8192K_*)$. We will show $K_*<1.65712$.

### From all chords to the one crossing zero

For $c>0$ define
$$
 F_c=\sup_{u,w>0}\{R(u,w)-cuw\}.
$$
This is the height at zero of the least concave majorant of two-sided Brownian motion minus $ct^2$. For each fixed $c$ write $U_c,V_c$ for the left and right contact distances and $R_c=R(U_c,V_c)$. Suppress the subscript at $c=1$, so $R=F+UV$.

To see why the contacts exist, intersect the two functions of slope $p$
$$
 \sup_{u\ge0}(X(u)-cu^2-pu),\qquad
 \sup_{w\ge0}(Y(w)-cw^2+pw).
$$
The maxima are positive and attained away from zero by Brownian oscillation. The first function decreases strictly from infinity to zero, the second increases in the opposite direction. Their common value at the crossing bounds every penalized chord from above and is attained by their maximizing times. Ties for the first function are confined to its countably many points of nondifferentiability. Conditional on $X$, the independent second function has atomless values at each of these points, by the Brownian maximum law and absolute continuity on finite windows. Treat the other side in the same way. Thus both contacts are unique almost surely at a fixed $c$.

These quantities have moments of all orders, locally uniformly in $c>0$. For $c$ in a fixed compact interval the absolute crossing slope is bounded by the sum of the two zero-slope maxima at the smallest curvature, the largest curvature and $|X(1)|+|Y(1)|$ (test time 1 on the increasing side). Beyond twice this slope bound divided by the smallest curvature, a maximizing time needs Brownian motion to exceed half the smallest curvature times the squared time. Reflection on successive unit intervals bounds both the zero-slope maxima and the last such times by variables with all moments. These bounds give compactness for differentiation, and measurability also follows by approximation on rational grids.

Scaling gives
$$
 (F_c,R_c)\ \stackrel{d}{=}\ c^{-1/3}(F,R),\qquad
 \mathbb E(R\mid F)=4F/3 . \tag{6}
$$
Indeed $F_c$ is convex in $c$ and at a unique maximizing pair its derivative is $-U_cV_c$. Differentiate $\mathbb E\phi(F_c)=\mathbb E\phi(c^{-1/3}F)$ at one for primitives $\phi$ of continuous compactly supported functions. The moment bounds justify the interchange and give $\mathbb E(UV\mid F)=F/3$.

### Pay a threshold once for the two signs

Use $x_+^2=\sup_{r>0}(2rx-r^2)$. The positive-sign supremum of $R(u,w)_+^2-uw$ is therefore the supremum of
$$
 G(r)=2rF_{1/(2r)}-r^2,\qquad G'(r)=2(R_{1/(2r)}-r).
$$
Here $G+r^2$ is convex, finite, and tends to zero at zero by monotonicity of $F_c$. The derivative formula holds almost surely at each fixed $r$ and almost everywhere along almost every path. For $h>0$, the excess of the supremum over $h$ is bounded by the total upward variation above $h$, namely $\int_0^\infty (G')_+\mathbf1_{\{G>h\}}\,dr$, by local absolute continuity. Use the same estimate for the opposite sign. Bounding the maximum by $h$ plus both positive excesses, then applying Tonelli, (6) and $r=\sqrt2\,y^{3/2}$ gives
$$
 K_*\le h+2\,\mathbb E\int_0^\infty 6y(R-y)_+
                 \mathbf1_{\{4y^2 F-2y^3>h\}}\,dy .
$$

Take $a=1/2$ and $h=(4a/3)^3=8/27$. For $F\le a$ the indicator always vanishes. For $F>a$ let $y_0$ be the first positive root of $4y^2F-2y^3=h$. The integral without the indicator is $R^3$. The conditional mean of the omitted part on $[0,y_0]$ is at least
$$
 \int_0^{y_0}6y(4F/3-y)\,dy=h
$$
by (6) and $(R-y)_+\ge R-y$. Hence
$$
 K_*\le h+2\mathbb E[(R^3-h)\mathbf1_{\{F>a\}}]. \tag{7}
$$
The threshold lets the more common small deviations of either sign share a single charge. No independence between the signs is needed.

### The law at the crossing

For Brownian motion $Z$ starting at $x>0$, let $\tau$ be its first hit of zero. Define a measure $\mu_x$ by
$$
 \mu_x(du)=\mathbb E_x\left[\exp\left(-2\int_0^\tau Z_s\,ds\right)\mathbf1_{\{\tau\in du\}}\right].
$$
Write $S(p,x)$ for the probability that $Z_t+pt+t^2$ stays positive forever, and set
$$
 L(p,x)=e^{px-p^3/12}S(p,x),\qquad g(p)=\partial_x L(p,0+).
$$
The derivative and its transform are justified below. For a single side, the joint measure of the maximum $x$ of $X(t)-pt-t^2$ and its time $u$ is
$$
 e^{-px+p^3/12}\,g(p+2u)\,dx\,\mu_x(du). \tag{8}
$$
Indeed the first passage to height $x$ has time measure $\mu_x(du)$ multiplied by
$\exp(-px-((p+2u)^3-p^3)/12)$. This follows by changing the drift of $Z$ to $p+2t$ until first hit, integrating the stochastic integral by parts on bounded time intervals. Once the level has been reached the chance of rising by less than $\varepsilon$ afterwards is $S(p+2u,\varepsilon)$. Divide by $\varepsilon$ as in section 3a, testing first on continuous functions of compact support inside $x,u>0$. The single maximum is unique by local absolute continuity and the parabolic drift confines it to finite time. This proves (8).

At the crossing the joint measure of $(F,U,V)$ is
$$
 (u+w)(g*g)(2(u+w))\,dx\,\mu_x(du)\mu_x(dw),\qquad x,u,w>0 . \tag{9}
$$
For details, write $A(p),B(p)$ for the two maxima at curvature one. The slope derivative of $A-B$ is minus the sum of the maximizing times almost everywhere. Integrate a continuous compactly supported test function of slope, height and both times against
$$
 \frac{\mathbf1_{\{|A-B|<\varepsilon\}}}{2\varepsilon}\,|(A-B)'|\,dp .
$$
This measure has mass one by change of variable. Uniqueness at the crossing makes the maximizing times converge there. Take expectations and apply (8) independently on the two sides. The height strip averages converge to evaluation on the diagonal. Indeed $\mu_x$ is weakly continuous for positive $x$ by scaling the same Brownian path from height one, and all other factors are continuous and bounded on the compact support. The two prefactors in (8) cancel there. Integrating $g(p+2u)g(-p+2w)$ over $p$ gives (9).

### Two Airy transforms

Put $\rho=2^{-1/3}$, $d(z)=\operatorname{Ai}(\rho z)$. For $\operatorname{Re} z\ge0$ we use
$$
 f(z,x)=\int e^{-zu}\mu_x(du)=\frac{d(z+2x)}{d(z)},\qquad
 \int_\mathbb R e^{zp/2}g(p)\,dp=\frac{2/\rho}{d(z)}.\tag{10}
$$
The first equality is the bounded solution of $f_{xx}/2=(2x+z)f$, $f(z,0)=1$, by stopping the corresponding martingale for real $z\ge0$. Analytic continuation gives the complex formula. The Airy denominator has only negative real zeros. The Laplace transforms extend to a strip to the left of zero by the exponential decay below.

Here is a derivation of the second transform, including its normalization. Let $P_t$ be the Dirichlet heat semigroup on the positive half-line with generator $\tfrac12\partial_{xx}-2x$. The same drift change on a fixed interval, followed by the Markov property, gives
$$
 L(p,\cdot)=P_t L(p+2t,\cdot).
$$
The semigroup contracts bounded functions exponentially in time. Indeed $\sup_x P_1 1(x)<1$ by the chance of hitting zero for $x\le1$ and the chance of staying above $1/2$ for a unit of time for $x\ge1$. In particular $\mu_x([t,\infty))\le P_t1(x)$. For $p<0$ start with $L(0,\cdot)\le1$ and take $t=-p/2$. For $p<-2$, applying $P_1$ last and comparing with Brownian survival gives $L(p,x)\le C_0\min(x,1)e^{\delta p}$ for some $\delta>0$. For $p\ge-2$ use $S\le1$ and
$$ S(p,x)\le (2(|p|+1)+\sqrt{2/\pi})x $$
by comparison on $[0,1]$ with constant drift $|p|+1$ and reflection. The Dirichlet solution is smooth up to the spatial boundary for positive time by local heat equation regularity. On any bounded $p$ interval use a common later parameter in the semigroup identity. Thus $g$ exists and is continuous, and the bounds permit differentiation at zero under the transform by dominated convergence.

For real $z\ge0$ let $T_z(x)=\int e^{zp/2}L(p,x)\,dp$. Then $P_t T_z=e^{zt}T_z$ by Tonelli. Consequently $T_z''/2=(2x+z)T_z$, $T_z(0)=0$. The heat equation applies locally since $T_z(x)$ grows at most as $\exp(O(1+x^{3/2}))$ by the displayed bounds. For $p>0$ the constant-drift comparison also gives $S(p,x)\ge1-e^{-2px}$. Thus at large $x$, with $v=x+z/2$,
$$
 T_z(x)=\int_0^\infty e^{vp-p^3/12}\,dp+O(1)
 \sim\sqrt{2\pi}\,v^{-1/4}e^{4v^{3/2}/3}.
$$
The negative half is bounded and the positive-half comparison error is $O(1/x)$. The last asymptotic is Laplace's method at $2\sqrt v$. By the usual Airy asymptotics the coefficient of $\operatorname{Bi}(2\rho v)$ in $T_z$ is $2^{2/3}\pi$. The zero boundary value fixes the remaining coefficient. The Airy Wronskian $1/\pi$ now gives $T_z'(0)=(2/\rho)/d(z)$. The exponential bounds extend this identity to the imaginary axis.

### One finite integral

Let $f_j=\partial_z^j f$ and for $k=0,3$ put
$$
 M_k(z)=-2\sum_{i=0}^k {k\choose i}\int_a^\infty x^{k-i} f_i(z,x) f_{i+1}(z,x)\,dx .
$$
This is the integral of $(u+w)(x+uw)^k e^{-z(u+w)}$ against $dx\,\mu_x(du)\mu_x(dw)$ on $x>a$. Expand the power and use symmetry to replace $u+w$ by $2u$. All positive moments needed here are finite. For instance $\mu_x$ has uniformly bounded time moments by exponential decay, and its mass decays as an Airy function in $x$, so Cauchy–Schwarz gives integrability even with the polynomial factors. By Fourier inversion in (9) and (10),
$$
 \mathbb E[(R^3-h)\mathbf1_{\{F>a\}}]=
 \frac{(2/\rho)^2}{2\pi}
 \operatorname{Re}\int_0^\infty
 \frac{M_3(it)-hM_0(it)}{d(it)^2}\,dt . \tag{11}
$$
Here $t/2$ is the frequency conjugate to the slope and the convolution is evaluated at twice the length. The two frequency signs cancel the factor $1/2$ in the change of variable.

To bound the tail put $A(t)=d(it)$, $B=|A|^2$, $J=-\operatorname{Im}(A'\overline A)$. Then $A''=-itA/2$, $B''=2|A'|^2$, $J'=tB/2$, $B'''=2tJ$. Since $J(0)>0$, $B^{(4)}\ge t^2 B$ for $t\ge0$. The first three initial derivatives of $B$ are nonnegative. Iterating twice gives
$$
 B(t)\ge B(0)t^{12}/(3\cdot4\cdot5\cdot6\cdot9\cdot10\cdot11\cdot12).
$$
This also proves absolute integrability for Fourier inversion and Fubini in (11). With numerator bounded by $M_3(0)+hM_0(0)$, the absolute integral beyond 32 is less than $10^{-10}$.

### Certificate

The spatial integrals in $M_k$ require no quadrature. Each $f_i$ is a linear combination of $f,f_x$ with polynomial coefficients in $x$. The script differentiates numerator and denominator in (10) separately, using $d''(z)=zd(z)/2$, then applies the product rule to $df=d(z+2x)$. In particular the first derivative of the numerator divided by $d$ is $f_x/2$. For higher derivatives of the numerator use $N^{(j+2)}=(x+z/2)N^{(j)}+(j/2)N^{(j-1)}$ with the last term omitted at zero. The denominator obeys the same rule at $x=0$.

Write $U_j,V_j,W_j$ for the integrals over $[a,\infty)$ of $x^j$ times $f^2,ff_x,f_x^2$ respectively, with no conjugation. Put $b=f(z,a)$, $g_0=f_x(z,a)$, $D_0=g_0^2-(4a+2z)b^2$. Starting with $U_0=D_0/4$, $V_0=-b^2/2$, use
$$
 \begin{aligned}
 B_j&=-a^j b g_0-j V_{j-1},\\
 U_{j+1}&=\frac{a^{j+1}D_0+(j+1)(B_j-4zU_j)}{8j+12},\\
 W_j&=B_j-4U_{j+1}-2zU_j,\qquad
 V_{j+1}=-(a^{j+1}b^2+(j+1)U_j)/2 .
 \end{aligned}
$$
Omit $j V_{j-1}$ at zero. These follow by integrating the derivatives of $f^2$, $ff_x$ and $f_x^2-(4x+2z)f^2$ against powers of $x$. The last derivative is $-4f^2$. The Airy decay removes the boundary terms at infinity.

Run `python3 oracle/sim/constc/chord.py` with `python-flint==0.9.0`. Complex ball integration of the meromorphic integrand on $[0,32]$ gives real part in $(0.67329351,0.67329353)$. The tail bound, (11) and (7) give $K_*<1.65712$ and hence $C>0.125759$.


