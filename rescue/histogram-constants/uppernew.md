## 3b. The cost between successive contacts

**Computer-assisted.** $C<0.280$. Written by an AI agent. No human has read this. The [interval calculation](../sim/constc/excursion.py) checks the final one-dimensional integrals.

Use the same exponential smoother as in section 3a. That argument overpays twice. It bounds gap lengths by comparison with another process, and charges the energy of the entire smoother even though only its chords are used. We can compute both costs from the law of the gap containing a fixed time.

### A stationary process and one gap

Start at scale $h=1$. Write $R=W-g$ and $U=-g'$. In law this stationary Gaussian pair solves
$$
 dU=R\,dt,\qquad dR=dB-(2R+U)\,dt
$$
for a Brownian motion $B$ in the forward filtration. Indeed $U'=R$ by the smoothing equation and the convolution kernels give independent $U_0,R_0$ of variance $1/4$. The stationary solution of the displayed stable system has the same covariance matrix at zero (by the covariance equation), and covariance $(1+|t|)e^{-|t|}/4$ for $U$, as does the convolution. This identifies the process and its derivative. The driving noise $B$ here need not be the original $W$. Time reversal changes the sign of $U$ if $R$ is kept fixed, by the same covariances.

Write $L$ for the length of the gap of $\{R=0\}$ containing zero, and $\bar U$ for the mean of $U$ over this gap. Both ends are finite by the persistence estimate of section 3a. Put
$$ b=\mathbb E L^2/12,\qquad q=\mathbb E\bar U^2. $$
Over every complete gap the noise of the chord equals the integral of the squared gap mean. End gaps have free noise and truncating a gap only lowers its cubic cost per time. Thus stationarity, finite approximation as in section 2 and Brownian rescaling give
$$ C\le h^2 b+q/h,\qquad C\le 3(bq^2/4)^{1/3}. $$
For the finite approximation, charged chords cost at most $\int g'^2$ in total. Their contributions on each fixed complete gap converge to the chord cost. The rest is bounded by the energy outside finitely many such gaps between the first and last hits, arbitrarily small since the zero set is null by Fubini. The two boundary chords are free.

### The exact weight

For a standard positive Brownian excursion $e$ of duration one put
$$
 A=\int_0^1 e,\quad V=\int_0^1 e^2,\quad Z(s)=\int_0^s e-A/2,\quad
 D=\int_0^1 Z,\quad J=\int_0^1(Z-D)^2 .
$$
The law of $L$ and of $|R|$ in its gap, rescaled in time and height to unit Brownian scale, is
$$
 \frac{dt}{\pi\sqrt t}\,w(t,e)\,\mathbb P_{\rm exc}(de),\qquad
 w(t,e)=\frac{e^t}{\sqrt{1+t/4}}\exp\left(-t^2 V-\frac{t^3}2 A^2
 -\frac{t^4}2\left[J+\frac{D^2}{1+t/4}\right]\right).
 \tag{1}
$$
Moreover
$$
 \mathbb E(\bar U^2\mid t,e)=\frac1{4+t}+\frac{t^3 D^2}{(1+t/4)^2}.\tag{2}
$$

**Derivation.** Conditional on $R_0=x>0,U_0=y$ the two halves are independent by the Markov property. Stop each on first hitting zero. Compare to independent Brownian paths from $x$ using Girsanov. On a forward half of length $v$ the log likelihood relative to Brownian motion, with $U$ recovered by integration, is
$$
 -\int(2R+U)\,dR-\tfrac12\int(2R+U)^2
 = x^2+v+xy-\int R^2+y^2-U_v^2-\tfrac12\int U^2 .
$$
This follows by Itô's formula. Localize first at bounded times and bounded coordinates, and exhaust the stopped paths by these events. On the backward half start with $-y$. Multiplying by the initial density $2e^{-2x^2-2y^2}/\pi$ cancels all terms at zero. With lengths $s,t-s$ the remaining exponent is
$$
 t-\int R^2-U_{\rm left}^2-U_{\rm right}^2-\tfrac12\int U^2 .
$$
Both integrals now cover the entire gap. For fixed gap path replace $y$ by the average $m$ of the two endpoint values of $U$ (Jacobian one). Thus $U=m+t^{3/2}Z$ on the rescaled gap. Completing the square in $m$ gives the factor $\sqrt{2\pi/(4+t)}$, the exponential in (1) and a conditional Gaussian gap mean with variance $1/(4+t)$ and mean $t^{3/2}D/(1+t/4)$. A negative gap reverses this mean.

For the two Brownian reference paths the first-passage densities are $f_s(x)=xe^{-x^2/(2s)}/\sqrt{2\pi s^3}$ and $f_{t-s}(x)$. Their product integrates over $x>0$ to $1/(2\sqrt{2\pi}\,t^{3/2})$. Normalized, their joined path is a duration-$t$ Brownian excursion. Indeed the product normalized in $x$ is its Maxwell density at $s$ (the norm of a three-dimensional Brownian bridge), and the two conditional halves have the first-passage bridge laws. This last fact follows by using the killed Brownian transition density between interior times and taking the two endpoints down to zero, since the inward endpoint derivative of the killed kernel is $2f_s(x)$. Integrating $s$ from 0 to $t$, including both signs and the Gaussian factor above, yields (1). In particular the measure already has mass one. It is the law seen from a typical time.

### Noise

Under the conditional excursion law in (1), $D=\int_0^1(1/2-s)e(s)\,ds$ is centered by time reversal. Its second moment is at most
$$
 \min\left\{\frac1{720},\frac1{24t^2}\right\}.
$$
Here is a justification of the Gaussian variance comparison used here. Start with a scalar Brownian bridge from $\varepsilon$ to $\varepsilon$ and condition it to be positive, then let $\varepsilon\downarrow0$. Tilt by the exponential in (1). All the subtracted terms are positive semidefinite quadratic forms. Keeping only $t^2V$ gives a Gaussian reference with covariance $K_{\sqrt2t}=(-d^2/ds^2+2t^2)^{-1}$ with Dirichlet boundary conditions. The remaining factor and positivity restriction are log-concave. By the Brascamp–Lieb variance inequality, the variance of the linear functional is bounded by that under this Gaussian reference. To apply the finite-dimensional result, impose positivity on nested finite grids and approximate the remaining squares by positive weighted Riemann sums of squares of linear forms. For instance use $\int Z^2-(\int Z)^2$ with weights summing to one for $J$. Convex constraints follow by smooth convex penalties. Take limits by continuity and domination for fixed $\varepsilon$. Positive bridges converge to excursion as in [the excursion note](parabolic-excursions.md), and the tilt is bounded and continuous for fixed $t$. Use lower semicontinuity for the second moment, with mean zero throughout. Finally bound the covariance first by $K_0$ and then by $(2t^2)^{-1}I$. The quadratic forms on $1/2-s$ are $1/720$ and $1/(24t^2)$ respectively.

In (2) the second estimate makes the conditional mean square at most $1/4$ at every length. With $f(t)=\mathbb E_{\rm exc} w(t,e)$, using the first estimate on $[0,4]$ yields
$$
 q\le\frac14-\int_0^4\left(\frac14-\frac1{4+t}-\frac{t^3}{720(1+t/4)^2}\right)\frac{f(t)}{\pi\sqrt t}\,dt .\tag{3}
$$

### A lower estimate for the weight

Write $z=1-8/(3\pi)$ and $x=t\sqrt{2+(1-z)t+t^2/\pi^2}$. Then
$$
 f(t)\ge \frac{(x/\sinh x)^{3/2}}{\sqrt{1+t/4}}\,
 \exp\left(t-\tfrac12 zt^3 a(x)\right),\qquad
 a(x)=\frac3{x^2}\left(1-\frac2x\tanh(x/2)\right).\tag{4}
$$
To see this, tilt the excursion law by $\exp(-x^2 V/2)$. By the three-dimensional bridge representation this gives the norm of three independent centered Gaussian bridges of covariance $K_x=(-d^2/ds^2+x^2)^{-1}$ with Dirichlet endpoints. The normalizing integral is $(x/\sinh x)^{3/2}$ by the sine eigenvalues and Euler's product. Use Jensen on the remaining exponential, writing $\mathbb E_x$ for tilted expectation.

First, $J+D^2=\int Z^2\le V/\pi^2$ by extending $Z$ antiperiodically to a mean-zero function of period two. Next
$$
 \mathbb E_x A^2\le (1-z)\mathbb E_x V+z a(x).
$$
Indeed the mean and second moment of the norm of a standard Gaussian triple are $\sqrt{8/\pi}$ and 3. At two times, with coordinate standard deviations $\sigma_s,\sigma_u$ and correlation $\rho\ge0$, the covariance of the norms is at most $(3-8/\pi)\sigma_s\sigma_u\rho$ by the Gaussian maximal correlation inequality (expand in Hermite polynomials, with factors $\rho^j$ for $j\ge1$). Integrate, bounding the squared integral of the mean by its integrated square. The kernel term gives $a(x)=3\langle 1,K_x1\rangle$ by solving the Dirichlet equation. In particular $a(x)\le a(0)=1/4$. The chosen $x$ now cancels the coefficient of $\mathbb E_x V$, proving (4).

### Long gaps

Set $u=t/\sqrt8$, $d=t^2(u\coth u+t/2)$, $p=t^{3/2}(1+t)$ and $v=(p^2/2)^{1/3}$. For $2\le t\le14$,
$$
 f(t)\le \frac{\sqrt{2\pi}\,p}{\sqrt{1+t/4}}
 \exp(t+p^2/(4d)-2.338v)(1+3e^{-1.562v}).\tag{5}
$$
Indeed $V+(t^2/2)J\ge u\coth(u)A^2$. For a function with endpoint difference $A$ the minimum of $\int (Y'^2+4u^2Y^2)$ is attained at $Y(s)=A\sinh(2u(s-1/2))/(2\sinh u)$ by integration by parts. Apply it to $Z-D$. Thus (1) contains suppression at least $d A^2$. Use $-d A^2\le p^2/(4d)-pA$ and the [excursion area transform](parabolic-excursions.md), $\mathbb E e^{-pA}=\sqrt{2\pi}p\sum_j e^{-a_j v}$, where $\operatorname{Ai}(-a_j)=0$ and the roots are in increasing positive order. Arb checks $a_1>2.338$, $a_2>3.9$. Up to $y\ge3.9$ consecutive roots are at least $\pi/\sqrt y$ apart by the Airy equation and the Dirichlet Poincaré inequality. The count starting from the second root is therefore at most $1+(y-3.9)\sqrt y/\pi$. Integrating against $v e^{-vy}$ gives at most $3e^{-3.9v}$ for $v\ge3$ (use $\sqrt{3.9+r}\le2+r$).

For the remaining tail let $P(s)=\mathbb E(1-s/L)_+$, the probability of no contact on an interval of length $s$ by stationarity and averaging within each gap. Section 3a gives $P(s)\le e^{-2s}$. When $L>14$, $\int_{10}^L s(1-s/L)\,ds\ge L^2/36$. Hence the contribution of those lengths to $b$ is at most $3\int_{10}^\infty s e^{-2s}\,ds=63e^{-20}/4$.

### Certificate

Subtract $4/12$ using the unit mass in (1). Thus
$$
 b\le\frac13+\int_0^{14}(t^2-4)\frac{f(t)}{12\pi\sqrt t}\,dt+\frac{63}4e^{-20}.
$$
Use (4) for the subtractions here and in (3), and (5) for the addition. The script substitutes $t=2s^2$ and $4s^2$ in the two subtractions and $t=2+12s$ in the addition. It encloses each integrand over $2^{16}$ equal subintervals of $[0,1]$ with Arb balls, omitting the first two cells only in the subtractions. Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. This gives $b<0.066611$, $q<0.220747$ and $C<0.280$.


