## 3a. Two bounds from smoothing the path

**Paper.** Written by an AI agent. No independent referee has checked this section and no human has read this. The bounds are analytic.

**Proposition.** For standard Brownian motion, with finite partitions and the costs above,
$$
  0.11297 < \left(\frac{189}{131072}\right)^{1/3}
  \le C \le \frac34\left(\frac{\log^2 2+\pi^2/12}{16}\right)^{1/3}
  < 0.32509 .
$$

The same smoothing problem works in both directions. For a lower bound, the polygon through the knots must approximate the path if the bins are short. For an upper bound, take the best quadratic smoother and put knots wherever it meets the path.

### Lower bound

For a partition let $v$ interpolate $W$ at its knots. Then $Q=\int v'^2$. Write $D_v=\int_0^T(W-v)^2$. For any $b>0$, even if $v$ is chosen after seeing the path,
$$
 \mathbb E(Q+b^2 D_v)\ \ge\ \sum_{j\ge1}\frac{b^2}{b^2+(j\pi/T)^2}
 = bT/2+O(1).
$$
Indeed, expand in orthonormal cosines. At frequency $k=j\pi/T$ the Brownian coefficient has second moment $1/k^2$ by integration by parts against the sine. Minimize $k^2 v_j^2+b^2(W_j-v_j)^2$ separately, and compare the decreasing sum with its integral.

The key estimate, uniform in the choice of knots, is
$$
 \mathbb E D_v\le 2a\,\mathbb E B+\frac{16T}{7a},\qquad a>0. \tag{*}
$$
At a deterministic time $t$, let $u,w$ be the distances back and forward to the ends of its bin. Extend $W$ to the line. The two paths $X(s)=W(t-s)-W(t)$ and $Y(s)=W(t+s)-W(t)$, $s\ge0$, are independent Brownian motions. Write
$$
 A_X(d)=\sup_{s\ge0}(X(s)-ds),\quad F_X(d)=A_X(d)^2,\quad H=\sqrt{2a}.
$$
For $0<d<H$, the positive part of $v(t)-W(t)$ is at most
$$
 \frac{w A_X(d)+u A_Y(H-d)+Huw}{u+w}
 \le \sqrt{F_X(d)+F_Y(H-d)+a u w}.
$$
The last step uses Cauchy–Schwarz with weights $w,u,\sqrt{2uw}$. The estimate holds for **all** $u,w$, so the random choice of the bin causes no conditioning. Take the infimum over $d$. For the negative part use $-X,-Y$. Only one sign needs the term $auw$. Its integral is $2aB$.

To compute the mean of the infimum, $F_X$ is decreasing, convex and locally absolutely continuous. Put $Z_X(d)=-F_X'(d)$ where it exists. The identity
$$
 \inf_{0<d<H}\{F_X(d)+F_Y(H-d)\}
 =F_X(H)+F_Y(H)+\int_0^H\min\{Z_X(d),Z_Y(H-d)\}\,dd
$$
follows by writing the two decreases as integrals. The smaller derivative magnitude switches from the $Y$ term to the $X$ term at the minimum, since $Z_X$ is decreasing and $Z_Y(H-d)$ increasing.

By Brownian scaling $Z_X(d)$ has law $d^{-3}Z$ at each fixed $d$, where $Z=2M\tau$ for the maximum $M$ of $X(s)-s$ and its time $\tau$. The maximum is unique almost surely, and maximizers for nearby positive drifts stay in a common compact interval, giving the derivative. For independent copies $Z_1,Z_2$, Tonelli thus reduces the integral in expectation to the mean of
$$
 \int_0^H\min\{Z_1/d^3,Z_2/(H-d)^3\}\,dd
 =\frac{(Z_1^{1/3}+Z_2^{1/3})^3-Z_1-Z_2}{2H^2}.
$$
Only the one-time laws are used. The two derivatives need not be constant multiples of $d^{-3}$ along a path.

Here $M$ is exponential of rate 2 and
$$
 \mathbb E Z^p
 =2^{-p}\frac{\Gamma(2+p)\Gamma(1+3p)}{\Gamma(2+2p)},\qquad p\ge0 .
$$
For details, the joint density in $m,s>0$ is twice the first passage density
$m\exp(-(m+s)^2/(2s))/\sqrt{2\pi s^3}$ of drift $-1$ to $m$ (reflection and exponential tilting). To see the factor two, integrate a bounded continuous test function of $m$ and its first passage time over $(M-\varepsilon,M)\cap(0,\infty)$ and divide by $\varepsilon$. On each path this tends to the test function at $(M,\tau)$. At first passage the chance of a further maximum below $\varepsilon$ is $1-e^{-2\varepsilon}$ by the strong Markov property. This gives the density by dominated convergence. Substitution $m=xs$ in its moment integral gives the displayed formula by the gamma and beta integrals and duplication.

In particular $\mathbb E Z^{1/3}\mathbb E Z^{2/3}=3/7$. The expected infimum for one sign is $(1+3\cdot3/7)/H^2=8/(7a)$, proving (*). Now take $b^2=1/(2a)$ and use measurable partitions within 1 of the optimum. Division by $T$ and passage to the limit give
$$
 C\ge\frac{1}{2\sqrt{2a}}-\frac{8}{7a^2}.
$$
Maximize at $a^{3/2}=64\sqrt2/7$.

### Upper bound

On the whole line let $g$ be the convolution of $W$ with $e^{-|x|/h}/(2h)$, $h>0$. On $[0,T]$ take the zero set of $R=W-g$ and both endpoints. As in section 2 use increasing finite subsets dense in the zero set. For the **free** cost every charged chord joins points of $g$, so by Cauchy–Schwarz $Q_{\rm free}\le\int_0^T g'^2$. The free and pinned limits agree by section 1.

Here $g'$ is white noise convolved with the same kernel, so $\mathbb E g'^2=1/(4h)$. The residual is white noise convolved with $\operatorname{sgn}(x)e^{-|x|/h}/2$, by integration by parts. Thus $R$ is stationary Gaussian, with variance $h/4$ and correlation $(1-z)e^{-z}$ at separation $hz$. For $z\ge0$ this is at most $e^{-2z}$.

By Slepian's inequality the chance of staying on one side of zero over an interval of length $hz$ is at most that for a stationary Ornstein–Uhlenbeck process of correlation $e^{-2z}$ in scaled time. Apply the comparison on finite dense grids to each sign and use continuity. The comparison process has the representation $e^{-2z}B(e^{4z})$ with $B$ a standard Brownian motion. By reflection its probability of keeping either sign from 0 to $z$ is $(2/\pi)\arcsin(e^{-2z})$.

On each gap $I$, $|I|^3/12=\frac12\int_{s<t\,\in I}(t-s)\,ds\,dt$. Thus the limiting expected cubic cost per time is at most
$$
 h^2 D,\qquad D=\frac1\pi\int_0^\infty z\arcsin(e^{-2z})\,dz
 =\frac1{8\pi}\int_0^{\pi/2}\log^2(\sin x)\,dx
 =\frac{\log^2 2+\pi^2/12}{16}.
$$
The first equality of integrals follows by exchanging the order of integration, and the last evaluation by differentiating the beta integral for $\sin^p x$ twice at $p=0$. Minimize $1/(4h)+h^2D$ at $h^3=1/(8D)$. This proves the upper bound.

