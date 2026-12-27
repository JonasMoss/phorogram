### A lower estimate for the weight

For $0<t\le4$ put $\eta(t)=0.840+0.096t$ and $x=x(t)=t\sqrt{2+t\eta(t)}$. We will show
$$
 f(t)\ge \frac{e^t}{\sqrt{1+t/4}}\left(\frac{x}{\sinh x}\right)^{3/2}.\tag{4}
$$
Tilt the excursion law by $\exp(-x^2 V/2)$. By the three-dimensional bridge representation this gives the norm of three independent centered Gaussian bridges of covariance $K_x=(-d^2/ds^2+x^2)^{-1}$ with Dirichlet endpoints. The normalizing integral is $(x/\sinh x)^{3/2}$ by the sine eigenvalues and Euler's product. By Jensen applied to the remaining exponential in (1), it suffices to show under this tilted law that
$$
 \mathbb E_x\left[A^2+t\int Z^2\right]\le\eta(t)\mathbb E_x V ,
$$
since $J+D^2=\int Z^2$. The linear function $\eta$ is chosen to majorize this ratio on the required interval.

Write $\sigma_s^2=K_x(s,s)$, $r=\int\sigma_s^2\,ds$, $z=1-8/(3\pi)$. Then $\mathbb E_x V=3r$. The mean and variance of the norm of a standard Gaussian triple are $\sqrt{8/\pi}$ and $3z$. At two interior times $s,u$ with coordinate correlation $\rho=K_x(s,u)/(\sigma_s\sigma_u)$,
$$
 0\le\operatorname{Cov}_x(e(s),e(u))\le3z\sigma_s\sigma_u\rho^2 .
$$
Indeed the centered norm is even. Its Hermite expansion has only degrees $j\ge2$, all even, and the covariance multiplies the squared coefficients by $\rho^j$. By the arithmetic-geometric mean inequality on $1/\sigma_s^2,1/\sigma_u^2$, the integral of the covariance over both times is at most $3zH$, where
$$
 H=\int_0^1\frac{\int_0^1 K_x(s,u)^2\,du}{K_x(s,s)}\,ds.
$$

For the mean function, the map $e\mapsto Z$ satisfies $\int Z^2\le V/\pi^2$ by extending $Z$ antiperiodically to a mean-zero function of period two. For the centered part, use the kernel $1/4-|s-u|/2$ of the quadratic form $\int Z^2$ (integrate the two factors $\mathbf1_{s\le v}-1/2$ and $\mathbf1_{u\le v}-1/2$ over $v$). The covariance is nonnegative, so this kernel can be bounded above by $1/4$. Thus the sufficient inequality after division by 3 is
$$
 (1-z)\left[(\int\sigma_s\,ds)^2+tr/\pi^2\right]+z(1+t/4)H\le\eta(t)r .\tag{4a}
$$

Here are details of the interval check for (4a). The diagonal of the Dirichlet Green kernel and its integral are
$$
 \sigma_s^2=\frac{\cosh x-\cosh(x(2s-1))}{2x\sinh x},\qquad
 r=\frac{x\coth x-1}{2x^2}.
$$
The integrand in $H$ equals $-\partial_{x^2}\log K_x(s,s)$ by differentiating the resolvent. Hence
$$
 H=\frac{\coth x+1/x-2\int_0^1 s\coth(xs)\,ds}{2x}.
$$
The quantities $\sigma_s^2,r,H$ all decrease in $x$. For the last, the diagonal is log-convex in $x^2$ as a positive mixture of exponentials by the sine expansion and $1/y=\int_0^\infty e^{-vy}\,dv$. At $x=0$ the diagonal is $s(1-s)$, $r=1/6$ and $H=1/18$.

On each of $8192$ equal intervals $[a,b]$ in $[0,4]$ use $x(a)$ and the multiplier $t=b$ on the left of (4a), and $\eta(a)r(x(b))$ on the right. Bound $\int\sigma_s\,ds$ above by summing $\sqrt{|I|\int_I\sigma_s^2\,ds}$ over intervals with endpoints $j^2/(2m^2)$ for $0\le j\le m$ and their reflections around $1/2$, with $m=16$. Integrate the diagonal exactly on each. In $H$, use the lower midpoint sum on $m$ equal intervals for $s\coth(xs)$, convex since $y\coth y\ge1$ for $y>0$. All interval checks pass.

