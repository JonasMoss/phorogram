### A lower estimate for the weight

For $0<t\le4$ put $\eta(t)=0.840+0.096t$ and $x=t\sqrt{2+t\eta(t)}$. Tilt the excursion law by $\exp(-x^2 V/2)$ and denote the resulting expectation by $\mathbb E_x$. The three-dimensional bridge representation gives the norm of three independent centered Gaussian bridges of covariance $K_x=(-d^2/ds^2+x^2)^{-1}$ with Dirichlet endpoints. The normalizing integral is $(x/\sinh x)^{3/2}$ by the sine eigenvalues and Euler's product. Write $G=K_0$. Since $(Ge)'=D-Z$, integration by parts gives $J=\langle e,Ge\rangle$. With $l=\min(s,u)$ and $v=1-\max(s,u)$ the kernel of the quadratic form $A^2+tJ+tD^2/(1+t/4)$ is
$$
 1+tG(s,u)+\frac{t(1/2-s)(1/2-u)}{1+t/4}
 =\frac{(2+tl)(2+tv)}{4+t}.
$$
Thus for any upper bound $M$ on the tilted mean of this form, Jensen applied to the remaining exponential in (1) gives
$$
 f(t)\ge \frac{(x/\sinh x)^{3/2}}{\sqrt{1+t/4}}\,
 \exp\left(t+\frac{t^3}2\left[\eta(t)\frac{3(x\coth x-1)}{2x^2}-M\right]\right).
 \tag{4}
$$
Here $\mathbb E_x V=3\operatorname{tr}K_x=3(x\coth x-1)/(2x^2)$ by integration of the diagonal.

Put $S(y)=\sinh(xy)/x$, with $S(y)=y$ at $x=0$. Then $K_x(s,u)=S(l)S(v)/S(1)$. Write $\sigma(s)=\sqrt{K_x(s,s)}$ and $\rho=K_x(s,u)/(\sigma(s)\sigma(u))$ at interior times. For $z=1-8/(3\pi)$,
$$
 \mathbb E_x[e(s)e(u)]\le P_x(s,u)
 :=3\sigma(s)\sigma(u)(1-z+z\rho^2).
$$
Indeed the norm of a standard normal triple has mean $\sqrt{8/\pi}$ and variance $3z$. Its centered Hermite expansion contains only even degrees $j\ge2$. The covariance multiplies the squared coefficients by $\rho^j\le\rho^2$. We may therefore take
$$
 M=\frac{4A_x+2tB_x+t^2D_x}{4+t},\qquad
 (A_x,B_x,D_x)=\int_{[0,1]^2}P_x(s,u)\,(1,l+v,lv)\,ds\,du .
 \tag{4a}
$$

Each of these three integrals is convex in $x^2$. The diagonal of $K_x$ is log-convex in $x^2$ by the sine expansion and $1/y=\int_0^\infty e^{-ry}\,dr$. For $s\le u$, $\rho^2$ is the product of $S(s)/S(u)$ and $S(1-u)/S(1-s)$. Each ratio $S(b)/S(c)$ with $0<b\le c$ is log-convex in $x^2$ by Euler's product, since
$\log(1+\alpha x^2)-\log(1+\beta x^2)$ is convex in $x^2$ for $0\le\alpha\le\beta$. This proves convexity of $P_x$ and the integrals. Between tabulated values of $x^2$, linearly interpolate the upper bounds.

For the table, split the unit interval at $j^2/(2m^2)$ for $0\le j\le m$ and the reflected points, with $m=96$. On distinct cells in the order $s<u$, use
$$
 \sigma(s)\sigma(u)\rho^2=H(s)H(1-u),\qquad
 H(y)=\sqrt{\frac{S(y)^3}{S(1-y)S(1)}} .
$$
Thus each rectangle needs only the integrals of $\sigma,H$ against $1,y$ on a cell or its reflection. The function $\sigma$ is concave since its square is concave. Bound its weighted integral by the weight mass times its value at the weighted mean. The function $H$ is convex as a product of positive increasing convex factors, so integrate its secant as an upper bound. The cell ending at one never needs $H$. For a pair of points in the same cell use $P_x\le3\sigma(s)\sigma(u)$ and replace $l,v$ by $s,1-u$, both upper bounds. This again gives products of one-dimensional integrals. Reflection and prefix sums suffice to add all the rectangles.

### Certificate

Take $b_0=4(29/32)^2$ and subtract $b_0^2/12$ using the unit mass in (1). Thus
$$
 b\le\frac{b_0^2}{12}+\int_0^{14}(t^2-b_0^2)\frac{f(t)}{12\pi\sqrt t}\,dt+\frac{63}4e^{-20}.
$$
Use (4) for the subtractions here and in (3), and (5) for the addition. For both subtractions use $t=4s^2$ and $2^{19}$ equal cells of $[0,1]$. Stop the first sum at $s=29/32$ and omit the first two cells in both sums, where the subtractions are nonnegative. Tabulate (4a) at $s=j/512$ for $0\le j\le512$. On each fine cell the factors $x/\sinh x$ and $\operatorname{tr}K_x$ decrease, so use the right endpoint for their lower bounds. For the addition use $t=b_0+(14-b_0)s$ on $2^{16}$ equal cells. Arb balls enclose the remaining operations over each whole cell. The certificate gives $b<0.062483$ and $q<0.219699$. The unrounded bounds give $C<0.273048$ before any internal split.
