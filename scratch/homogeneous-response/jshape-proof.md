
## 8. Averaging on the jump plateaux

**Theorem (Computer-assisted).** Under the hypotheses of §7 the limiting
lower mean risk per length exceeds $0.8255$ at every floor
$\delta\ge 2.539$ and every fixed price $\lambda\ge0$.

The difference across a unit interval is constant on a unit interval
around each cut. A test field for that difference therefore costs only
the square of its average on each such plateau. We invert the unit
average as in §6 to compute the cost on the selected plateaux. In the
gaps between plateaux the moving average of the error has a known
slope, which gives a second contribution.

### A square on the gaps

Use $d=2.539$ as unit of length, with slope $t=d^{3/2}$ and risk per
length multiplied by $d$. Write $g$ for the rescaled fitted height,
$e=g-tx$ for its periodically continued error, $M$ for centred unit
averaging and $D$ for the centred difference at lag one. Include the
seam as a cut. The two measurements of §7 give
$$
 L^{-1}E\|e\|^2=t^2/12+
 L^{-1}E\big[\|Me\|^2+\|Dg-t\|^2/6\big].
$$
Use the notation of §7 with reference width one,
$p=0.9 b_1^2+0.1 b_2^2$, $H$ the corresponding filtered noise and
$U_l,V_l,U,V$ as there. For $F=M(e-H)$ the response estimate gives
$$
 L^{-1}E\|Me\|^2\ge\int(2U_l-U)\,d\nu+L^{-1}E\|F\|^2-o(1).
$$
On a gap of length $s=l-1$, with coordinate $v$ about its centre,
$F'=-t-DH$. Take $q=2.505$, $h=4.08$, $a=h/5$ and
$w=q/(1+as^2)$. Test $F^2$ against $-wv$ and integrate by parts.
With $j=w(s^2/4-v^2)$ this gives
$$
 \int_{\rm gap} F^2
 \ge \int_{\rm gap} [j(t+DH)-w^2v^2],\qquad
 j(t+DH)\ge qj-hj^2/2-(q-t-DH)_+^2/(2h).
$$
Pay the negative part over the whole circle. Since $DH$ has limiting
variance $6V$, for a standard normal $Z$ we obtain
$$
 L^{-1} E\|F\|^2\ge\int A_l\,d\nu-K-o(1),\qquad
 A_l=\frac{q^2(l-1)^3}{12l(1+a(l-1)^2)},\quad
 K=\frac{E(q-t-\sqrt{6V}Z)_+^2}{2h}.
$$

### A square on the plateaux

Write $\rho=0.99$, $u=\omega/(\pi\rho)$ and take the multiplier
$m=0.803+0.136u^2-0.604u^6$ on $0< u\le1$, zero elsewhere. Let
$Y=c+D m W'$ with $c=4.115$, where $m$ acts on the circle in the
same way as $p$. Set $x=\omega/2$, $b(x)=\sin(x)/x$,
$P=4\sin^2(x)$ and
$$
 T_l=2\langle P m b_l^2\rangle,\qquad B=\langle P m^2 b(x)^2\rangle .
$$
The response estimate with multiplier $Pm/4$ gives
$2E\langle Dg,Y-c\rangle/L\ge\int T_l\,d\nu-o(1)$.
As in §6 let $Q=M^{-1}[(MY)^2]$, which exists since $2\pi\rho<2\pi$.
On each unit plateau $I$ centred at a cut $y$, $Dg$ is constant.
Completing the square against $MY(y)$ gives
$$
 \int_I (Dg)^2\ge2\int_I Dg\,Y-(MY(y))^2=2\int_I Dg\,Y-\int_I Q .
$$
On the gaps $Dg=0$. Use $\int Dg=tL$, $E Q=c^2+B+o(1)$ and charge
$r^2$ per unit of gap with $r=2.143$. Thus
$$
 L^{-1}E\|Dg-t\|^2\ge
 \int [T_l-B-(t-c)^2+r^2(1-1/l)]\,d\nu
 -E(r^2-Q(0))_+-o(1).
$$

To bound the last expectation, let $\mu$ have density
$\pi e^{-\pi s}/(1+e^{-\pi s})^2$ on the real line. Its moment
generating function is $1/b(x)$ for $|x|<\pi$ by the beta integral
and Euler reflection. Write
$$
 MY(v)=c+\sum_i w_i[\xi_i\cos(\omega_i v)+\eta_i\sin(\omega_i v)],
 \qquad w_i=\sqrt{2/L}\sqrt{P_i}\,m_i b(x_i)
$$
for independent standard normals over the positive frequencies of
the band. Multiplication by $1/b(x_i\pm x_j)$ on sum and difference
frequencies gives
$$
 Q(0)=\int \left(c+\sum_i w_i\xi_i\cosh(sx_i)\right)^2d\mu(s)
       -\int\left(\sum_i w_i\eta_i\sinh(sx_i)\right)^2d\mu(s).
$$
Put $x_0=0.4\pi$, $f_x(s)=b(x)\cosh(sx)-1$ and
$$
 R(x)=\frac{\langle f_x,f_{x_0}\rangle_\mu}{\|f_{x_0}\|_\mu},
 \qquad
 \langle f_x,f_y\rangle_\mu=
 \frac{b(x)b(y)}2\left(\frac1{b(x+y)}+\frac1{b(x-y)}\right)-1 .
$$
Each $f_x$ is centred. Project the first square onto the unit vector
$(1-z f_{x_0}/\|f_{x_0}\|_\mu)/\sqrt{1+z^2}$, $z=0.375$.
For the second square replace the quadratic form by its trace times
one squared normal inside the expected positive part, an upper bound
by Jensen as in §6. The two sets of normals are independent. Taking
limits by Riemann sums and Gaussian domination gives
$$
 \begin{aligned}
 J&=\tfrac12\langle Pm^2b(x)^2(1/b(2x)-1)\rangle,\qquad
 S=\langle Pm^2(1-zR(x))^2\rangle/(1+z^2),\\
 \limsup E(r^2-Q(0))_+&\le C
 =E\left[r^2+J X^2-\left(c/\sqrt{1+z^2}+\sqrt S Z\right)^2\right]_+
 \end{aligned}
$$
with independent standard normals $X,Z$.

### Checking all lengths

The [rational checker](../sim/homogeneous/check-jump-plateau.py)
verifies that for every $l\ge1$ the following integrand exceeds
$0.8255d$ with uniform slack:
$$
 t^2/12+2U_l-U+A_l-K+
 [T_l-B-(t-c)^2+r^2(1-1/l)-C]/6 .
$$
It encloses $B,J,S$ on 16,384 equal frequency panels by interval
arithmetic and uses the two-normal integration of §6 at step $1/64$.
For $K$ it rounds $(t-q)/\sqrt{6V}$ down to a multiple of $10^{-4}$
and integrates the quadratic on the normal tail. For $T_l$ use
$b_l^2=2(1-\cos(l\omega))/(l\omega)^2$ with the upper Taylor bound
of degree 80 on cosine. Integrate the coefficients using the degree
38 cosine series in $P=2-2\cos(\omega)$ with the next term as error.

On $[1,6]$ use these estimates at mesh points of step $1/200$. For
the actual integrand, bound the interpolation error by the step
squared times a second derivative bound divided by eight. The
triangular representation gives $|\partial_l^2 b_l^2|\le\omega^2/6$.
Hence $|2U_l''|\le 8/6$ using $\omega^2 b_1^2=P\le4$ and
$\langle p\rangle\le1$, and $|T_l''|\le80/6$ by the frequency cutoff.
For $A_l$ use the product of $s/(1+s)$ and $s^2/(1+as^2)$ times
$q^2/12$. The function $s^2/(1+as^2)$ and its first two derivatives
have absolute bounds $1/a,1/\sqrt a,2$. For $l\ge6$ drop $T_l\ge0$,
use $U_l\ge1/l-1/l^2$ by §7 and
$A_l\ge q^2(1-1/l-36/(25al^2))/(12a)$.
