### What the two squares retain

Write $S=DH$, $Z=c+kS$ with $k>0$, and shift the centred average
to write $f(x)=A(e-H)(x+d/2)$. Completing the two squares gives
$$
 \begin{aligned}
 R_L&\ge dM/6-d^2/12+\int(2U_l-U)\,d\nu
       +L^{-1}E\|f\|^2-o(1),\\
 dM/6&\ge d^2/6+\int(2kV_l-k^2V-(d-c)^2/6)\,d\nu
       +(6L)^{-1}E\|Dg-Z\|^2-o(1).
 \end{aligned}
$$
Here $\int Dg=dL$. The last $d$ units of each bin form a plateau
of $Dg$, with value the jump at the right endpoint. The rest of
that bin is a gap of length $w=l-d$ on which $Dg=0$. The following
estimates hold pathwise before we take any expectations. In particular
we need no independence of the cuts from the Gaussian field.

**The average on a gap.** Fix $0<y<d$ and $h>0$. Use the coordinate
$u$ measured from the gap midpoint. We have $f'=-1-S/d$ there, so
for $z\ge0$, integration by parts gives
$$
 \int_{\rm gap} f^2\ge\int_{\rm gap}(-2zuf-z^2u^2)
  =(2z-z^2)w^3/12+\int_{\rm gap} j S,
 \qquad j=\frac zd(w^2/4-u^2).
$$
Use $jS\ge-yj-hj^2/2-(-y-S)_+^2/(2h)$ and pay the last term
over the entire circle. The integrals of $j,j^2$ are $zw^3/(6d)$
and $z^2w^5/(30d^2)$. Maximising the quadratic in $z$ gives
$z=(1-y/d)/(1+hw^2/(5d^2))$. Thus
$$
 \begin{aligned}
 L^{-1}E\|f\|^2 &\ge \int T_l\,d\nu-o(1),\\
 T_l&=\frac{(1-y/d)^2(l-d)^3}{12l(1+h(l-d)^2/(5d^2))}
     -\frac{E(-y-S)_+^2}{2h}.
 \end{aligned}
$$
For signal slope $t_0>0$ replace $1-y/d$ by $t_0-y/d$, taking
$y<dt_0$, since $f'=-t_0-S/d$. In the constants here and below
use the limiting stationary field, with $S$ of variance $6V$.
The Gaussian covariances converge by the same Riemann sum argument
as above.

**The difference on a plateau.** Put $s=d/2$ and fix $B>0$.
Pair each point $x$ of the first half of a plateau with $x+s$.
The sum of the two squared errors in approximating $Z$ by the
same jump is at least $(Z(x)-Z(x+s))^2/2$. Define
$$
 Y(x)=\min\{B,(Z(x)-Z(x+s))^2/4,(Z(x)-Z(x-s))^2/4\}.
$$
The pair pays for both $Y(x)$ and $Y(x+s)$. Taking the minimum
over both directions removes any dependence on the choice of half.
Consequently we can integrate $Y$ on the whole circle at a cost
of $B$ per unit gap length. On the gaps themselves the squared
error is $Z^2$. Charge $r^2$ there for $0<r<c$ and subtract
$(r^2-Z^2)_+$ everywhere. Since the mean gap fraction is
$\int(1-d/l)\,d\nu$, the result is
$$
 \begin{aligned}
 dM/6&\ge d^2/6+\int F_l\,d\nu-o(1),\\
 F_l&=2kV_l-k^2V+
 \tfrac16\left[(r^2-B)(1-d/l)+E Y-E(r^2-Z^2)_+-(d-c)^2\right].
 \end{aligned}
$$
 
