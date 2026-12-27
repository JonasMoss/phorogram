### A test at a possible minimiser

**Corollary (Paper).** Let $(d,\lambda)$ attain the
[minimum risk](#hindsight-over-all-widths-and-prices). Then
$$
 P_d+2dP_{dd}=3\lambda\mu_d,\qquad
 \partial_d(d\mu)\ge0 .
$$
The second inequality is strict if $\lambda>0$. Consequently to
prove $K_*>r_*$ it suffices to prove $P-2dP_d+3\lambda\mu>3r_*$
on the pairs satisfying these conditions and $P+3\lambda\mu<3r_*$.
No human has read this.

Differentiate (D) in the floor at the minimum for the first equality.
For the second, integrate $P_\lambda=-\mu$ in price, then
differentiate in $d$ using the joint continuity just proved.
For $b>a\ge0$ we obtain at fixed $d$
$$
 R(d,b)-R(d,a)=\frac23\int_a^b \partial_d(d\mu(d,p))\,dp
                 +\int_a^b p\,d_p\mu(d,p).
$$
This is integration by parts for the continuous decreasing count.
At $a=\lambda$ the left side is nonnegative and the last integral
is at most $-\lambda(\mu(d,\lambda)-\mu(d,b))$. Divide by
$b-\lambda$ and let $b$ decrease to $\lambda$, using the linear
lower bound on the count drop when $\lambda>0$.
This needs no price derivative of the count.
