### Increasing the derivative cost on long bins

**Proposition (Computer-assisted).** Under the hypotheses of (5),
$$
 \liminf_{L\to\infty}(R_L+3.18\,Em/L)>1.96394 .
$$
Thus $R_L\le0.8255+o(1)$ along a subsequence forces
$\liminf Em/L>0.358$ there. [The checker](../sim/homogeneous/check-bin-response.py)
uses rational bounds. No human has read this.

In the proof of (5), replace $t,s,c$ by $0.44,1.42,0.648$ and the width
$2.8$ in the multiplier by $2.9$. Use $u=t$ for lengths $l\le4.24$
and $u=1.55$ for $l>4.24$ in the two applications of Young's inequality
on each bin. The same $c$ on every bin still cancels the integral of
$c h'$. This gives $F_u(l)$, the formula for $F$ above with $u$ in
place of $t$, and charges $u\|h'\|_I^2$. Put $M=0.338$. The extra
charge is at most
$$
 (u-t)M^2 l+(1.55-t)\int_I (h'^2-M^2)_+ .
$$
The second term can be summed over all bins. Thus we can afford the
larger cost on long bins even when those bins depend on the noise.

The limiting variance of $h'$ is
$\sigma^2=\pi^{-1}\int\omega^2\alpha^2\,d\omega$. For $Z$ standard
normal and $z=M/\sigma>2.21$, the limiting charge before multiplication
by $1.55-t$ per length is
$$
 E(\sigma^2 Z^2-M^2)_+
 =2\sigma^2[z\varphi(z)+(1-z^2)\bar\Phi(z)]
 \le 4\sigma^2 z\varphi(z)/(1+z^2)=:C .
$$
The inequality uses the lower Mills bound. The checker bounds $C$
above by evaluating the decreasing factor at $2.21$ and using
$\varphi(0)<0.399$. As in (5), the Bernstein checks give
$$
 F_u(l)-(u-t)M^2+3.18/l+1_{\{l\le7.09\}}T(l)
 -A_0-(1.55-t)C>1.96394
$$
with uniform slack. The three intervals end at $4.24,7.09,\infty$,
with 80, 60 and 12 panels respectively. On the last interval use
the reciprocal coordinate as before.
