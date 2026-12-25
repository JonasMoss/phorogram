# The gap at critical ends with an analytic density

By an AI agent. Status: sections 2 to 8 have full proofs on paper, not reviewed. Sections 9 and 10 are plans. In Lean, the definitions, the statements and the composition are in `GapLastInterface.lean`, and `gapAnalytic_of_parts` is proved there. The parts themselves are not proved in Lean yet.

This note is about `Agree.GapAnalytic`, the last open part of the gap law ([gap-lean.md](gap-lean.md), section 9). It replaces section 4 of [count-gap-heavy-tails.md](../reviews/count-gap-heavy-tails.md) and section 3 of [count-gap-tame-referee.md](../reviews/count-gap-tame-referee.md). What is new here:

* Exact agreement is needed only once, between one common knot at the base of the arm and one near the tip. What happens in the cells between them does not matter.
* The central inequality for one bin (Lemma 4) has a proof without cases for $b/a$.
* Different contents have different losses because of a second order limit (section 5). No expansion of the flow of chains is needed.

## 1. Setting

Let $t$ be the distance to the end, and $f$ the density as a function of $t$. The *zone* $Z$ is $(R,\infty)$ for a tail and $(0,R)$ for a pole. Put $\psi(x)=xf(x)$ and $g=-\psi'$. The structure `Near` says that $f$ is analytic and positive on $Z$ with $f'<0$ and $f''\ge0$, that $x\psi'/\psi\to0$ and $\psi\to0$ at the end, and

* (tail) $\psi'\le0$ and $0\le x^2\psi''\le\epsilon\psi$ with $\epsilon=1/20000$,
* (pole) $\psi'\ge0$ and $\psi''\le0$.

It also contains `Slow`: $x^{7/8}f$ falls and $x^{9/8}f$ rises.

**Lemma 1 (`NearEnd`).** The hypotheses of `GapAnalytic` give `Near` for some $R$.

*Proof.* `Critical` says that $x|f'|/f\to1$. Near the end $f'$ has one sign, and $f$ is not increasing in $t$: a tail is integrable, and at a pole $f\to\infty$. So $xf'/f\to-1$ and $f'<0$, and $x\psi'/\psi=1+xf'/f\to0$. `Slow` is `Edge.slowEnd`.

*Tail.* If $\psi''\le0$ near the end, then $\psi$ is positive and concave on a half line, so it does not fall, and $\int\psi/x=\infty$. This is false. So $\psi''\ge0$. If $\psi'(x_0)>0$ for one $x_0$, then $\psi$ increases from there on, which is false for the same reason. So $\psi'\le0$. As $\psi$ falls and $\int\psi/x<\infty$, $\psi\to0$. The hypothesis $x^2\psi''/\psi\to0$ gives the bound with $\epsilon$.

*Pole.* $\psi$ is monotone near 0, as $\psi''$ has one sign, and $\int\psi/x<\infty$, so $\psi\to0$. If $\psi''\ge0$, then $\psi(x)\le Cx$ by convexity, and $f$ is bounded. This is false, so $\psi''\le0$. A positive concave function with the limit 0 at 0 increases near 0.

*Convexity.* $x^3f''=x^2\psi''-2x\psi'+2\psi=\psi\,(2+o(1))>0$. $\square$

So the second alternative of `GapEnds`, as it stands in Lean, is enough.

**Losses.** A bin $[a,b)$ with $c$ observations has $h=b-a$. Multiply the loss by $n^2$ and write $f$ for $nf$. `Near` does not change. The loss of the bin is
$$\ell_c(a,b)=\frac{c^2}h-2c\bar f,\qquad\bar f=\frac1h\int_a^bf .$$
Put $H=c/h$, $D=f(a)-f(b)\ge0$, $A=H-2\bar f+f(a)+f(b)$, $f_a=f(a)$, $f_b=f(b)$, and
$$E_l=\partial_a\ell=H^2-2H\bar f+2Hf_a=H(A+D),\qquad E_r=-\partial_b\ell=H^2-2H\bar f+2Hf_b=H(A-D).$$
By convexity $A\ge H>0$. As $f_a\ge\bar f$, $E_l\ge H^2>0$. In Lean $E_l,E_r$ are `Rigid.edge` times $n^2$, and `Rigid.force` is the difference of the energies at a knot. A list is *stationary* if $E_r$ of each bin is $E_l$ of the next one.

## 2. One bin

**Lemma 2.** For fixed $c$ and $b$, $\partial_aE_r=2HA/h>0$, and $E_r\to\infty$ for $a\to b$. So for each $E$ there is at most one $a<b$ in $Z$ with $E_r(a,b)=E$.

*Proof.* $\partial_aH=H/h$ and $\partial_a\bar f=(\bar f-f_a)/h$. Insert them. $\square$

Let $\bar g=\frac1h\int_a^bg=(\psi(a)-\psi(b))/h$, $\Gamma_1=g(a)-\bar g$, $\Gamma_2=\bar g-g(b)$, $q=ab/h$ and $S=2HA=E_l+E_r$. We use
$$aD=h(f_b+\bar g),\qquad bD=h(f_a+\bar g).\tag{1}$$

**Lemma 3 (recursion).** Let $x$ and $E$ depend on a parameter, with $\dot x>0$, and let $s=x^2\dot E/\dot x+2xE$. If $(b,E_r)$ moves with $s_b$, then $a$, defined by $E_r(a,b)=E_r$, and $E_l$ move with
$$\frac{\dot a}a\,qS=\frac{\dot b}b\,X,\qquad X=s_b-2Hb\Gamma_2+qS,\qquad s_a=qS-2Ha\Gamma_1-\frac{(qS)^2}X .$$
If $b$ is fixed and $\dot E_r>0$, then $\dot a>0$ and $s_a=qS-2Ha\Gamma_1$ (the case $s_b=\infty$).

*Proof.* $\partial_bE_r=-\frac{2H}h(A-D)+2Hf'(b)$ and $bf'(b)=-g(b)-f_b$. So
$$\dot a\,\frac Sh=\dot E_r+\dot b\Bigl[\frac{2H}h(A-D)+2H\,\frac{g(b)+f_b}b\Bigr].$$
Multiply by $b^2/\dot b$. The left side is $qS\,\frac{\dot a/a}{\dot b/b}$. The right side is
$$s_b-2bH(A-D)+\frac{2Hb^2}h(A-D)+2Hb(g(b)+f_b)=s_b+2Hb\Bigl[\frac ah(A-D)+f_b+g(b)\Bigr],$$
and by (1) this is $s_b+2Hb[\frac ahA-\bar g+g(b)]=X$. In the same way $\partial_aE_l=\frac{2H}h(A+D)+2Hf'(a)$ and (1) give $a^2\partial_aE_l+2aE_l=qS-2Ha\Gamma_1$. As $\partial_bE_l=-\partial_aE_r=-S/h$, we have $s_a=qS-2Ha\Gamma_1-a^2\frac Sh\frac{\dot b}{\dot a}$, and $a^2\frac Sh\frac{\dot b}{\dot a}=qS\frac{\dot b/b}{\dot a/a}=(qS)^2/X$. $\square$

$s$ is the derivative of $x^2E$ in $x$. In the coordinate $1/x$ it is a second derivative of the loss.

**Lemma 4.** Put $\Phi(x,E)=0$ for poles, and $\Phi(x,E)=\tau xE-\psi(x)\sqrt E$ with $\tau=\frac1{16}$ for tails. Then

(a) $qS-2Ha\Gamma_1\ge\Phi(a,E_l)$, and this is positive for poles.

(b) If $E_r>0$ and $s_b\ge\Phi(b,E_r)$ (for poles $s_b>0$), then $X>0$ and $s_a\ge\Phi(a,E_l)$ (for poles $s_a>0$).

*Proof for poles.* $g'=-\psi''\ge0$, so $\Gamma_1,\Gamma_2\le0$. (a) is clear. In (b), $X\ge s_b+qS>0$ and $s_a\ge qS-(qS)^2/X>0$.

*Proof for tails.* Now $g\ge0$ falls. As $\psi$ is convex, falls and is positive, $g\to0$ at infinity, so $g(x)=\int_x^\infty\psi''\le\epsilon\psi(x)\int_x^\infty t^{-2}dt=\epsilon f(x)$. Hence
$$0\le\Gamma_1\le\epsilon f_a,\qquad0\le\Gamma_2\le\bar g\le\epsilon\bar f,\qquad a\Gamma_1+b\Gamma_2=\int_a^bx\psi''\le\epsilon h\bar f.\tag{2}$$
Write $m=\sqrt{E_l}$ and $k=\sqrt{E_r}$ if $E_r>0$. As $E_l\ge H^2$ and $E_r\le H^2$, $k\le H\le m$.

(a) By (1) $aD\le\psi(a)$. So
$$\Phi(a,E_l)+2Ha\Gamma_1\le\tau aHA+H\psi(a)(\tau+2\epsilon)-\psi(a)m\le\tau aHA\le qS,$$
since $qS=2aHA\cdot\frac bh$.

(b) By (1) $qS=2qE_r+2qHD=2qk^2+2Hb(f_b+\bar g)$. So $X\ge\Phi(b,E_r)+2qk^2+2H\psi(b)+2Hbg(b)\ge(2H-k)\psi(b)>0$. The right side $qS-(qS)^2/X$ increases in $s_b$, so we take $s_b=\Phi(b,E_r)$. Put $P=\Phi(b,E_r)-2Hb\Gamma_2$ and $Q=\Phi(a,E_l)+2Ha\Gamma_1$. As $X=qS+P>0$, the claim $qSP/(qS+P)\ge Q$ is
$$\frac{P-Q}h\ \ge\ \frac{PQ}{h\,qS}.\tag{3}$$

*Left side.* By (1) $bE_r-aE_l=hk^2-2HaD=h(k^2-2Hf_b-2H\bar g)$. By (1) and $m-k=2HD/(m+k)$,
$$\psi(a)m-\psi(b)k=h\bar gm+\psi(b)(m-k)\ge h\bar gm+\frac{2Hh\,f_af_b}{m+k}.$$
With (2),
$$\frac{P-Q}h\ge\tau k^2-2\tau Hf_b+\bar g(m-2\tau H)+\frac{2Hf_af_b}{m+k}-2\epsilon H\bar f.$$

*Right side.* $\frac{PQ}{hqS}=\frac1S\cdot\frac Pb\cdot\frac Qa$ with $\frac Pb=\tau k^2-f_bk-2H\Gamma_2$ and $\frac Qa=\tau m^2-f_am+2H\Gamma_1$. Leave out negative terms:
$$\frac{PQ}{hqS}\le\frac{\tau^2k^2m^2+f_af_bkm+2H\Gamma_1\tau k^2+2H\Gamma_2f_am}S .$$
Here $\tau^2k^2m^2/S\le\tau^2k^2$, as $S=m^2+k^2$. From $E_r>0$ we get $H>2\bar f-2f_b$, so $A>f_a-f_b$ and
$$2Hf_a\le S+2Hf_b.\tag{4}$$
By (4), (2) and $k^2\le S$, $2H\Gamma_1\tau k^2/S\le\epsilon\tau(k^2+2Hf_b)$. By (4), $2H\Gamma_2f_am/S\le\Gamma_2m+\Gamma_2m\cdot2Hf_b/S\le\bar gm+2\epsilon Hf_af_b/m$, as $\Gamma_2\le\epsilon f_a$ and $m^2\le S$.

*The difference.* The term $\bar gm$ cancels, and $2\tau H\bar g\le2\tau\epsilon H\bar f$. Since $H\ge k$ and
$$4m(m^2+k^2)-2m^2(m+k)-(m+k)(m^2+k^2)=(m-k)^3\ge0,$$
we have $\frac{2H}{m+k}-\frac{km}S\ge\frac H{2m}$. So in (3) left minus right is at least $G-e$ with
$$G=\tau(1-\tau)k^2-2\tau Hf_b+\frac{Hf_af_b}{2m},\qquad e=(2+2\tau)\epsilon H\bar f+\epsilon\tau(k^2+2Hf_b)+\frac{2\epsilon Hf_af_b}m .$$

*Lower bound for $G$.* We have $f_a=f_b+\frac{m^2-k^2}{2H}$, and
$$G-\frac{Hf_b}{16}-\frac{Hf_af_b}{8m}-\frac{k^2}{32}=\frac7{256}k^2-\frac3{16}Hf_b+\frac{3H}{8m}f_af_b=\frac7{256}k^2+\frac{3H}{8m}f_b^2+\frac3{16}f_b\Bigl(m-H-\frac{k^2}m\Bigr).$$
With $\theta=k/m\le1$, $H\ge k$ and $m\ge H$ this is at least $\frac7{256}k^2+\frac38\theta f_b^2-\frac3{16}\theta kf_b$. This is not negative, since $(\frac{3\theta}{16})^2=\frac9{256}\theta^2\le4\cdot\frac7{256}\cdot\frac38\theta=\frac{10.5}{256}\theta$. So $G\ge W/32$ with $W=k^2+Hf_b+Hf_af_b/m$.

*Upper bound for $e$.* We show $H\bar f\le256\,W$. If $H\ge4\bar f$, then $k^2\ge H^2-2H\bar f\ge2H\bar f$. Let $H<4\bar f$. If $b\le2a$, then $\bar f\le f_a\le2^{9/8}f_b$ by `Slow`. If $b>2a$, then $h\ge b/2$ and $f(x)\le f_b(b/x)^{5/4}$ give $\bar f\le8f_b(b/a)^{1/4}$, and $f_a\ge f_b\,b/a$ since $\psi$ falls. So $\bar f^4\le2^{12}f_b^3f_a$, and with $\bar f\ge f_b$, $\bar f^3\le2^{12}f_b^2f_a$. Also $m^2=H^2-2H\bar f+2Hf_a\le2H\bar f+2Hf_a\le4Hf_a\le16\bar ff_a$. So
$$\frac{f_af_b}m\ge\frac{f_b\sqrt{f_a}}{4\sqrt{\bar f}}\ge\frac{\bar f^{3/2}/64}{4\sqrt{\bar f}}=\frac{\bar f}{256}.$$
Hence $e\le\epsilon\bigl(\frac{17}8\cdot256+2\bigr)W\le546\,\epsilon W\le W/32$, as $\epsilon=1/20000$. $\square$

## 3. Chains

Fix contents $c=(c_1,\dots,c_N)$, all at least 1, here counted from right to left. From $(b,E)$ go to the left: $a_1$ is the solution of $E_r(a_1,b)=E$ with content $c_1$, then $a_2$ is the solution for the right end $a_1$ and the energy $E_l$ of the first bin, and so on. This gives all stationary lists. At each inner knot the energy is an $E_l$, so it is positive. Let $I(b)$ be the set of $E\in\mathbb R$ for which the whole chain exists in $Z$.

**Lemma 5.** $I(b)$ is open. If $E_0\in I(b)$ and $E\ge E_0$, then $E\in I(b)$. All knots are analytic functions of $(b,E)$, and they increase strictly in $E$ for fixed $b$.

*Proof.* Openness and analyticity follow from Lemma 2 and the inverse function theorem for $(a,b)\mapsto(E_r(a,b),b)$. For the derivatives in $E$ start with $b$ fixed and $\dot E=1$. By Lemma 3 and Lemma 4(a) $\dot a_1>0$ and $s\ge\Phi$ at $a_1$. By Lemma 4(b) these two properties pass to the next knot.

Let $E^*$ be the supremum of all $E\ge E_0$ with $[E_0,E]\subset I(b)$, and suppose that $E^*<\infty$. On $[E_0,E^*)$ the knots increase, and they are less than $b$. So they have limits, which are in $Z$ as they are at least the knots at $E_0$ and less than $b$. The limits are different: if $a_1\to b$, then $E_r(a_1,b)\to\infty$, but it tends to $E^*$. So the energy at $a_1$ converges, and the same argument works for the next bin. So the limit is a chain for $E^*$, and $E^*\in I(b)$. As $I(b)$ is open, $E^*$ is not the supremum. $\square$

**Lemma 6 (`ChainLeast`).** Let $a<b$ be in $Z$. There is exactly one stationary list from $a$ to $b$ with the contents $c$. It has the least loss $L_c(a,b)$ of all lists with these ends and contents, and it is the only list with this loss. $L_c$ is analytic on $\{(a,b)\in Z^2:a<b\}$, and
$$\frac{C^2}h-2Cf_a\le L_c\le\frac{C^2}h,\qquad C=\sum c_i,\quad h=b-a.$$

*Proof.* Lower bound: $\sum c_i^2/h_i\ge C^2/h$ (Cauchy and Schwarz) and $\bar f_i\le f_a$. Upper bound: take $h_i=c_ih/C$. Then $\sum c_i^2/h_i=C^2/h$, and $\bar f_i\ge0$. The loss tends to $\infty$ if some $h_i\to0$. So the least value is attained, and at such a list the derivatives in the inner knots vanish. So it is stationary. If two stationary lists have the energies $E<E'$ at $b$, then $[E,E']\subset I(b)$ by Lemma 5, and their left ends are different. If $E=E'$, they are equal by Lemma 2.

Let $a(b,E)$ be the left end of the chain. The map $(b,E)\mapsto(a(b,E),b)$ is analytic, and its derivative is invertible since $\partial a/\partial E>0$. So near $(a_0,b_0)$ there is an analytic $E(a,b)$ with $a(b,E(a,b))=a$. The chain with this energy is the unique stationary list, so $L_c(a,b)$ is its loss, which is analytic. $\square$

## 4. A second order identity

Contents are now counted from left to right, with partial sums $s_i=c_1+\dots+c_i$ and $C=s_N$. Let $h_i$ be the lengths of the bins of a list from $a$ to $b$, $h=b-a$, $H_0=C/h$, $v_i=h_i-c_ih/C$. So $\sum v_i=0$. Let $\bar f_i$ be the mean of $f$ on the bin $i$, and $\bar f$ the mean on $[a,b]$.

**Lemma 7.** The loss of the list is
$$\frac{C^2}h-2C\bar f-\sum_ih_i(\bar f_i-\bar f)^2+\sum_i\Bigl(\frac{H_0v_i}{\sqrt{h_i}}+\sqrt{h_i}\,(\bar f_i-\bar f)\Bigr)^2 .$$

*Proof.* $c_i=H_0(h_i-v_i)$. So $\sum c_i^2/h_i=H_0^2\sum(h_i-2v_i+v_i^2/h_i)=C^2/h+H_0^2\sum v_i^2/h_i$. And $-2\sum c_i\bar f_i=-2H_0\int_a^bf+2H_0\sum v_i\bar f_i=-2C\bar f+2H_0\sum v_i(\bar f_i-\bar f)$. Complete the squares. $\square$

## 5. Different contents have different losses

**Lemma 8.** Fix $l\in(0,1)$, and let $x$ go to the end. Then
$$\frac{x\,L_c(lx,x)-\frac{C^2}{1-l}+2C\,x\bar f}{\psi(x)^2}\ \longrightarrow\ -\frac C{1-l}\,G_c(u)+\frac{\ln^2l}{1-l},\qquad u=\frac{lC}{1-l},$$
$$G_c(u)=\sum_i\frac1{c_i}\ln^2\frac{u+s_i}{u+s_{i-1}},\qquad s_0=0.$$
Here $\bar f$ is the mean of $f$ on $[lx,x]$.

*Proof.* With $x\cdot$ as the unit of length, $xL_c(lx,x)$ is the least loss on $[l,1]$ for the density $f_x(y)=xf(xy)=\psi(xy)/y$. Put $\omega=\psi(x)\to0$. As $t\psi'/\psi\to0$, $\psi(xy)/\psi(x)\to1$ uniformly for $y\in[l,1]$, so $f_x/\omega\to1/y$ uniformly. Let $t_i=l+(1-l)s_i/C$ be the knots of the list with bins of the same height, and $h_i^0,\bar f_i^0$ its lengths and means. Let $V=\sum h_i^0(M_i-M)^2$ with the means $M_i$ and $M$ of $1/y$ on $[t_{i-1},t_i]$ and $[l,1]$. We show that the least loss is $\frac{C^2}{1-l}-2C\bar f-\omega^2(V+o(1))$.

*Upper bound.* Take $v_i=-h_i^0(\bar f_i^0-\bar f)/H_0$. Then $\sum v_i=0$ and $v_i=O(\omega)$. So $h_i=h_i^0+O(\omega)$ and $\bar f_i=\bar f_i^0+O(\omega^2)$. The squares in Lemma 7 are $o(\omega^2)$, and $\sum h_i(\bar f_i-\bar f)^2=\omega^2(V+o(1))$.

*Lower bound.* Let $h_i,v_i$ belong to a best list. Its loss is at most that for $v=0$, which is $\frac{C^2}{1-l}-2C\bar f$. So $\sum H_0^2v_i^2/h_i\le-2H_0\sum v_i(\bar f_i-\bar f)=O(\omega)\max|v_i|$, and $v_i=O(\omega)$. So again $\sum h_i(\bar f_i-\bar f)^2=\omega^2(V+o(1))$, and in Lemma 7 the last sum is not negative.

*The value of $V$.* $V=\sum h_i^0M_i^2-(1-l)M^2$ with $M=\ln(1/l)/(1-l)$ and $h_i^0M_i^2=\ln^2(t_i/t_{i-1})/h_i^0$, $h_i^0=(1-l)c_i/C$. And $t_i=\frac{1-l}C(u+s_i)$. $\square$

**Lemma 9.** Let $c,c'$ be lists of positive numbers, and $u_0\ge0$. If $G_c=G_{c'}$ on $(u_0,\infty)$, then $c=c'$.

*Proof.* By induction on the length of $c$. Both functions are analytic on $(0,\infty)$, so they are equal there. If $c$ is empty, $G_c=0$, and $c'$ is empty, as each term of $G_{c'}$ is positive. If both are not empty, let $u\to0$. The first term is $\frac1{c_1}\ln^2\frac{u+c_1}u\sim\frac1{c_1}\ln^2u$, and the others are bounded. So $c_1=c_1'$. Take the first terms away. The rest is $G_{\hat c}(u+c_1)=G_{\hat c'}(u+c_1)$ for the lists $\hat c,\hat c'$ without the first number. So $G_{\hat c}=G_{\hat c'}$ on $(c_1,\infty)$. $\square$

**Theorem 10 (`ChainDiffer`).** If $L_c=L_{c'}$ on $\{a<b\}\subset Z^2$, then $c=c'$.

*Proof.* By the bounds in Lemma 6 $hL_c(a,b)\to C^2$ for $a\to b$. So $C=C'$. By Lemma 8 $G_c(u)=G_{c'}(u)$ for all $u>0$, as $u$ takes all positive values for $l\in(0,1)$. Use Lemma 9. $\square$

*Remark.* It is necessary to use the end. For $f$ constant, $L_c$ depends only on $C$.

## 6. Agreement almost surely

**Theorem 11 (`SureAgree`).** Almost surely the following holds. Let $s,s'$ be best histograms with two common knots $p,q$ (with the same left counts) whose places are observations in $Z$, and let all bins of $s$ and $s'$ between $p$ and $q$ be occupied. Then $s$ and $s'$ are equal between $p$ and $q$.

*Proof.* Almost surely the observations are different, so the left count of a knot at $X_i$ is the number of observations to the left without or with $X_i$. An inner knot that is not at an observation can move a little with the same counts, so there is no force at it. So between two neighbouring knots at observations, $s$ is a stationary list with positive contents, and by Lemma 6 its loss is $L_c$. So the loss of $s$ between $p$ and $q$ is a sum of terms $L_c(X_i,X_j)$ over neighbouring knots at observations. It is a function of the *type* of $s$: the labels $i$ of the knots at observations, whether $X_i$ is counted to the left, and the contents $c$ between them. For each $n$ there are countably many types. The parts of $s$ and $s'$ between $p$ and $q$ have the same loss, since each can replace the other. If they have the same type, they are equal by Lemma 6. Let the types be different.

*Case 1: $X_l$ is a knot of $s$, but no knot of $s'$, or the other way round.* Fix all other observations. Let $o<X_l<o'$ be the knots of $s$ at observations next to $X_l$. As a function of $x=X_l\in(o,o')$ the loss of the type of $s$ is $L_{c^1}(o,x)+L_{c^2}(x,o')$ plus a constant. The loss of the type of $s'$ is constant. The difference is analytic on $(o,o')$, and it tends to $\infty$ for $x\to o$ by the bounds in Lemma 6. So it has countably many zeros.

*Case 2: the knots at observations are at the same places, but the contents of $s$ and $s'$ between two neighbours have different sums.* Take the first such pair $o<X_l$, from the left. $X_l$ is not $q$, as otherwise the count at $q$ would be different. Fix all other observations. The difference of the losses is analytic in $x=X_l$ between the two neighbours, and for $x\to o$ it is $(C^2-C'^2)/(x-o)+O(1)$. So again it has countably many zeros.

*Case 3: the sums are equal too.* Then the left counts at the knots at observations are equal, so these are common knots. In at least one gap between neighbours $X_i<X_j$ the contents are $c\ne c'$. Both parts are best between common knots, so $L_c(X_i,X_j)=L_{c'}(X_i,X_j)$. By Theorem 10 $L_c-L_{c'}$ is not zero on the connected open set $\{a<b\}$. So its zeros are a null set in the plane (below).

In each case the set of samples is a null set for each pair of types: in cases 1 and 2 by Fubini in $X_l$, whose law has a density, and in case 3 since $(X_i,X_j)$ has a density. $\square$

*The null set in case 3.* Let $F=L_c-L_{c'}$ on $\{a<b\}\subset Z^2$. For fixed $b$ the function $F(\cdot,b)$ is zero, or it has countably many zeros. Let $B$ be the set of all $b$ for which it is zero. If $B$ is countable, the zeros of $F$ are a null set by Fubini. If $B$ is not countable, it contains an accumulation point $b_0$ of $B$. For each $a<b_0$ in $Z$ the analytic function $F(a,\cdot)$ on $\{b>a\}$ is zero at points of $B$ that accumulate at $b_0$, so it is zero. So $F(a,b)=0$ for $a<\min(b_0,b)$, and for fixed $b$ then for all $a<b$. This is false. So only one variable at a time is needed.

## 7. Empty bins and infinite bins

**Lemma 12 (`NoEmpty`).** Let $[p,q)$ and $[q,r)$ be neighbouring bins of a best histogram with $p,r\in Z$. If $[q,r)$ is occupied, then $[p,q)$ is occupied.

*Proof.* Suppose that $[p,q)$ is empty. Then the list without the knot $q$ is allowed. The loss of $[p,q)$ is 0. The loss of $[q,r)$ with its content $c>0$ has the derivative $E_l>0$ in its left end. So $\ell_c(p,r)<\ell_c(q,r)$, and the list was not best. $\square$

So if $q$ and a knot $r\in Z$ further away from 0 have different left counts, then all bins between two knots of $Z$ up to $q$ are occupied (`fullIn_of_later`). This is what we need in Theorem 11: in a tail $r$ is a second common knot near the tip, and at a pole $r$ is a second common knot at the base. Here "before" and "after" always refer to $t$, not to the direction to the end.

Infinite bins have the loss 0 and lie beyond the last knot. We never compare two best histograms beyond the last common knot, but only count observations there. So they do not matter.

## 8. The parts together

**Theorem 13 (`gapAnalytic_of_parts`, proved in Lean).** `NearEnd`, `SureAgree`, `NoEmpty`, `TipKnot` and `BaseKnot` give `GapAnalytic`.

*Proof.* Move to the coordinate $t$. Let the arm begin at $c\in Z$. Take three disjoint windows in $Z$ on the other side of $c$. By `BaseKnot` each has a common knot at an observation, with probability $\to1$. By `TipKnot`, with probability at least $1-\delta/3$ for large $n$, there are two common knots at observations in the arm, the first of them with at most $\frac\delta3\sqrt n$ observations beyond it. The counts at the first and the last of the three knots in the windows are different, and so are the counts at the two knots near the tip. By section 7 all bins between the base and the tip are occupied, and by Theorem 11 all best histograms are equal there. Beyond the knot at the tip there are at most as many occupied bins as observations. So in the arm the numbers of bins differ by at most $\frac\delta3\sqrt n+1$ (the 1 is only for a simple lemma on unions). $\square$

## 9. Knots near the tip (plan)

`TipKnot`: with probability at least $1-\delta$ for large $n$, all best histograms have two common knots at observations $X_i,X_j$, counted to the left, with $X_j$ beyond $X_i$ and at most $\delta\sqrt n$ observations beyond $X_i$.

Let $\Psi(x)$ be the integral of $f$ between the end and $x$. As $\psi$ varies slowly, $\psi/\Psi\to0$ at the end. Let $n\Psi(x)=m$. Then $\lambda(x)=n\psi(x)=m\psi(x)/\Psi(x)$. For a fixed $m$ this tends to 0 for $n\to\infty$. So for each $m_1$ and all large $n$ the part of the arm with $n\Psi\le m_1$ has $\lambda\le1$, and it can be divided into about $m_1/M_0$ sparse cells of `Edge.SparseCell`. In a sparse cell the good event is `Edge.Sparse.Good`: one observation in the middle and guards on both sides. By `Edge.sparseKnot` this observation is a knot of all best lists over the cell. By `RunBound` the probability that a run of $u$ cells has no good one is at most $C'e^{-c'\sqrt u}$. Two such runs give the two knots. The rest is the change from the Poisson model to $n$ observations for events of the data in the arm, as in `EdgeError`.

*What is not covered by existing files.* (1) `CellSize` only says that best lists can be changed to have the knot. But the proof of `sparseCell` shows that they have it. This has to be stated. (2) At a pole a best histogram needs a knot between the pole and the cell. `Edge.poleKnot` gives one with $n\Psi$ of the order $\log^2n$. There $\lambda$ need not be bounded. So either the cells are taken where $\lambda\le L$ and $n\Psi\ge C\log^2n$, which is not always possible, or one needs a version of `poleKnot` with a large constant instead of $\log^2n$ and a probability near 1. Its proof should be the same, with fewer events.

## 10. A knot at the base (plan)

`BaseKnot`: if $f$ is curved on $(a,b)$, then with probability $\to1$ there is an observation in $(a,b)$ that is a knot of all best histograms, with the same left count.

By `Gap.common_knots`, almost surely each inner knot with a force is a knot of all best cores. A knot with a force is at an observation. So it is enough that a best core has a knot with a force in $(a,b)$, with probability $\to1$.

*Plan.* Suppose that there is no force at any knot in a fixed closed interval $W\subset(a,b)$. With probability $\to1$ all bins that meet $W$ have at most the length $\eta=n^{-3/10}$. Work with $f$ and $H=c/(nh)$, and let $d=H-\bar f$ in a bin. At a knot $x$
$$E_r=(d+f(x))^2-(\bar f-f(x))^2 ,$$
and the same holds for $E_l$. So for neighbouring bins $|(d_-+f(x))^2-(d_++f(x))^2|\le C(h_-^2+h_+^2)$, and if the energy is bounded below, $|d_+-d_-|\le C\eta(h_-+h_+)$. The energy is bounded below on a block of length $\rho=n^{-1/5}$: some bin there has a height of at least half of the least value of $f$, and over one bin the energy changes by at most $2H|f(a)-f(b)|\le Cc/n$. So on such a block $d=d_0+O(\eta\rho)$. The counts between knots in the block are $n\int f+nd_0\cdot\text{length}+O(n\eta\rho^2)$, with $n\eta\rho^2=n^{3/10}$. Take two neighbouring intervals $I_1,I_2$ in the block with the same expected number $\mu\asymp n\rho=n^{4/5}$. Then
$$|N(I_1)-N(I_2)|\le n^{7/20+o(1)}:$$
the ends of $I_1,I_2$ are at most $\eta$ away from knots, and this costs at most $n^{7/20+o(1)}$ observations more or less than expected, and $n|d_0|\eta\le n^{3/10+o(1)}$, as $n|d_0|\rho\le n^{2/5+o(1)}$. But $N(I_1)-N(I_2)$ has a standard deviation of the order $n^{2/5}$, and given $N(I_1\cup I_2)=M$ the probability of each value is at most $C/\sqrt M$. So the probability of this event tends to 0.

*A shorter way?* On a window inside $(a,b)$ all best cores agree with probability $\to1$ (`Gap.agree_window`). So it is enough to look at one of them. This does not exclude that this best core has no force in the window. Theorem 11 itself cannot be used with a common knot $p$ that is not an observation: $p$ then depends on the data on the other side of $p$, and to replace $p$ by the last knot at an observation one needs analyticity as far as there. So some lower bound for the noise is needed, and I see no way around it. The argument above uses it only once, in one block.

## 11. Statements and length

All statements are in `GapLastInterface.lean`, in the namespace `TameBins.Last`.

| statement | sections | guess, lines |
|---|---|---|
| `NearEnd` | 1 | 150 |
| `ChainLeast` | 2, 3 | 700 |
| `ChainDiffer` | 4, 5 | 250 |
| `SureAgree` | 6 | 430 |
| `NoEmpty` | 7 | 60 |
| `TipKnot` | 9 | 200 |
| `BaseKnot` | 10 | 250 |

**Numerical checks.** The recursion of Lemma 3 against difference quotients: for tails and poles, five knots, relative errors below $10^{-19}$. The claims $\dot a>0$ and $s\ge\Phi$ of Lemma 4 for $1/(x\log^Ax)$ and the same poles, $A$ from 1.05 to 5: 2533 bins at tails and 2453 at poles, no violation. The bound $G\ge W/32$, with the better coefficients of the proof, on $10^6$ random points: no violation. The limit in Lemma 8 for five lists of contents and two values of $l$: agreement to six digits or more.
