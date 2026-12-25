# The gap at critical ends with an analytic density

By an AI agent. Status: everything here is proved in Lean, without `sorry` and without additional axioms. `gapAnalytic : Agree.GapAnalytic` and `gapLaw : GapLaw` are in `GapLastMain.lean`. The written proofs are complete, but no one else has reviewed them. Section 11 says where the Lean proofs are different.

This note is about `Agree.GapAnalytic`, the last part of the gap law ([gap-lean.md](gap-lean.md), section 9). It replaces section 4 of [count-gap-heavy-tails.md](../reviews/count-gap-heavy-tails.md) and section 3 of [count-gap-tame-referee.md](../reviews/count-gap-tame-referee.md). What is new here:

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

In Lean this is `sureAgree_of`, from `ChainLeast` and `ChainDiffer` (`GapLastAgreeNull.lean`, `GapLastAgreeList.lean`, `GapLastAgree.lean`).

Zeros of an analytic function of one variable are isolated. This is all we need for the null sets, by the following lemma. We need neither Fubini nor analytic functions of several variables.

**Lemma 11a (`null_right`).** Let $N\subset\mathbb R^n$ be measurable, and let $e$ be a coordinate vector. Suppose that for each $X\in N$ there is a $u>0$ with $X+te\notin N$ for $0<t<u$. Then $N$ is a null set.

*Proof.* Let $N_K$ be the set of all $X\in N$ that satisfy this with $u=1/K$. Then $N=\bigcup_KN_K$, and $N_K$ is disjoint from $N_K-te$ for $0<t<1/K$. But $|A\cap(A-te)|\to|A|$ for $t\to0$ and each bounded measurable set $A$. So $|N_K|=0$. $\square$

*Proof of the theorem.* Almost surely the observations are different. An inner knot that is not at an observation can move a little with the same counts, so there is no force at it (`force_zero`). So between two neighbouring knots at observations, $s$ is a stationary list with positive contents, and by Lemma 6 its loss is $L_c$. Write the part of $s$ between $p$ and $q$ as a sequence of *steps* $(c,j)$: the contents $c$ up to the next knot at an observation, and the label $j$ of this observation. This is the *type* of the part. Together with the first knot it gives the places and the left counts of all knots at observations. The loss of the part is the sum of $L_c(X_i,X_j)$ over its steps. For each $n$ there are countably many types.

The parts of $s$ and $s'$ are both best between $p$ and $q$, so they have the same loss. We show that they are equal by induction on the number of steps. Let the first steps be $(c,j)$ and $(c',j')$, both from $p=X_i$. For samples outside of countably many null sets there are only the following cases.

*Case 1: $X_j<X_{j'}$, or the other way round.* Then $X_j$ is not $q$, and $s$ has a next step $(d,m)$. Move $x=X_j$ and fix all other observations. The loss of the type of $s$ is $L_c(X_i,x)+L_d(x,X_m)$ plus a constant, and the loss of the type of $s'$ is constant. The difference is analytic in $x\in(X_i,X_m)$, and it tends to $\infty$ for $x\to X_i$ by the bounds in Lemma 6. So it is not zero everywhere, its zeros are isolated, and by Lemma 11a this case is a null set (`null_jump`).

*Case 2: $j=j'$, but $\sum c\ne\sum c'$.* Again $X_j$ is not $q$, as otherwise the counts at $q$ would be different, and both lists have a next step. The difference of the losses is analytic in $x=X_j$, and for $x\to X_i$ it is $(C^2-C'^2)/(x-X_i)+o(1/(x-X_i))$ with the sums $C\ne C'$. So again this is a null set (`null_sum`).

*Case 3: $j=j'$ and $\sum c=\sum c'$, but $c\ne c'$.* Now the first steps end at a common knot. Both are best between common knots, so $L_c(X_i,X_j)=L_{c'}(X_i,X_j)$. This is a null set by Theorem 10 and Lemma 11b (`null_pair`).

*Case 4: the first steps are equal.* Then the lists are equal on this step by Lemma 6. The rest of both lists is best between $X_j$ and $q$, and the induction applies. $\square$

**Lemma 11b (`null_two`).** Let $F$ be analytic on $\{(a,b)\in Z^2:a<b\}$ and not zero everywhere, and let $i\ne j$. Then the samples with $X_i<X_j$ in $Z$ and $F(X_i,X_j)=0$ are a null set.

*Proof.* Let $B$ be the set of all $b\in Z$ with $F(\cdot,b)=0$ on $\{a<b\}$. If $X_j\notin B$, the zeros of $F(\cdot,X_j)$ are isolated. Move $X_i$, and use Lemma 11a. For $X_j\in B$ we move $X_j$. It is enough that no point $b_0\in B$ is a limit of points of $B$ from the right. Suppose that it is one. For each $a<b_0$ in $Z$ the function $F(a,\cdot)$ on $\{b>a\}$ is zero at points of $B$ that tend to $b_0$, so it is zero. So $F(a,b)=0$ for $a<\min(b_0,b)$, and for fixed $b$ then for all $a<b$, which is false. $\square$

## 7. Empty bins and infinite bins

**Lemma 12 (`NoEmpty`).** Let $[p,q)$ and $[q,r)$ be neighbouring bins of a best histogram with $p,r\in Z$. If $[q,r)$ is occupied, then $[p,q)$ is occupied.

*Proof.* Suppose that $[p,q)$ is empty. Then the list without the knot $q$ is allowed. The loss of $[p,q)$ is 0. The loss of $[q,r)$ with its content $c>0$ has the derivative $E_l>0$ in its left end. So $\ell_c(p,r)<\ell_c(q,r)$, and the list was not best. $\square$

So if $q$ and a knot $r\in Z$ further away from 0 have different left counts, then all bins between two knots of $Z$ up to $q$ are occupied (`fullIn_of_later`). This is what we need in Theorem 11: in a tail $r$ is a second common knot near the tip, and at a pole $r$ is a second common knot at the base. Here "before" and "after" always refer to $t$, not to the direction to the end.

Infinite bins have the loss 0 and lie beyond the last knot. We never compare two best histograms beyond the last common knot, but only count observations there. So they do not matter.

## 8. The parts together

**Theorem 13 (`gapAnalytic_of_parts`, proved in Lean).** `NearEnd`, `SureAgree`, `NoEmpty`, `TipKnot` and `BaseKnot` give `GapAnalytic`.

*Proof.* Move to the coordinate $t$. Let the arm begin at $c\in Z$. Take three disjoint windows in $Z$ on the other side of $c$. By `BaseKnot` each has a common knot at an observation, with probability $\to1$. By `TipKnot`, with probability at least $1-\delta/3$ for large $n$, there are two common knots at observations in the arm, the first of them with at most $\frac\delta3\sqrt n$ observations beyond it. The counts at the first and the last of the three knots in the windows are different, and so are the counts at the two knots near the tip. By section 7 all bins between the base and the tip are occupied, and by Theorem 11 all best histograms are equal there. Beyond the knot at the tip there are at most as many occupied bins as observations. So in the arm the numbers of bins differ by at most $\frac\delta3\sqrt n+1$ (the 1 is only for a simple lemma on unions). $\square$

## 9. Knots near the tip

**Theorem 13a (`tipKnot : TipKnot`, proved in Lean).** For each $\delta>0$ and all large $n$, with probability at least $1-\delta$, all best histograms have two common knots at observations $X_i,X_j$, counted to the left, with $X_j$ beyond $X_i$ and at most $\delta\sqrt n$ observations beyond $X_i$.

The files are `GapLastTipPole.lean`, `GapLastTipCells.lean`, `GapLastTipPlace.lean` and `GapLastTip.lean`. As $\delta$ is fixed, it is enough to work where the expected number of observations beyond is a large constant. There $\lambda=n\psi\le1$.

**Sparse places (`pole_place`, `tail_place`).** Let $\Psi(x)$ be the integral of $f$ between the end and $x$, and let $\epsilon>0$. Near the end $|x\psi'|\le\epsilon\psi$, so $|\psi'|\le\epsilon f=\epsilon|\Psi'|$. So $\epsilon\Psi-\psi$ does not fall as $x$ moves away from the end. Its limit at the end is 0, so $\psi\le\epsilon\Psi$ (`pole_small`, `tail_small`). Fix $m$ and take $\epsilon=1/m$. For large $n$ all $x$ with $n\Psi(x)\le m$ are so near the end that $\lambda(x)=n\psi(x)\le\epsilon\,n\Psi(x)\le1$.

**Two common knots in a row of sparse cells (`two_pinned`).** In a good sparse cell (`Edge.Sparse.Good`) there is one observation in the middle, and there are guards on both sides. By `Edge.sparseKnot` this observation is a knot of all best lists over the cell (`pinned_of_good`). Take an interval $[c,d]$ with $\lambda\le1$, divided into $2N$ cells with the same expected number $M_0$. By `Edge.runBound` the probability that the first $N$ cells have no good one is at most $Ce^{-\kappa\sqrt N}$, and the same holds for the last $N$. The constants do not depend on $n$. So for large $N$ there are two such observations in $[c,d]$, with a probability near 1. The event depends only on the data in the arm, and `Zone.Cut.transfer_event` gives it for $n$ observations, with another constant (`pinned_event`).

**A knot next to a pole.** A best histogram also needs a knot between the pole and $c$. `Edge.poleKnot` gives one only for $n\Psi$ of the order $\log^2n$, where $\lambda$ need not be bounded. The following version needs only a large constant. Let $V(x)=n\int_0^xf$, also for $x<0$. For $B\ge0$ let `Guard` be the event that for each interval between 0 and a place $x\le b$ the number of observations in it differs from $|V(x)|$ by at most $|V(x)|/32+B$.

**Lemma 13b (`Guard.knot`).** Let `Guard` hold, and let $V(x/2)>64B$. Then each best histogram with a knot in $(x,b]$ has a knot in $[0,x]$.

*Proof.* Suppose that it has none. Let $r=2q$ be its first knot to the right of $x$, and $p$ the last one to the left of 0. Let $M=V(q)$ and $A=M/q$. Then $q>x/2$, so $M>64B$. As $x^{7/8}f$ falls, $M\ge8nqf(q)$, and $V(r)-V(q)=w\le nqf(q)\le M/8$. Let $k,y,z$ be the numbers of observations in $[p,0)$, $[0,q)$ and $[0,r)$, the last one with the count of the knot at $r$. The guards give
$$y\ge\tfrac{31}{32}M-B\ge\tfrac{61}{64}M,\qquad z\le\tfrac{33}{32}(M+w)+B .$$

*No $p$.* If $r$ is the first knot and the domain is bounded to the left, the left count of $r$ is 0, but $z>0$. If the domain is not bounded, a new knot at 0 adds the bin $[0,r)$ with $n^2$ times the loss $z(z-2(M+w))/r<0$. Both are false.

*One cut.* Let $p=-s$. A bin with the count $c$, the length $h$ and the expected number $v$ has $n^2$ times the loss $c(c-2v)/h$. Put $H=c/h$ and $e=H-2v/h$. If the bin is cut into two parts, the loss times $n^2$ falls by (`cut_gain`)
$$\frac{h_1h_2}{h_1+h_2}\,(H_1-H_2)(e_2-e_1).$$
So it is enough to find a cut with $H_1>H_2$ and $e_1<e_2$, or with both the other way round (`one_cut`). Let $L=-V(p)$.

*Case 1: $k+y\ge\frac A3(s+q)$.* Cut at $q$. Then $H_1\ge A/3$. On the right $z-y\le\frac{33}{32}\cdot\frac98M-\frac{31}{32}M+2B<\frac M3$, so $H_2<A/3$, and $z\ge y$ gives $e_2\ge-2w/q\ge-\frac A4$. The guards give $k+y\le\frac{33}{32}(L+M)+2B$, so $2(L+M)-(k+y)\ge\frac78(k+y)-\frac M{24}$. With $s+q>q$ this gives $e_1\le-\frac78H_1+\frac M{24(s+q)}<-\frac7{24}A+\frac A{24}=-\frac A4\le e_2$.

*Case 2: $k+y<\frac A3(s+q)$.* Cut at $0$. From $y\ge\frac{61}{64}Aq$ we get $k<\frac A3s-\frac{119}{192}Aq$, so $H_1<\frac A3$. But $H_2=\frac z{2q}\ge\frac{61}{128}A>\frac A3$. For the other factor, $z-2(M+w)\le-\frac{31}{32}(M+w)+B\le-\frac{61}{64}M$, so $e_2\le-\frac{61}{128}A$. The guards give $L\le\frac{32}{31}(k+B)$, so $2L-k\le\frac98k+\frac M{24}$. With the bound for $k$ this is less than $\frac38As$. So $e_1>-\frac38A>e_2$. $\square$

*The probability of the guards (`guard_event`).* In the Poisson model `Edge.lineBound` bounds the probability that the guards fail on one side of 0 by $4e^{-B/32}$. The law of $f$ gives $(-\infty,0)$ and $[0,b]$ each a probability less than 1. So `Zone.Cut.transfer_event` can be used on each side separately, with a constant $C$ that does not depend on $B$. For a large $B$ the guards hold for $n$ observations with a probability near 1.

*Proof of Theorem 13a.* By `Gap.shared_likely` all best histograms have a common knot $\tau$ in a fixed window of the zone, with probability $\to1$.

*Pole.* Choose $B$ for the guards, then $N$, and put $W=2NM_0$ and $m=2(64B+1)+W$. For large $n$ let $V(c)=2(64B+1)$ and $V(d)=m$. Then $\lambda\le1$ on $[c,d]$, $d<\tau$, and $V(c/2)\ge\frac89V(c)>64B$. By Lemma 13b each best histogram has a knot in $[0,c]$. Its part between this knot and $\tau$ is a best list (`part_some`), so it has the two knots in $[c,d]$. $X_i$ is the one farther from the pole.

*Tail.* Let $n\Psi(d)=1$ and $n\Psi(c)=m=W+1$. For large $n$, $\lambda\le1$ on $[c,d]$ and $\tau<c$. The part of a best histogram beyond $\tau$ is a best list without a last knot (`part_none`), so it has the two knots. $X_i$ is the one nearer to the base.

In both cases all observations beyond $X_i$ are in $[c,d]$ or beyond it, where the expected number is $m$. By Markov's inequality (`few_event`) their number is at most $\delta\sqrt n$, except with probability $m/(\delta\sqrt n)\to0$. Each of the at most four events fails with probability at most $\delta/4$. $\square$

## 10. A knot at the base

**Theorem 14 (`BaseKnot`).** If $f$ is curved on $(a,b)$, then with probability $\to1$ some observation in $(a,b)$ is a knot of all best histograms, with the same left count.

*Proof.* A knot of a best histogram with a force, at a place where $f$ is continuous, is at an observation, as otherwise it could move to both sides with the same count (`obs_of_force`). Almost surely it is a knot of all best histograms (`Gap.common_knots`). So we show that with probability $\to1$ a best histogram has a knot with a force in $(a,b)$. Suppose that there is none. Work with $f$ and $H=c/(nh)$.

*One bin.* On a compact window let $f\ge\gamma>0$ and $|f'|,|f''|\le C$. A bin $[x,y]$ of length $h$ has a height $H$ and a mean $m$ of $f$. Let $E_x=H^2-2Hm+2Hf(x)$ and $E_y$ be its energies, $u=\sqrt{E_x}$ and $v=\sqrt{E_y}$. Then $v^2-u^2=2H(f(y)-f(x))$ and
$$\Bigl(\frac{u+v}2\Bigr)^2+\Bigl(\frac{v-u}2\Bigr)^2=H^2-2H\tau,\qquad\tau=m-\frac{f(x)+f(y)}2=O(h^2).$$
If $u\ge\gamma/2$ or $v\ge\gamma/2$, and $h$ is small, then $v-u=O(h)$. So $H=\frac{u+v}2+O(h^2)$ and
$$v-u=\frac{2H}{u+v}(f(y)-f(x))=f(y)-f(x)+O(h^3).$$

*The row.* Without a force the energies of neighbouring bins are equal at their common knot. So $\sqrt E-f$ changes by $O(h^3)$ in each bin. Let all bins have lengths at most $\eta$. If one bin has $H\ge m-\gamma/8$, then by induction to both sides $\sqrt E-f=g+O(\eta^2)$ at all knots of the window, with one number $g$, and $H-m=g+O(\eta^2)$ in all bins. There is such a bin if the total count in the window is not much too small. Let $W(x)$ be the number of observations to the left of $x$ minus $n\int_{-\infty}^xf$, with the count of the knot if $x$ is a knot. Then for all knots $x<y$ in the window
$$W(y)-W(x)=ng\,(y-x)+O(n\eta^2).$$

*The noise.* Take $t_1<t_2<t_3$ in the window with equal distances. With probability $\to1$

* all bins there have lengths at most $\eta=n^{-3/10}$, so there are knots $k_i\in(t_i,t_i+\eta)$,
* $(W(x)-W(t_i))^2\le K\max\bigl(K,n\,|\int_{t_i}^xf|\bigr)$ for all $x$, with $K=1536\log n$ (`Edge.Pole.calm_three`).

So $W(k_i)-W(t_i)$ is at most $n^{7/20+o(1)}$ and $W(t_3)-W(t_1)$ at most $n^{1/2+o(1)}$. Hence $ng$ is at most $n^{1/2+o(1)}$ and $ng\eta$ at most $n^{1/5+o(1)}$. As $(k_3-k_2)-(k_2-k_1)=O(\eta)$,
$$W(t_1)-2W(t_2)+W(t_3)=O(n^{2/5}).$$
But the left side is a sum of $n$ independent centred bounded variables with the same law, which are not constant. By the central limit theorem the probability that it is at most $\varepsilon\sqrt n$ in size has a $\limsup$ that tends to 0 with $\varepsilon$. $\square$

*Remark.* On a window inside $(a,b)$ all best histograms agree with probability $\to1$ (`Gap.agree_window`), so it is enough to look at one of them. This does not exclude that it has no force in the window. Theorem 11 itself cannot be used with a common knot $p$ that is not an observation, since $p$ then depends on the data on its other side. So I see no way without some lower bound for the noise.

## 11. Statements and length

All statements are in `GapLastInterface.lean`, in the namespace `TameBins.Last`.

| statement | sections | files | lines |
|---|---|---|---|
| `NearEnd` | 1 | `GapLastNear` | 397 |
| `ChainLeast` | 2, 3 | `GapLastChainIneq`, `Bin`, `Move`, `Tools`, `Root`, `GapLastChain`, `Best`, `Least` | 1923 |
| `ChainDiffer` | 4, 5 | `GapLastDifferLimit`, `GapLastDiffer`, `GapLastDifferMain` | 870 |
| `SureAgree` | 6 | `GapLastAgreeNull`, `GapLastAgreeList`, `GapLastAgree` | 803 |
| `NoEmpty` | 7 | `GapLastEmpty` | 90 |
| `TipKnot` | 9 | `GapLastTipPole`, `TipCells`, `TipPlace`, `GapLastTip` | 1078 |
| `BaseKnot` | 10 | `GapBase*` | 1313 |

**Where Lean is different.**

* *Section 3, larger energies (`dom_up`).* Lean needs no limit of chains. Let $(x(t),E(t))$ be the state at the right end of a bin, and $a$ the left end at the start. Then $E(t)-E_r(a,x(t))$ is 0 at the start, and it can cross zero only upwards by Lemma 4. So it stays positive, and there is a left end for each larger $t$, to the right of $a$.
* *Section 3, the least loss (`best`).* Lean needs no compactness. The proof is by induction on the contents. Let $V(z)$ be the least loss from $z$ to $b$ with the other contents, and $e(z)$ the energy of its chain at $z$. Then $V'=e$, so the loss with the first inner knot at $z$ has the derivative $e(z)-E_r(a,z)$. This is negative near $a$ and positive near $b$, and as above it crosses zero only upwards. So there is one chain, and it has the least loss.
* *Section 5.* Lean takes $l=u/(u+C)$ for each $u>0$, so $G_c=G_{c'}$ holds on $(0,\infty)$ from the start.

**Numerical checks.** The recursion of Lemma 3 against difference quotients: for tails and poles, five knots, relative errors of about $10^{-20}$, and $10^{-9}$ to $10^{-15}$ in runs with fewer steps of bisection. The claims $\dot a>0$ and $s\ge\Phi$ of Lemma 4 for $1/(x\log^Ax)$ and the same poles, $A$ from 1.05 to 5: 2533 bins at tails and 2453 at poles, no violation. The bound $G\ge W/32$, with the better coefficients of the proof, on $10^6$ random points: no violation. The limit in Lemma 8 for five lists of contents and two values of $l$: agreement to six digits or more.
