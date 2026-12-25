# Small regions add little to the variance: a short proof

*By an AI agent. Written proof, given the results quoted in section 2. Not refereed, not in Lean. It covers critical points, jumps, zeros, poles and infinite ends of every density in the class `Shape`, in the Poisson model. Not covered: the difference between the bins of the best histogram on a flat interval and the separate problem there (quoted, section 8), and the passage to fixed $n$.*

Goal: the part `RestSmall` of [NormalInterface.lean](../lean/TameBins/NormalInterface.lean). It replaces most of [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T] and [unbounded-densities.md](unbounded-densities.md) = [U] in the proof of the normal limit. Also used: [variance-general.md](variance-general.md) = [V], [variance-h1.md](variance-h1.md) = [H1], [sparse-lean.md](sparse-lean.md).

## 1. Results

$n\ge1$ is an integer. The data are a Poisson process with intensity $nf$. $C,c>0$ are absolute constants that may change from line to line. *Problem on $I$*: the best histograms with bins in the interval $I$, both ends of $I$ are knots. $m(I)$ is the least number of occupied bins, or everywhere the greatest. If $P$ is a best histogram on an interval that attains this number, $N_P(J)$ is the number of its occupied bins with first observation in $J$.

**Arm.** An interval $U=(z,z+\vartheta)$, $t(x)=x-z$, or $U=(\Theta,\infty)$, $\Theta>0$, $t(x)=x$, or the mirror image of one of these, such that on $U$ the function $f$ is $C^1$ and positive, $f'\ne0$, and $|f'|$ is monotone. So $f$ is monotone. Take $\vartheta$ and $\Theta$ to be powers of 2. $T$ runs through the powers of 2 for which the *shell* $\{T\le t<2T\}$ is in $U$. Put
$$
\hat p(T)=T\sup_{T\le t<2T}f,\qquad G(p)=\sqrt p\,\bigl(1+\log^+\tfrac1p\bigr)^{1/6},\qquad\Lambda(U)=\sum_TG(\hat p(T)).
$$

> **Theorem A.** Let $f$ be any density on $\mathbb R$ and $U$ an arm. Let $P$ be a best histogram on an interval $I\supset U$ with the least or the greatest count. Then there are independent variables $X_1,X_2,\dots$ with
> $$\operatorname{Var}\sum_iX_i\le C\,nP(U),\qquad\Bigl\|N_P(U)-\sum_iX_i\Bigr\|_2\le C\sqrt n\,\Lambda(U).$$
> So $\operatorname{Var}N_P(U)\le C\,n\,(P(U)+\Lambda(U)^2)$.

Nothing is assumed about $f$ outside of $U$, and $C$ is absolute.

**Critical arm.** $f$ decreases in $t$ and $\frac78\le\theta(t)\le\frac98$ on $U$, $\theta=t|f'|/f$.

> **Theorem B.** Let $U$ be a critical arm. Then $\operatorname{Var}m(\bar U)\le C\,(nP(U)+1)$.
> If $P$ is as in Theorem A and $f,U$ are fixed, then $\|N_P(U)-m(\bar U)\|_2=o(\sqrt n)$.

> **Corollary.** Let $f$ satisfy `Shape`. For every $\varepsilon>0$ there are finitely many disjoint windows $W_i$, as in `IsWindow`, that carry all of $P\{f'\ne0\}$ but $\varepsilon$, such that for large $n$ in the Poisson model
> $$\operatorname{Var}\Bigl(m-\sum_iN_P(W_i)-\sum_kN_P(J_k)\Bigr)\le\varepsilon n,\qquad\Bigl\|\sum_i\bigl(N_P(W_i)-m(W_i)\bigr)\Bigr\|_2=o(\sqrt n).$$
> Here $J_k$ are the maximal flat intervals.

*Every end of a `Shape` density has a small arm.* Take a side of a point $z$, or an infinite end, where $f$ is curved. Let $L$ be the limit of $\theta$.

* $f$ is bounded near $z$: $\hat p(T)\le CT$. So $\Lambda(U)\to0$ as $\vartheta\to0$. This includes all critical points of any order, also infinite, all zeros, jumps, and infinite slopes.
* $f\to\infty$ at $z$. Integrability gives $L\le1$. If $L<1$, then $f\le Ct^{-L'}$ with $L<L'<1$, and $\hat p(T)\le CT^{1-L'}$. Again $\Lambda(U)\to0$.
* Infinite end. $f$ decreases and $L\ge1$. If $L>1$ (or $L=\infty$), $\hat p(T)\le CT^{1-L'}$ with $1<L'<L$, and $\Lambda(U)\to0$ as $\Theta\to\infty$.
* In the two cases that remain, a pole or an infinite end with $L=1$, a small arm is critical.

`LogShape` is not needed.

**Is there one inequality $\operatorname{Var}m_S\le C\,\mathbb E(\text{observations in }S)$?** For one arm this is Theorem A and B, up to the term $\Lambda^2$. For all monotone densities I have neither a proof nor a counterexample. Section 9 has the simulations and says what is missing. For the normal limit it is not needed.

**Why it is short.** Three ideas.

1. *Compare the best histogram with the separate problems on pieces of the arm*, for the **same** data. The error is a sum of $L^2$ norms, and this sum converges geometrically at every end that is not critical. No independence of far pieces is needed, and no inequality of Efron and Stein. (Section 5.)
2. *No long bins.* A bin that contains a stretch of $H$ local units can be cut inside of the stretch at a profit, with probability $1-Ce^{-cH^3}$ up to a logarithm, for **every** density outside of the stretch. For monotone $f$ the logarithm disappears. The proofs have a few lines and replace the guards in changing units of [A, sections 4, 5]. (Section 3.)
3. *For critical ends: Efron and Stein with cuts for the same data.* A resampled piece changes the count only through the piece and through the effect of a cut at its two ends. (Section 6.)

Forced knots are used only where they are in Lean already: inside of a stretch on which, after an affine map, $f$ lies between two constants and $f'$ too. The only new forced knot is the one in section 7, for the region where the observations are sparse.

## 2. Tools

**Costs.** A bin of length $h$ with $c$ observations, and $y=n\int f$ over it, has the cost $e=\frac{c(c-2y)}h$. Put $W=c-y$ and $F=\frac yh$, the mean of $nf$. So $e=\frac{W^2}h-hF^2$. If a bin is cut into pieces with $(h_k,W_k,F_k)$, the sum of the costs changes by
$$
\sum_k\frac{W_k^2}{h_k}-\frac{W^2}h-\sum_kh_k(F_k-F)^2,\tag{2.1}
$$
and for two pieces by $\frac{h_1h_2}h\bigl[(\frac{W_1}{h_1}-\frac{W_2}{h_2})^2-(F_1-F_2)^2\bigr]$. A bin of infinite length has cost $0$. All statements below hold for it as a limit. A knot is a place with a left or a right count. Suprema of $|W|$ over intervals include both.

**Exponential inequalities.** Let $w_v$ be a centred Poisson process of rate one.
$$
\Pr(\exists v\ge0:|w_v|\ge a+\mu v)\le2e^{-\mu a}\quad(0<\mu\le1),\tag{2.2}
$$
$$
\Pr\bigl(\sup_{v\le v_0}|w_v|\ge x\bigr)\le2\exp\bigl(-\tfrac14\min(x^2/v_0,x)\bigr).\tag{2.3}
$$
*Proof.* $\exp(\theta w_v-v(e^\theta-1-\theta))$ is a martingale and $e^{\pm\theta}-1\mp\theta\le\theta^2$ for $0\le\theta\le1$. Use $\theta=\mu$ for (2.2) and $\theta=\min(\frac x{2v_0},1)$ for (2.3). $\square$

From a fixed point $p$ outwards, $W$ is such a process in the time $n\int f$.

**Zones and units.** A *zone* is an interval $Z$ with numbers $\varphi,s>0$ such that $\frac\varphi4\le f\le\varphi$, $f'$ has no change of sign and $s\le|f'|\le8s$ on $Z$. Units:
$$
\ell=\Bigl(\frac\varphi{ns^2}\Bigr)^{1/3},\qquad N=n\varphi\ell,\qquad K=\frac{|Z|}\ell .
$$
Then $ns\ell^2=\sqrt N$ and $s\ell/\varphi=N^{-1/2}$. As $s|Z|\le\varphi$, $K\le\sqrt N$. So $K\ge K_0$ implies $N\ge K_0^2$.

**Quoted.**

* **(Q1) Cuts.** There are absolute $b,K_0$ such that for a zone with $K\ge K_0$ and a row of $k$ consecutive blocks in $Z$, each of a length between $b\ell$ and $2b\ell$: up to a probability of $Ce^{-c\sqrt k}$ one of the blocks $B$ has a *cut*, that is an observation $\tau\in B$ such that every best histogram on every interval $I'$ with $B\subset I'\subset Z$ has the knot $\tau$ with its left count. This is `exists_local_cuts` in [PiecesLocal.lean](../lean/CountClt/PiecesLocal.lean), a theorem uniform over a class of densities. The affine map: with $n'=\lfloor n\varphi^2/s\rfloor$ and $\sigma=n\varphi/n'$ the problem on $Z$ is the problem for $(g,n')$ with $nf(x)=n'\sigma\,g(\sigma(x-x_0))$. On the image $\frac14\le g\le1$ and $\frac12\le|g'|\le16$, $n'^{1/3}\asymp\sqrt N$, and lengths of $\ell$ go to lengths of about $n'^{-1/3}$. (If the image is too long to be continued to a density on $[0,1]$, divide $Z$ into a bounded number of zones first. The continuation is chosen with slopes different from zero.)
* **(Q2) Envelope** [V, Lemma 1], [H1, (5)]. Let $J$ be an interval with $n|J|\operatorname{osc}_J(f)^2\le P(J)/|J|$. The number of bins of a best histogram on an interval $\supset J$ with first observation in $J$ is at most a function $Y_J$ of the data in $J$ with $\|Y_J\|_q\le C_q\sqrt{nP(J)}$ if $nP(J)>4$, and $Y_J=N(J)$, the number of observations, otherwise.

*Consequences of (Q2).* I write $M(J)$ for the sum of such bounds over a partition of $J$. It bounds all counts $N_P(J)$, and $m(J')$ for $J'\subset J$.

* If $J\subset Z$ has $\kappa\ge1$ units and $K\ge K_0$, then $\|M(J)\|_6\le C\kappa\sqrt N$. (Pieces of length $c\ell$.)
* If $J\subset Z$ has at most $\kappa_0$ units, then $\|M(J)\|_2\le C_{\kappa_0}\sqrt{n\varphi|J|}$. (At most $C\kappa_0+1$ pieces. If a piece has $\mu\le4$ expected observations, use $\|N(J)\|_2=\sqrt{\mu+\mu^2}\le\sqrt{5\mu}$.) The same holds if on $J$ only $\frac\varphi4\le f\le\varphi$ and $|f'|\le s$ are known, with $s$ in the units.

**Lemma 1 (one zone).** If $K\ge K_0$, then $\operatorname{Var}m(Z)\le CKN\le Cn\,P(Z)$.

*Proof.* Divide $Z$ into $k\le CK$ blocks $c_1,\dots,c_k$ as in (Q1), with ends $y_0<\dots<y_k$. For $y=y_j$ inside of an interval $I'=[y_i,y_{i'}]$ let $\Delta(y)=m(I')-m(I'\cap\{x<y\})-m(I'\cap\{x>y\})$. Let the $r$-th block to the right of $y$ be the first with a cut, or let there be no cut to the right of $y$ in $I'$. The best histograms on $I'$ and on $I'\cap\{x>y\}$ share this cut (or the end of $I'$), and beyond a shared knot the least counts are equal. The same holds to the left. So $|\Delta(y)|\le\sum_r2M(c)\mathbf 1\{\text{no cut in the }r-1\text{ blocks before }c\}$, where $c$ is the $r$-th block on either side. By Hölder $\|\Delta(y)\|_2\le C\sum_r\sqrt N\,e^{-c\sqrt r}\le C\sqrt N$. Now use Lemma 2 below. $\square$

**Lemma 2 (Efron and Stein with cuts).** Let the interval $I$ be divided into cells $c_1,\dots,c_k$ from left to right. Let $\Delta_i=m(I)-m(I_{<i})-m(c_i)-m(I_{>i})$, with $I_{<i},I_{>i}$ the unions of the cells before and after $c_i$. Then
$$
\operatorname{Var}m(I)\le2\sum_i\bigl(\operatorname{Var}m(c_i)+\mathbb E\Delta_i^2\bigr).
$$
*Proof.* Let cell $i$ be drawn again. $m(I_{<i})$ and $m(I_{>i})$ do not change. So the change of $m(I)$ is the change of $g=m(c_i)+\Delta_i$. The mean square of the change is $2\,\mathbb E\operatorname{Var}(g\mid\text{other cells})\le4\operatorname{Var}m(c_i)+4\,\mathbb E\Delta_i^2$, as $m(c_i)$ does not depend on the other cells. Use the inequality of Efron and Stein. $\square$

$\Delta_i$ is a sum of two terms $\Delta(y)$: a cut at the left end of $c_i$ in the problem on $I$, then a cut at the right end in the problem on what is right of it.

*So one needs only this: a cut at a fixed place, for the same data, changes the count by $O(\sqrt N)$ in $L^2$. Two different samples are never compared.*

## 3. No long bins

A *stretch* is an interval $E$ of $H\ge1$ units in a zone $Z$, $|E|=H\ell$. Then $H\le K\le\sqrt N$.

**Lemma 3 (any density).** Let $f$ be any density on $\mathbb R$ and $E$ a stretch. The probability that some best histogram on some interval has a bin that contains $E$ is at most
$$
C\Bigl(1+\log^+\frac1{\varphi|E|}\Bigr)e^{-cH^3}.
$$

*Proof.* Let $p_1<p_2<p_3$ divide $E$ into four equal parts. Cut a bin $[l,r)\supset E$ at $p_1,p_2,p_3$, and number the pieces from left to right. All have length at least $\frac{|E|}4$. Put $\mathcal H=n^2s^2|E|^3=H^3n\varphi$ and
$$
\Theta(F)=\mathcal H\ \text{ if }F<8n\varphi,\qquad\Theta(F)=\max(\mathcal H,|E|F^2)\ \text{ otherwise}.
$$
*Gain.* Let $\beta=\sum h_k(F_k-F)^2$. For two pieces $j,k$ we have $\beta\ge\frac{h_jh_k}{h_j+h_k}(F_j-F_k)^2\ge\frac{|E|}8(F_j-F_k)^2$. Since $f$ is monotone on $E$ with slope at least $s$, $|F_2-F_3|\ge\frac{ns|E|}4$. So $\beta\ge\frac{\mathcal H}{128}$. If $F_k\ge8n\varphi$ for some $k$, then $F_2\le n\varphi\le\frac18F_k$ and $\beta\ge\frac{|E|}{11}F_k^2$. So $\beta\ge\frac1{128}\max_k\Theta(F_k)$.

*Noise.* Let $\vartheta_0=\frac1{1000}$. Suppose that $W(J)^2\le\vartheta_0\,h\,\Theta(F)$ for the pieces $J=[l,p_1),[p_1,p_2),[p_2,p_3),[p_3,r)$, with $h=|J|$ and $F$ the mean of $nf$ on $J$. Then $\sum W_k^2/h_k\le\frac4{1000}\max\Theta(F_k)<\beta$, and by (2.1) the cuts gain. So the bin is in no best histogram.

*Probability.* It remains to bound the probability that the inequality fails for some $J=[l,p_1)$. The others are the same or easier. Let $h\in[2^m,2^{m+1})\frac{|E|}4$, $m\ge0$. Note that $n\varphi|E|=HN\ge H^3$.

* $F<8n\varphi$. Then $n\int_Jf\le v:=\min(2^{m+2}HN,n)$. Failure means that $|W|\ge x$ with $x^2=\vartheta_02^{m}H^4N/4$. So $\frac{x^2}v\ge\frac{\vartheta_0H^3}{16}\max(1,\frac{2^{m+2}HN}n)$ and $x\ge\frac{\sqrt{\vartheta_0}}2\,2^{m/2}H^3$. By (2.3) the sum over $m$ is at most $Ce^{-cH^3}(1+\log^+\frac n{HN})$, and $\frac n{HN}=\frac1{\varphi|E|}$.
* $2^jn\varphi\le F<2^{j+1}n\varphi$, $j\ge3$. Then $\frac14 2^{m+j}HN\le n\int_Jf\le v:=2^{m+j}HN$, and since $n\int f=n$ only $m\le2+\log_2^+\frac n{HN}$ occur. Here $x^2\ge\frac{\vartheta_0}42^{m+2j}(HN)^2$. So $\frac{x^2}v\ge\frac{\vartheta_0}42^jHN$ and $x\ge\frac{\sqrt{\vartheta_0}}22^jHN$. Sum over $j$ and $m$. $\square$

**Lemma 4 (monotone density).** Let $f$ be monotone on $I$, $E=[\alpha,\beta]\subset I$ a stretch with midpoint $p$, and $\Phi(x)=n\bigl|\int_p^x|f-f(p)|\bigr|$. If a best histogram on an interval in $I$ has a bin $[l,r)\supset E$, then
$$
|W(l,p)|\ge\Phi(l)\qquad\text{or}\qquad|W(p,r)|\ge\Phi(r).\tag{3.1}
$$
The probability that $|W(l,p)|\ge\frac12\Phi(l)$ for some $l\le\alpha$, or $|W(p,r)|\ge\frac12\Phi(r)$ for some $r\ge\beta$, is at most $4e^{-cH^3}$.

*Proof.* Cut at $p$. As $f$ is monotone, $nf(p)$ is between $F_1$ and $F_2$. So $|F_1-F_2|=\frac{\Phi(l)}{h_1}+\frac{\Phi(r)}{h_2}$. The cut does not gain, so by (2.1) this is at most $\frac{|W(l,p)|}{h_1}+\frac{|W(p,r)|}{h_2}$. This is (3.1).
$\Phi$ is a convex function of the distance $x$ to $p$, because $|f-f(p)|$ grows with the distance. Let $x_0=\frac{H\ell}2$. For $x\ge x_0$, $\Phi(x)\ge\Phi_0\frac x{x_0}$ with $\Phi_0:=\Phi(x_0)\ge\frac{ns x_0^2}2=\frac{H^2\sqrt N}8$. The time is at most
$$
v\le n\varphi x+\Phi(x)\le\Bigl(1+\frac{n\varphi x_0}{\Phi_0}\Bigr)\Phi(x)\le\Bigl(1+\frac{4\sqrt N}H\Bigr)\Phi(x)\le\frac{5\sqrt N}H\Phi(x).
$$
So $\frac12\Phi(x)\ge\frac14\Phi_0+\mu v$ with $\mu=\frac H{20\sqrt N}\le1$. By (2.2) the probability is at most $2e^{-\mu\Phi_0/4}\le2e^{-H^3/640}$ on each side. $\square$

*There are no units outside of $E$ in Lemma 4.* The larger $|f-f(p)|$ is, the more noise is allowed, and convexity does the rest. This is what [A, Lemma 2 and Lemma 4] do with two guards and several cases.

## 4. Good zones

Let $Z=[a,b]$ be a zone with $K\ge K_0$, and $H=K^{1/8}$, with $K_0$ so large that $6H\le K$ and $H\ge8b$. Let $E_1,E_2,E_3$ be the first three stretches of $H$ units from $a$ inwards, and $E_1',E_2',E_3'$ the first three from $b$ inwards. For an interval $I\supset Z$ let $S_Z$ be the event that

* no best histogram on $I$ or on $Z$ has a bin that contains one of the six stretches,
* one of the blocks of a row in $E_2$ has a cut, and also one of a row in $E_2'$.

**Lemma 5.** On $S_Z$ the best histograms on $I$ and on $Z$ share a knot $\tau_1\in E_2$ and a knot $\tau_2\in E_2'$, with the same left counts. So
$$
|N_P(Z)-m(Z)|\le2M(E_1\cup E_2)+2M(E_1'\cup E_2')\ \text{ on }S_Z,\qquad|N_P(Z)-m(Z)|\le M(Z)\ \text{ always},
$$
and $\Pr(S_Z^c)\le C\bigl(1+\log^+\frac1{\varphi\ell}\bigr)e^{-cK^{1/16}}$.

*Proof.* A histogram without a bin over $E_1$ and without one over $E_3$ has a knot in $E_1$ and a knot in $E_3$. Between these two it is best for the problem there, which lies in $Z$. So it has the cut in $E_2$. Between $\tau_1$ and $\tau_2$ all best histograms may be exchanged. So the one with the least number of bins has the least number there, on $I$ and on $Z$. The probability is Lemma 3 and (Q1) with $k\ge cH$ blocks. $\square$

*Remark.* It is enough that a best histogram on $I$ is best on an interval with ends outside of the stretches. So $I$ may be any interval that contains the three stretches at the end in question.

## 5. Proof of Theorem A

**Division of the arm.** Fix a shell $\{T\le t<2T\}$ and a number $\varphi=2^i$. The part of the shell with $\frac\varphi2<f\le\varphi$ is an interval $Y$, since $f$ is monotone. Put $s_*=(\frac\varphi{nT^3})^{1/2}$. This is the slope whose unit is $T$. As $|f'|$ is monotone, the following sets are intervals:

* the *flat part* $\{x\in Y:|f'|<s_*\}$,
* the zones $Z_k=\{x\in Y:2^{k-1}s_*\le|f'|<2^ks_*\}$, $k\ge1$, with the units
$$
\ell_k=T\,2^{-\frac23(k-1)},\qquad\sqrt{N_k}=\sqrt{n\varphi\ell_k}=\sqrt{n\varphi T}\;2^{-\frac13(k-1)},\qquad K_k=\frac{|Z_k|}{\ell_k}\le2^{\frac23(k-1)} .
$$
$Z_k$ is *good* if $K_k\ge K_0$, and *bad* otherwise. Let the $X_i$ be the numbers $m(Z)$, $Z$ good, for all $T$ and $\varphi$. They are independent, and by Lemma 1 $\operatorname{Var}\sum X_i\le C\,nP(U)$.

**The rest** for one pair $(T,\varphi)$, in $L^2$.

* *Flat part.* It has at most one unit of the slope $s_*$. So its count is at most $C\sqrt{n\varphi T}$ by (Q2).
* *Bad zones.* $\|M(Z_k)\|_2\le C\sqrt{n\varphi|Z_k|}\le C\sqrt{n\varphi K_0\ell_k}=C\sqrt{n\varphi T}\,2^{-\frac13(k-1)}$.
* *Good zones on $S_Z$.* By Lemma 5 the difference is at most the count in $4H$ units. As $H=K_k^{1/8}\le2^{\frac1{12}(k-1)}$, its norm is at most $CH\sqrt{N_k}\le C\sqrt{n\varphi T}\,2^{-\frac14(k-1)}$.
* *Good zones off $S_Z$.* $\|M(Z_k)\mathbf 1_{S_Z^c}\|_2\le\|M(Z_k)\|_3\Pr(S_Z^c)^{1/6}$ with $\|M(Z_k)\|_3\le CK_k\sqrt{N_k}$. Since $K^{}e^{-cK^{1/16}}\le C$ and $\log^+\frac1{\varphi\ell_k}\le\log^+\frac1{\varphi T}+k$, this is at most $C\sqrt{n\varphi T}\,2^{-\frac13(k-1)}\bigl(1+k+\log^+\frac1{\varphi T}\bigr)^{1/6}$.

The sum over $k$ is at most $C\sqrt n\,G(\varphi T)$. The sum over $\varphi=2^i$ in one shell is geometric and at most $C\sqrt n\,G(\hat p(T))$. The sum over $T$ is $C\sqrt n\,\Lambda(U)$. $\blacksquare$

*Remarks.*

* The norms may be added because units shrink geometrically when $|f'|$ grows. This is the only use of the monotonicity of $|f'|$. At a critical point of infinite order most of the good zones are short, and the sum does not see how many there are.
* The proof is the same for all orders. There is no threshold that depends on $n$, and no row of blocks across zones.
* No bin has to stay on one side of $z$. A bin that crosses $z$ is excluded from the stretches by Lemma 3, which asks nothing of $f$ elsewhere.

**Windows.** Let $W=[u,w]$ be compact, with $f\in C^2$, $f>0$ and $f'\ne0$ near $W$. Use Lemma 5 at the two ends of $W$ only, with $H=n^{1/24}$. Then $\|N_P(W)-m(W)\|_2\le C_f\,n^{\frac1{24}+\frac13}=o(\sqrt n)$.

## 6. Proof of Theorem B: the variance

Here norms cannot be added: $\sum_T\sqrt{\hat p(T)}$ may be infinite, for example for $f\sim\frac1{x\log^2x}$. Lemma 2 takes their place.

Let $U$ be a critical arm, $F=nf$, $\lambda(t)=t\,F(t)$, and $V$ the mass $n\int f$. $F$ decreases in $t$. By $|\theta-1|\le\frac18$, for $t<t'$ in $U$
$$
2^{-1/8}\le\frac{\lambda(2t)}{\lambda(t)}\le2^{1/8},\qquad\lambda(t')\le\lambda(t)\Bigl(\frac{t'}t\Bigr)^{1/8},\qquad\frac{f(t)}{f(t')}\ge\Bigl(\frac{t'}t\Bigr)^{7/8}.\tag{6.1}
$$

**Cells and sites.** The absolute constants are chosen in the order $\lambda_0$, $B=12$, $g$, $M=2g+1$, $M\ge\lambda_0$.

* *Dense shell:* a shell on which $\lambda\ge\lambda_0$ somewhere. It is a bounded number of zones with $K\asymp\lambda^{1/3}$ and $N\asymp\lambda^{2/3}$, since $f$ and $f'$ vary by a bounded factor. For simplicity I write as if it were one zone. It is a cell and a *site*.
* *Runs of other shells.* Take a maximal run of shells that are not dense. If its mass is less than $M$ it is one cell, and not a site. Otherwise divide it into *sparse blocks* of mass between $M$ and $2M$. Each is a cell and a site. $\lambda\le\lambda_0$ on it. (At an infinite end and at a pole there is a last run with infinitely many shells. It has finite mass.)

Every site has mass at least $1$. Number the sites in the direction of $t$. Let $a_j=\sqrt{\text{mass}}$ for a cell $j$ that is a site and $a_j=1$ for the other cells. A cell that is not a site has a dense shell next to it, or it is all of $U$, and then Theorem B is trivial. So $\sum a_j^2\le C(nP(U)+1)$.

**Good sites.** For each site $i$ there will be an event $S_i$ with these properties.

* **(S1)** If $S_i$ holds, then all best histograms on all intervals $I'\subset\bar U$ that contain site $i$ share a knot in site $i$, with the same count. In a dense shell they share one near each end: with $H=K^{1/8}$, within $2H$ units of the end.
* **(S2)** There are events $S_i^{(q)}$, $q\ge3$, that depend on the data in the sites $i-q,\dots,i+q$ and the cells between them, with $\Pr(S_i^{(q)})\ge p_1>0$ and $\Pr(S_i^{(q)}\setminus S_i)\le Ce^{-cq}$.
* **(S3)** $\Pr(S_i^c)\le C\lambda_i^{-6}$ for a dense shell with $\lambda\asymp\lambda_i$.

**Rows.** *The probability that $S_i$ fails for $u$ consecutive sites is at most $Ce^{-c\sqrt u}$.* Proof: let $q=\lceil\sqrt u\,\rceil$. Among the $u$ sites choose at least $c\sqrt u$ at mutual distance $2q+1$. Their events $S_i^{(q)}$ are independent. All fail with probability at most $(1-p_1)^{c\sqrt u}$. Otherwise $S_i^{(q)}\setminus S_i$ holds for one of them. $\square$

**Conclusion.** Let $y$ be the point between the cells $i$ and $i+1$, in a problem on a union $I'$ of cells, and $\Delta(y)$ as in the proof of Lemma 1. By (S1) only the cells up to the first good site on each side count, and in a good dense shell only $2H$ units next to its end. So
$$
|\Delta(y)|\le\sum_j2\,\mathbf 1\{\text{all sites between }y\text{ and }j\text{ fail}\}\,\bigl(M(\text{end of }j)+M(j)\mathbf 1_{S_j^c}\bigr).
$$
For a dense shell $\|M(\text{end})\|_6\le CK^{1/8}\sqrt N\le Ca_j$, and $\|M(j)\|_6\,\Pr(S_j^c)^{1/6}\le CK\sqrt N\,\lambda_j^{-1}\le Ca_j$, as $K\sqrt N\asymp\lambda^{2/3}$. For all other cells $M(j)$ is the number of observations, with a bounded norm. By Hölder with three factors
$$
\|\Delta(y)\|_2\le C\sum_je^{-c\sqrt{|i-j|}}a_j,\qquad\sum_y\|\Delta(y)\|_2^2\le C\sum_ja_j^2 .
$$
(Between two sites there is at most one cell that is not a site.) Moreover $\operatorname{Var}m(j)\le Ca_j^2$, by Lemma 1 for a dense shell and by $m\le N(j)$ otherwise. Lemma 2 gives $\operatorname{Var}m(\bar U)\le C(nP(U)+1)$.

**Dense shells.** Use the six stretches of section 4. $S_i$: for each of them, with midpoint $p$,
$$
|W(l,p)|<\Phi(l),\qquad|W(p,r)|<\Phi(r)
$$
for all $l,r\in\bar U$ on the two sides of the stretch, and there are cuts in $E_2$ and in $E_2'$. (S1) is Lemma 4 with the proof of Lemma 5. $S_i^{(q)}$ asks for the cuts, and for $|W|\le\frac12\Phi$ only if $l$ and $r$ are within $q$ sites. By Lemma 4 and (Q1) $\Pr(S_i^{(q)})\ge1-Ce^{-cK^{1/16}}$. This is at least $\frac12$ for $\lambda_0$ large. The same bound holds for $S_i$, which gives (S3).

*Far away.* Let $z_q$ be the outer end of site $i-q$ or of site $i+q$, and $l$ beyond $z_q$. (The notation is for smaller $t$.) The sites $i-2,i-3,\dots$ lie at $t\le\frac12t(p)$, because site $i-1$ contains a full shell, or has mass $\ge M\ge\lambda_0$ with $\lambda\le\lambda_0$. There $f\ge1.8f(p)$ by (6.1), so $|f-f(p)|\ge\frac f3$. In the other direction $f\le2^{-7/8}f(p)$ and again $|f-f(p)|\ge\frac f3$. So
$$
\Phi(z_q)\ge\tfrac13(q-1),\qquad\Phi(l)\ge\Phi(z_q)+\tfrac13V(l,z_q).
$$
If $|W(z_q,p)|\le\frac12\Phi(z_q)$ and $|W(l,p)|\ge\Phi(l)$, then $|W(l,z_q)|\ge\frac16(q-1)+\frac13V(l,z_q)$. By (2.2) this happens for some $l$ with probability at most $2e^{-(q-1)/18}$. This is (S2). The sparse blocks are in section 7.

## 7. The forced knot where observations are sparse

Let $[x,x_2]$ be an interval in a sparse block. (So $\lambda\le\lambda_0$ on it. $t$ grows to the right.) Let $\tau$ be its only observation, with $V(x,\tau)\ge g$ and $V(\tau,x_2)\ge g$. For an interval $I'\supset[x,x_2]$ in $\bar U$ assume for all $a\le x$ and $r\ge x_2$ in $I'$
$$
N[a,x)\le\tfrac32V(a,x)+B,\qquad N(\tau,r)\le2V(\tau,r)+B .\tag{7.1}
$$

**Lemma 6.** There is $g_0(\lambda_0,B)$ such that for $g\ge g_0$ every best histogram on $I'$ has a knot at $\tau$ with the right count.

*Facts.* (i) $hF(r)\le\lambda(r)$ for a bin $[l,r)$, since $h\le t(r)$. (ii) *Growth:* let $\lambda(w)\le\lambda_0$, $w<r$, $R=\frac{t(r)}{t(w)}$ and $y=V(w,r)$. By (6.1) $y\le\lambda_0R^{1/8}\log R\le8\lambda_0R^{1/4}$. So $R\ge(\frac y{8\lambda_0})^4$. In particular, for $y\ge\frac g2$, $\rho=\frac1{R-1}=\frac{t(w)}{t(r)-t(w)}$ and $g\ge g_0$
$$
(2y+B+1)^2\rho^2+2\rho\,(3y+B+2)\le\tfrac18 .\tag{7.2}
$$
(iii) *Cutting $[l,r)$ at $w$:* let $c_1\ge1,y_1,h_1$ and $c_2,y_2,h_2$ belong to the two parts, $h_1\le t(w)$. The cost of the second part minus the cost of the whole bin is at most
$$
\frac{c_1(1+y_1)}{t(w)}\bigl[c_2^2\rho^2+2\rho(y_2+c_2+1)\bigr],\qquad\rho=\frac{t(w)}{h_2}.
$$
This is in the proof of Lemma D2 of [sparse-lean.md](sparse-lean.md): $\frac1{h_2}-\frac1h\le\frac{t(w)}{h_2^2}$, and $c_2(c_2-2y_2)-(c_1+c_2)(c_1+c_2-2y_1-2y_2)\le2c_1y_2+2(c_1+c_2)y_1\le2c_1(1+y_1)(y_2+c_2+1)$.

*Step 1: there is a knot $a'$ with $V(a',\tau)\ge\frac g2$ and no observation in $[a',\tau)$.* Let $V(w,\tau)=\frac g2$. If $w$ is a knot, take $a'=w$. Otherwise let $[l,r)$ be the bin with $l<w<r$, $c_1=N[l,w)$ and $y_1=V(l,w)$. If $c_1=0$, take $a'=l$. Suppose $c_1\ge1$. Then $l<x$, $y_1\ge\frac g2$ and by (7.1) $c_1\le\frac32(y_1-\frac g2)+B\le\frac32y_1-\frac g2$, for $g\ge4B$.

* *Let $r\le\tau$, with the left count if $r=\tau$.* All $c_1$ observations of the bin are left of $x$. Move $r$ to the left by a little. With $y=V(l,r)\ge y_1$ the cost of the bin has the derivative $\frac{c_1(2y-c_1-2hF(r))}{h^2}\ge\frac{c_1}{h^2}(\frac34g-2\lambda_0)>0$ in $r$. The next bin $[r,r')$, with $c',y',h'$, has the derivative $\frac{c'(c'-2y'+2F(r)h')}{h'^2}\ge0$ in $r$, since $y'\le F(r)h'$. So the cost falls. This is a contradiction.
* *Let $r>\tau$, or $r=\tau$ with the right count.* In the second case the claim of the lemma holds. In the first cut at $w$. Here $c_2\le1+2y_2+B$ and $y_2\ge\frac g2$. By (iii) and (7.2) the cost changes by at most $\frac{c_1}{t(w)}\bigl[-(\frac12y_1+\frac12g)+\frac18(1+y_1)\bigr]<0$. This is a contradiction.

*Step 2.* Let $[l,r)$ be the bin with the observation $\tau$. So $a'\le l$. Suppose that $r>\tau$. Put $A=V(a',\tau)\ge\frac g2$, $c_2=N(\tau,r)$, $y_2=V(\tau,r)$. Replace the bins between $a'$ and $r$ by $[a',\tau]$ and $(\tau,r)$. The first one costs $\frac{1-2A}{h_a}$, $h_a=\tau-a'\le t(\tau)$.

* *$c_2\ge1$.* Then $y_2\ge g$. By (iii) at $\tau$, with $c_1=1$ and $y_1=V(l,\tau)\le A$, the cost changes by at most $\frac1{t(\tau)}[1-2A+\frac18(1+A)]<0$.
* *$c_2=0$.* The second new bin costs $0$. The old one costs $-Q$ with
$$
Q=\frac{2V(l,\tau)-1+2y_2}{(\tau-l)+(r-\tau)}.
$$
  Here $y_2\le F(\tau)(r-\tau)$ and $2F(\tau)\le\frac{2\lambda_0}{t(\tau)}<\frac{2A-1}{h_a}$. And $\frac{2V(l,\tau)-1}{\tau-l}\le\frac{2A-1}{h_a}$, because this quotient grows if $l$ moves to the left: $F$ to the left of $l$ is at least the mean of $F$ on $[l,\tau]$. So $Q<\frac{2A-1}{h_a}$, and the replacement gains.

So $r=\tau$ with the right count. $\square$

**The events for a sparse block.** Let $x$ be the start of the block. $S_i$: no observation in the first $g$ units of mass, exactly one in the next unit, none in the $g$ units after that, and (7.1) for all $a,r\in\bar U$. (S1) is Lemma 6. $S_i^{(q)}$: the same with (7.1) replaced by $N[a,x)\le\frac54V(a,x)+B$ and $N(\tau,r)\le\frac32V(\tau,r)+B$, for $a$ and $r$ within $q$ sites. The three parts of the event use disjoint data. By (2.2) the guards fail with probability at most $4e^{-B/4}<\frac14$. So $\Pr(S_i^{(q)})\ge\frac34e^{-(2g+1)}$. If $a$ is beyond the end $z_q$ of site $i-q$ and (7.1) fails, then $W(a,z_q)\ge\frac12V(a,z_q)+\frac14V(z_q,x)$ and $V(z_q,x)\ge q-1$. By (2.2) this has probability at most $2e^{-(q-1)/8}$. The right side is the same. This is (S2). The first part of Theorem B is proved. $\blacksquare$

*At a pole $t$ also grows away from the pole.* So the pole is the left end in this section, and Lemma 6 covers both kinds of critical arms.

**Second part of Theorem B.** $f$ and $U$ are fixed, $n\to\infty$. $P$ is best on $I\supset U$.

*The end of $U$ away from $z$ or $\infty$.* There $\lambda\asymp n$. The six stretches with $H=n^{1/24}$, Lemma 3 and (Q1) give a shared knot, off an event of probability $Ce^{-n^c}$. The error is $O(n^{\frac1{24}+\frac13})$, as for windows. For an infinite end nothing else is needed.

*A pole $z$.* $P$ may have a bin $[l,r)$ with $l<z<r$. Let $V(x)=n\int_z^xf$, $V_*=n^{2/5}$, and $V(w)=V_*$. **Claim:** there is a place $r_*$, not random, with $V(r_*)\le CV_*$ such that $r\le r_*$ off an event of probability $Cn^{-9}$. Note that $\lambda(w)\le CV_*$ by (6.1).

* *$\lambda(w)\ge\log^6n$.* Let $w$ be in the shell $T$. Lemma 3 for a stretch of $c\lambda(w)^{1/3}$ units in the next shell shows that $t(r)\le4T$, off an event of probability $C\log n\,e^{-c\log^6n}$.
* *$\lambda(w)<\log^6n$.* By (6.1) $V(w,2^kw)\le C2^{k/8}\log^6n$, with $2^kw$ for the place with $t=2^kt(w)$. Let $r_*$ be the place with $V(w,r_*)=V_*$. Then $t(r_*)\ge n^3t(w)$ for large $n$. Off an event of probability $Cn^{-9}$ there are at most $2n$ observations, and by (2.2)
$$
|W(l',q)|\le\tfrac12V(l',q)+C\log n\qquad\text{for all }l'<q,\ q\in\{z,w\}.
$$
  Suppose $r>r_*$. If $z-l\le t(w)$ cut at $w$. The part $[l,w)$ has mass $y_1\ge V_*$, so $W_1^2-y_1^2\le-\frac12y_1^2$, and it costs at most $-\frac{V_*^2}{4t(w)}$. If $z-l>t(w)$ cut at $z$ and $w$. The part $[z,w)$ costs at most $-\frac{V_*^2}{2t(w)}$. For $[l,z)$, with $c_0,y_0,h_0$, we have $c_0(c_0-2y_0)=W_0^2-y_0^2\le C\log^2n$. So its cost is at most $\frac{C\log^2n}{t(w)}+\frac{c_0(c_0-2y_0)}h$, $h=r-l$. All that remains, the part right of $w$ and the terms with $\frac1h$, is at most $\frac{Cn^2}{t(r)}\le\frac{C}{n\,t(w)}$. So the cuts gain in both cases. (This is Lemma D1 of [sparse-lean.md](sparse-lean.md).)

Right of $r$ the histogram $P$ is best on an interval in $\bar U$. So it shares a knot with the best histograms on $\bar U$ in the first good site after $r_*$. Let $j_0$ be the first site that starts after $r_*$. The difference of the counts, in $L^2$, is at most $CV_*$ plus $C\sum_{j\ge j_0}e^{-c\sqrt{j-j_0}}a_j$. By (6.1) $a_j\le C2^{(j-j_0)/16}\sqrt{V_*}$, and always $a_j\le C\sqrt n$. The terms with $j-j_0\le\log_2n$ add up to at most $Cn^{\frac1{16}+\frac15}\log n$, the others to $Ce^{-c\sqrt{\log n}}\sqrt n$. So the sum is $o(\sqrt n)$. On the event of probability $Cn^{-9}$ all counts are at most the number of observations. $\blacksquare$

## 8. Proof of the Corollary, and what is not covered

Let $f$ satisfy `Shape`, and let $z_1,z_2,\dots$ be the finitely many ends of its pieces, with $\pm\infty$. For each side of each end on which $f$ is curved take an arm $U$ so small that $C(P(U)+\Lambda(U)^2)\le\varepsilon'$, or $CP(U)\le\varepsilon'$ if it is critical. The rest of the curved pieces consists of finitely many windows $W_i$. Intervals with $f=0$ have no observations. So
$$
m-\sum_iN_P(W_i)-\sum_kN_P(J_k)=\sum_UN_P(U).
$$
The number of arms does not depend on $\varepsilon'$. So the variance of the right side is at most $C_f\varepsilon'n+o(n)$. The windows are at the end of section 5. $\blacksquare$

**The form with gaps.** For the separate problem on a gap $[u,w]$ around $z$, or $[\Theta,\infty)$, the same holds with $I$ = gap, since $I$ is arbitrary in Theorem A and in the second part of Theorem B. So $\operatorname{Var}m(\text{gap})\le\varepsilon n$ for small gaps without flat intervals and large $n$.

**Not covered.**

1. *Flat intervals.* `RestSmall` also needs $\operatorname{Var}\bigl(N_P(J_k)-m(J_k)\bigr)\le\varepsilon n$. This is a statement on the bins near the two ends of $J_k$. There are no forced knots inside of $J_k$, and a knot that is inserted at an end of $J_k$ may change the histogram on a fixed part of $J_k$. The written proof is [V, section 7, Lemma 10]. Theorem A applies to the arms next to $J_k$ without a change.
2. *Fixed $n$.* All statements are for the Poisson model. If $f'\ne0$ somewhere, a shared knot in a window cuts the line into two parts with data of probability at most $1-c$ each, and conditioning costs a constant factor, as in [A, section 7].
3. (Q1) and (Q2) are quoted. (Q1) is in Lean for the class on $[0,1]$. (Q2) is in Lean for that class as `envelope_at`, for problems on intervals that are not shorter than a fixed number of units.

## 9. One inequality for all monotone densities?

**Simulation.** Optimal histograms of Poisson samples by dynamic programming. The candidates for knots are both sides of each observation and places in the gaps, which are refined in six rounds. So the result is numerical, and a better free place may be missed. Check: for the uniform density the greatest count has mean $25.2$ at $n=400$ and variance $0.42n$. The limits are $\sqrt{\pi n/2}=25.07$ and $(2-\frac\pi2)n=0.43n$. The table has $\operatorname{Var}(m_S)/(nP(S))$ for the greatest count, $n=300$, 150 samples. So each number has an error of about 12%, and a maximum over many $S$ is too large for this reason.

| Density | $S$ = all | largest value, $P(S)=\frac18$ | same, $P(S)=\frac1{128}$ | $S$ = every second of 32 intervals |
|---|---:|---:|---:|---:|
| uniform | 0.41 | 0.39 | 0.27 | 0.22 |
| $2x$ | 0.39 | 0.41 | 0.39 | 0.28 |
| $\propto(1+x)^{-1.2}$ on $x>0$ | 0.37 | 0.38 | 0.55 | 0.35 |
| $\propto x^{-0.9}$ on $(0,1)$ | 0.36 | 0.38 | 0.56 | 0.32 |
| $1/(x\log^2x)$ on $x>e$ | 0.41 | 0.41 | 0.61 | 0.33 |
| pole $1/(x(1-\log x)^2)$ on $(0,1)$ | 0.31 | 0.40 | 0.66 | 0.24 |

The intervals of each length divide the line into parts of equal probability. In 62 random monotone densities with up to 12 pieces (steps, plateaus, slopes, $f(1)/f(0)$ between 1 and about 8, half of them below 1.4, $n=120$ and $400$, greatest or least count) the variance of the full count was never above $0.44n$. An earlier run of 57 gave $0.49n$ at most, with $n=150$. The larger values for small $S$ are natural: if $nP(S)\le1$, the count is nearly the number of observations, and the ratio is up to 1. **So there is no sign of a counterexample with $C=1$.** (A first version of the program gave ratios up to 16 at poles and tails. They went away when the costs were added from the other side, the small ones first. So I take them for an effect of rounding and of the tolerance for ties: costs at distance $t$ are of the size $1/t$.)

Lemma 6 was tested on $F=\lambda/t$ with planted isolated observations, about 330 to 490 windows per setting for $\lambda=0.3$ and 130 to 200 for $\lambda=1$. With $g=3$ and $B=2$ the knot was always there, for both values. With $g=1$ and $B=4$ it was missing in 101 of 480 and in 90 of 197 windows.

**What the proof gives.** Let $f$ be monotone on $[0,1]$ and nothing else. Divide it into good zones and *runs* between them. If one uses Lemma 2 and Lemma 4 for all good zones, as in section 6, the result has the form
$$
\operatorname{Var}m\le Cn+C\sum_{\text{runs }Q}\|M(Q)\|_2^2 .
$$
(This is a sketch. A similar bound is [H1, Theorem 2].) **The obstruction:** a run $Q$ can have $\|M(Q)\|_2^2\gg nP(Q)$. This happens if many bad zones of comparable size follow each other, for example if $|f'|$ jumps up and down by large factors about once per local unit. Then there is no stretch of many units with comparable slopes, so (Q1) says nothing, and a sum of $k$ equal norms is $\sqrt k$ times too large. If $|f'|$ is monotone this cannot happen, because the units shrink geometrically. Lemma 4 itself does not need comparable slopes. *So what is missing for a general monotone density is a forced knot for slopes with unbounded ratios*, or another reason for two histograms to meet. By [A, Theorem 3] a bound for each single density in $H^1[0,1]$ is no easier than a uniform bound for almost flat ones.

**Softer routes that fail.**

* *Efron and Stein with one observation at a time.* For the uniform density a moved observation shifts the path by one step between two places. The number of returns to $0$ of a path of length $n$ is compared with the number of visits to $1$. The difference has size $n^{1/4}$, so its square has mean of order $\sqrt n$, and the sum over the observations is of order $n^{3/2}$ and not $n$. For sloped densities the same loss is $\sqrt N$, with $N\asymp n^{2/3}$ observations per block. So the pieces must be at least local units.
* *The count as a derivative.* The number of bins is the derivative of the least loss with a price $\varepsilon$ per bin, and it is monotone in $\varepsilon$. The loss is easy to control. But the difference between the count and a difference quotient of the loss has a mean of the order $n^{2/3}$ times a small number, and its variation is not controlled by its size.
* *Nearly optimal histograms.* A cut at a fixed place costs $O(1)$ in the unit $nf$. An excess of this size allows counts that differ by order $\sqrt N$ in every block. So the cost of a cut alone does not say that two histograms meet again.

In each case one needs that two best histograms for the same data meet in a common knot. Section 7 shows how little is needed for this if the observations are sparse. In the dense case I know no way around the knot of [A, Lemma F], which is in Lean.

## 10. Lean plan

Names refer to `oracle/lean`. Lines are estimates.

| Step | Content | Uses | Lines |
|---|---|---|---:|
| 1 | (2.2), (2.3) for the process from a point outwards, in both directions and with both counts | `noise_tails_unif`, `dev_sup` | 200 to 350 |
| 2 | Lemma 3 | 1 | 350 to 550 |
| 3 | A zone as a member of one class: affine map and continuation to $[0,1]$ | `Zoomed`, `exists_fill`, `KinkedAt` | 400 to 600 |
| 4 | Lemma 1: variance of one zone, uniform in the class. The proof in `DefectVar` is for one density, but its tools are uniform now | `exists_local_cuts`, `envelope_at`, `row_variance` | 200 to 350 |
| 5 | (Q2) for flat parts and bad zones: $J$ becomes one unit of a problem with about $\nu^{3/2}$ observations, $\nu=n\varphi\lvert J\rvert$, and with bounded slopes. For small $\nu$ count observations | `envelope_at` | 200 to 350 |
| 6 | Lemma 5 | 2, 3, `Splits.counts` | 250 to 400 |
| 7 | Division of an arm, the sums over $k,\varphi,T$, and $\Lambda(U)\to0$ from `Shape` | `ExhaustShells`, `ExhaustEnds` | 600 to 900 |
| 8 | Theorem A, windows | 4 to 7 | 300 to 500 |
| | **All ends that are not critical** | | **2,500 to 4,000** |
| 9 | Lemma 2 and Lemma 4 | `efron_stein` | 250 to 400 |
| 10 | Lemma 6 | `SparseDetMoves` (D2) | 300 to 450 |
| 11 | Cells, sites, rows, (S1) to (S3) | 1, 9, 10 | 600 to 900 |
| 12 | Theorem B, first part | 4, 11 | 300 to 500 |
| 13 | Theorem B, second part | `SparseDetMoves` (D1), 2 | 350 to 500 |
| | **Critical ends** | | **1,800 to 2,750** |

Stage 6 of [tame-lean-plan.md](tame-lean-plan.md) was estimated at 12,000 to 18,000 lines.

*Order.* Steps 1 to 8 stand alone and give `RestSmall` for all densities without critical ends, up to flat intervals and the passage to fixed $n$. Named densities of this kind: normal, Cauchy, exponential, all Gamma and Beta densities. Lemma 3 should come first, since everything rests on it, and it is short.

*Points to watch.*

* The best histograms in `TameBins` are limits of near fits on a domain $D$, those in `CountClt` are marked minimizers on $[0,1]$. Lemma 3 and Lemma 6 should be proved for fits that are $\tau$-near with a random $\tau>0$. Both proofs give a strict gain. The gain must be bounded below for all bins of one sample at once. In Lemma 3 it is at least $c\,|E|\max(ns|E|,F_k)^2$. In step 1 of Lemma 6 a knot moves by a little, and there one has to move it by a fixed amount that depends on the sample.
* `exists_local_cuts` is stated with $C,c$ first and then "for all large $n$", uniformly over the class. This is what is needed, with the class $\frac14\le g\le4$ and slopes in $[\frac12,16]$ up to sign.
* `envelope_at` asks that the interval of the problem has at least a fixed number of units. A histogram restricted to a zone can start and end anywhere. Extend the interval between its first and last knot in $J$, or repeat the proof for short intervals.
