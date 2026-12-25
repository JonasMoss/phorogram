# Small regions add little to the variance: a short proof

*By an AI agent. Written proof, given the results quoted in section 2. Sections 1 to 5, 8 and 10 are repaired after [referee report A](../reviews/tame-variance-soft-referee-a.md), which found them correct after repairs. Sections 6 and 7 (critical ends) are the first version: [report B](../reviews/tame-variance-soft-referee-b.md) finds them correct after repairs, and these are not done yet. The statements of sections 2 to 5 are in Lean as definitions, not as theorems (section 10). Not covered: flat intervals (section 8).*

Goal: the part `ArmSmall` of [RestInterface.lean](../lean/TameBins/RestInterface.lean), the last large part of `RestSmall` in [NormalInterface.lean](../lean/TameBins/NormalInterface.lean). The note replaces most of [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T] and [unbounded-densities.md](unbounded-densities.md) = [U] in the proof of the normal limit. Also used: [variance-general.md](variance-general.md) = [V], [variance-h1.md](variance-h1.md) = [H1], [sparse-lean.md](sparse-lean.md).

## 1. Results

$n\ge1$ is an integer. There are two models. In the *Poisson model* the data are a Poisson process with intensity $nf$. In the model with *fixed $n$* they are exactly $n$ independent observations with density $f$. $C,c>0$ are absolute constants that may change from line to line.

*Problem on $I$*: the best histograms with bins in the interval $I$. If $I$ is a zone, a window or a cell, both ends of $I$ are knots with left counts. $m(I)$ is the least number of occupied bins, or everywhere the greatest. If $P$ is a best histogram on an interval that attains this number, $N_P(J)$ is the number of its occupied bins with both ends in $\bar J$. (This is `inside`. The number of bins with first observation in $J$ is larger by at most 2.)

**Arm.** An interval $U=(z,z+\vartheta)$, $t(x)=x-z$, or $U=(\Theta,\infty)$, $\Theta>0$, $t(x)=x$, or the mirror image of one of these, such that on $U$ the function $f$ is $C^1$ and positive, $f'\ne0$, and $|f'|$ is monotone. So $f$ is monotone. Take $\vartheta$ and $\Theta$ to be powers of 2. $T$ runs through the powers of 2 for which the *shell* $\{T\le t<2T\}$ is in $U$. Put
$$
\hat p(T)=T\sup_{T\le t<2T}f,\qquad\Lambda(U)=\sum_T\hat p(T)^{1/4}.
$$
The arm is *thin* if $P(U)\le\frac12$ and $\hat p(T)\le1$ for all $T$. Then $P(U)\le\sum\hat p(T)\le\Lambda(U)$.

> **Theorem A.** Let $f$ be any density on $\mathbb R$ and $U$ a thin arm. Let $P$ be a best histogram on an interval $I\supset U$ with the least or the greatest count. Then there are finitely many disjoint intervals $Z\subset U$, which depend on $f,U,n$ only, such that the variables $X_Z=m(Z)$ satisfy, in the Poisson model,
> $$\operatorname{Var}\sum_ZX_Z\le C\,nP(U),$$
> and in both models
> $$\Bigl\|N_P(U)-\sum_ZX_Z\Bigr\|_2\le C\sqrt n\,\Lambda(U).$$

Nothing is assumed about $f$ outside of $U$, and $C$ is absolute. With $O=U$ and $Y=\sum X_Z$ this is `SmallArm` with $\delta=C(P(U)+\Lambda(U)^2)$. For fixed $n$ it also gives a constant $a$ with $\|N_P(U)-a\|_2^2\le C\,n\,(P(U)+\Lambda(U)^2)$, by (2.4) below, which is `close_of_arm`.

**Critical arm.** $f$ decreases in $t$ and $\frac78\le\theta(t)\le\frac98$ on $U$, $\theta=t|f'|/f$.

> **Theorem B** (Poisson model). Let $U$ be a critical arm. Then $\operatorname{Var}m(\bar U)\le C\,(nP(U)+1)$.
> If $P$ is as in Theorem A and $f,U$ are fixed, then $\|N_P(U)-m(\bar U)\|_2=o(\sqrt n)$.

The consequence for all of the line is in section 8.

*Every curved end of a `Shape` density has a short arm that is thin or critical.* Take a side of a point $z$, or an infinite end, where $f$ is curved. Let $L$ be the limit of $\theta$.

* $f$ is bounded near $z$: $\hat p(T)\le CT$. So $\Lambda(U)\to0$ as $\vartheta\to0$. This includes all critical points of any order, also infinite, all zeros, jumps, and infinite slopes.
* $f\to\infty$ at $z$. Integrability gives $L\le1$. If $L<1$, then $f\le Ct^{-L'}$ with $L<L'<1$, and $\hat p(T)\le CT^{1-L'}$. Again $\Lambda(U)\to0$.
* Infinite end. $f$ decreases and $L\ge1$. If $L>1$ (or $L=\infty$), $\hat p(T)\le CT^{1-L'}$ with $1<L'<L$, and $\Lambda(U)\to0$ as $\Theta\to\infty$.
* In the two cases that remain, a pole or an infinite end with $L=1$, a small arm is critical.

`LogShape` is not needed.

**Is there one inequality $\operatorname{Var}m_S\le C\,\mathbb E(\text{observations in }S)$?** For one arm this is Theorem A and B, up to the term $\Lambda^2$. For all monotone densities I have neither a proof nor a counterexample. Section 9 has the simulations and says what is missing. For the normal limit it is not needed.

**Why it is short.** Three ideas.

1. *Compare the best histogram with the separate problems on pieces of the arm*, for the **same** data. The error is a sum of $L^2$ norms, and this sum converges geometrically at every end that is not critical. No independence of far pieces is needed, and Efron and Stein only inside of one zone. (Section 5.)
2. *No long bins.* A bin that contains a stretch of $H$ local units can be cut inside of the stretch at a profit, with probability $1-Ce^{-cH^3}$ up to a logarithm, for **every** density outside of the stretch. For monotone $f$ the logarithm disappears. The proofs have a few lines and replace the guards in changing units of [A, sections 4, 5]. (Section 3.)
3. *For critical ends: Efron and Stein with cuts for the same data.* A resampled piece changes the count only through the piece and through the effect of a cut at its two ends. (Section 6.)

Forced knots are used only where they are in Lean already: inside of a stretch on which, after an affine map, $f$ lies between two constants and $f'$ too. The only new forced knot is the one in section 7, for the region where the observations are sparse.

## 2. Tools

**Costs.** A bin of length $h$ with $c$ observations, and $y=n\int f$ over it, has the cost $e=\frac{c(c-2y)}h$. Put $W=c-y$ and $F=\frac yh$, the mean of $nf$. So $e=\frac{W^2}h-hF^2$. If a bin is cut into pieces with $(h_k,W_k,F_k)$, the sum of the costs changes by
$$
\sum_k\frac{W_k^2}{h_k}-\frac{W^2}h-\sum_kh_k(F_k-F)^2,\tag{2.1}
$$
and for two pieces by $\frac{h_1h_2}h\bigl[(\frac{W_1}{h_1}-\frac{W_2}{h_2})^2-(F_1-F_2)^2\bigr]$. A bin of infinite length has cost $0$ and $F=0$, and for it $\frac{W^2}h$ and $h_kF_k^2$ are read as $0$ if $h=\infty$, $h_k=\infty$. Then (2.1) is still right. The region outside of the first and the last knot counts as an empty bin. A knot is a place with a left or a right count. Suprema of $|W|$ over intervals include both.

**Exponential inequalities.** Let $w_v$ be a centred Poisson process of rate one.
$$
\Pr(\exists v\ge0:|w_v|\ge a+\mu v)\le2e^{-\mu a}\quad(0<\mu\le1),\tag{2.2}
$$
$$
\Pr\bigl(\sup_{v\le v_0}|w_v|\ge x\bigr)\le2\exp\bigl(-\tfrac14\min(x^2/v_0,x)\bigr).\tag{2.3}
$$
*Proof.* $\exp(\theta w_v-v(e^\theta-1-\theta))$ is a martingale and $e^{\pm\theta}-1\mp\theta\le\theta^2$ for $0\le\theta\le1$. Use $\theta=\mu$ for (2.2) and $\theta=\min(\frac x{2v_0},1)$ for (2.3). $\square$

From a fixed point $p$ outwards, $W$ is such a process in the time $n\int f$ (Poisson model).

**From the Poisson model to fixed $n$.** Let $O$ be a set with $P(O)\le\frac12$ and $\Psi\ge0$ a function of the data in $O$. Then
$$
\mathbb E_{\text{fixed }n}\Psi\le C\,\mathbb E_{\text{Poisson}}\Psi .\tag{2.4}
$$
*Proof.* The model with fixed $n$ is the Poisson model, given that there are $n$ observations in all. Given the data in $O$, with $k$ observations, this has the probability $\Pr(\mathrm{Poi}(nP(O^c))=n-k)\le\frac C{\sqrt n}$, and without a condition the probability is $\Pr(\mathrm{Poi}(n)=n)\ge\frac c{\sqrt n}$. $\square$ (In Lean: `transfer_window` in [NormalGrid.lean](../lean/TameBins/NormalGrid.lean), for large $n$.) Null events of the Poisson model are null events for fixed $n$, without a condition on $O$.

**Zones and units.** A *zone* is an interval $Z=[a,b]$ with numbers $\varphi,s>0$ such that $\frac\varphi4\le f\le\varphi$, $f'$ has no change of sign and $s\le|f'|\le8s$ on $Z$. Units:
$$
\ell=\Bigl(\frac\varphi{ns^2}\Bigr)^{1/3},\qquad N=n\varphi\ell,\qquad K=\frac{|Z|}\ell .
$$
Then $ns\ell^2=\sqrt N$ and $s\ell/\varphi=N^{-1/2}$. As $s|Z|\le\varphi$, $K\le\sqrt N$. So $K\ge K_0$ implies $N\ge K_0^2$. For fixed $n$ all zones have $P(Z)\le\frac12$.

**A zone as a part of one class.** Let $K\ge K_0$ and let $a_0$ be the value of $f$ at the right end of $Z$. Put $A=384$,
$$
n'=\Bigl\lfloor\frac{A\,n\,a_0^2}s\Bigr\rfloor,\qquad\sigma=\frac{na_0}{n'},\qquad g(\sigma(x-a))=\frac{f(x)}{a_0}\quad(x\in Z).
$$
Then $nf(x)=n'\sigma\,g(\sigma(x-a))$. So the problem for $f$ on $Z$ is the problem for $g$ and $n'$ on $[0,\sigma|Z|]$. Here $\frac14\le g\le4$, $g=1$ at the right end, and $|g'|=\frac{n'}{na_0^2}|f'|\in[\frac A2,8A]$. Since $s|Z|\le\frac34\varphi\le3a_0$, the image has length $\sigma|Z|\le\frac{2s|Z|}{Aa_0}\le\frac6A=\frac1{64}$. The mean that $g$ needs on the rest of $[0,1]$ is in $[0.93,1.02]$. By `exists_fill` ([PiecesFill.lean](../lean/CountClt/PiecesFill.lean)) with $h=\frac14$ there is a continuation with values between $0.4$ and $1.6$ that is linear and steep on each of three parts. So $g$ is a density on $[0,1]$ in one class: bounds, Lipschitz constant and steepness (`KinkedAt`, for all bins in $[0,1]$) are absolute. Further $n'^{1/3}\asymp\sqrt N\ge K$, and $\ell$ goes to a length $\sigma\ell\asymp n'^{-1/3}$.

**(Q1) Cuts** (quoted: `exists_local_cuts` in [PiecesLocal.lean](../lean/CountClt/PiecesLocal.lean), uniform over the class). There are absolute $b,K_0$ such that for a zone with $K\ge K_0$ and a row of $k$ consecutive blocks in $Z$, each of a length between $bn'^{-1/3}$ and $2bn'^{-1/3}$ on the image: up to a probability of $Ce^{-c\sqrt k}$ one of the blocks $B$ has a *cut*. This is a $\tau\in B$ such that every best histogram on every interval $I'=[a',b')$ with $B\subset I'\subset Z$ **and with left counts at both ends** has the knot $\tau$ with its left count. For given data this is a property of the data in $Z$. So by (2.4) the bound holds for fixed $n$ too.

*Ends with right counts* **(2.5).** The knots of a best histogram $P$ are mostly observations, and may have the right count. For the part of $P$ between two such knots (Q1) says nothing directly. But (`best_with_cut` in [GapShared.lean](../lean/TameBins/GapShared.lean)): if $P$ has knots $\kappa\in[a,\inf B)$ and $\kappa'\in(\sup B,b)$, with any counts, then there is a best histogram $P'$ that has the knot $\tau$ with its left count and agrees with $P$ outside of $(\kappa,\kappa')$.

**(Q2) Envelope.** Let $J$ be an interval, $\frac\varphi4\le f\le\varphi$ on $J$, and let $f$ have the Lipschitz constant $S$ on $J$ with $S|J|\le8\varphi$. (No lower bound for the slope.) Let $\nu=n\varphi|J|$, and let $\kappa$ be the length of $J$ in the units for $\varphi,S$. Then there is a function $Y_J\ge0$ of the data in $J$ such that almost surely each part of a best histogram, **between any two of its knots in $\bar J$, with any counts**, has at most $Y_J$ occupied bins, and
$$
\mathbb EY_J^2\le C(1+\kappa)\,\nu,\qquad\|Y_J\|_q\le C_q\sqrt{(1+\kappa)\nu}\ \text{ if }\nu\ge1 .\tag{2.6}
$$
This holds in the Poisson model, and by (2.4) for fixed $n$ if $P(J)\le\frac12$.

*Proof.* If $\nu\le8$ take the number of observations: $\mathbb EN(J)^2\le\nu+\nu^2$. Let $\nu>8$.
*One unit.* Let $\kappa\le1$. The quoted fact is `envelope_at` in [Envelope.lean](../lean/CountClt/Envelope.lean), with [V, Lemma 1], [H1, (5)] as written versions: for a window with at least $\nu_0$ expected observations that has at most one unit, the parts of best histograms whose length is at least a fixed share of the window have at most $Y$ bins, where $\|Y\|_q\le C_q$ times the root of the expected number of observations. For $j\ge0$ cover $J$ by $2^{j+1}$ overlapping windows of length at most $2^{1-j}|J|$, such that each $[a',b']\subset J$ with $2^{-j-1}|J|\le b'-a'\le2^{-j}|J|$ lies in one of them. Each window has at most one unit of its own up to a constant, since $\kappa^3=nS^2|J|^3/\varphi$ gets smaller with $|J|$. Use the quoted fact as long as the windows have $\nu_0$ expected observations, and then once count the observations in windows with at most $C\nu_0$ expected ones. Let $Y_J$ be the maximum of all these numbers. For $q>2$
$$
\mathbb EY_J^q\le C_q\sum_{j\ge0}2^j(\nu2^{-j})^{q/2}+C_q\nu\le C_q\nu^{q/2}.
$$
*More units.* Let $\kappa>1$. The hypothesis $S|J|\le8\varphi$ says $\kappa^3\le64\nu$. So a unit has $\frac\nu\kappa\ge\frac{\kappa^2}{64}$ expected observations. Divide $J$ into at most $\kappa+1$ parts with at most one unit. $Y_J$ is the sum of the bounds of the parts, plus one for each inner end. By Minkowski $\|Y_J\|_q\le C_q\kappa(\sqrt{\nu/\kappa}+1)\le C_q\sqrt{\kappa\nu}$ if $\nu\ge\kappa$. If $\nu<\kappa$, then $\kappa^2<64$ and $\nu<8$.
*Knots with right counts.* A part between two such knots is a limit of histograms on intervals with left counts at the ends, but only of nearly best ones. So the quoted fact is needed for all histograms whose cost is within a fixed number of the least one. The proof of `envelope_at` gives this: it uses that the histogram is best only once, in the comparison with a single bin per cell, and a fixed number more changes the constants. $\square$

In Lean the quoted fact for all lengths and with a tolerance is `EnvelopeNear` in [EnvelopeInterface.lean](../lean/TameBins/EnvelopeInterface.lean) (stated, proof in progress). $J$ becomes a part of $[0,1]$ for a density with slope at most a constant and with $n'\asymp\nu^{3/2}$ if $\kappa\le1$, and $n'\asymp(\nu/\kappa)^{3/2}$ if $\kappa>1$. The variable there is a function of all data. Its mean over the data outside of the window, given those in the window, is a bound too, with the same moments.

*Notation.* $M(J)=Y_J+2\cdot\mathbf 1\{N(J)\ge1\}$, or a sum of such terms over a partition of $J$. This bounds all counts $N_P(J)$, and $m(J')$ for $J'\subset J$, and also the occupied bins with first observation in $J$. (At most one of them starts to the left of $J$, and at most one ends to the right.) For a part $J$ of a zone $Z$ take $S=8s$, which changes the unit by the factor $\frac14$. So

* if $J\subset Z$ has $\kappa\ge1$ units and $K\ge K_0$, then $\|M(J)\|_6\le C\kappa\sqrt N$,
* if $J\subset Z$ has at most $\kappa_0$ units, then $\|M(J)\|_2\le C_{\kappa_0}\sqrt{n\varphi|J|}$. The same holds if on $J$ only $\frac\varphi4\le f\le\varphi$ and $|f'|\le s$ are known, with $s$ in the units, and $\nu\le8$ or $s|J|\le8\varphi$.

**Lemma 1 (one zone, Poisson model).** If $K\ge K_0$, then $\operatorname{Var}m(Z)\le CKN\le Cn\,P(Z)$.

*Proof.* Divide $Z$ into $k\le CK$ blocks $c_1,\dots,c_k$ as in (Q1), with ends $y_0<\dots<y_k$. For $y=y_j$ inside of an interval $I'=[y_i,y_{i'}]$ let $\Delta(y)=m(I')-m(I'\cap\{x<y\})-m(I'\cap\{x>y\})$. All ends here are fixed points, so they have left counts and (Q1) applies. Let the $r$-th block to the right of $y$ be the first with a cut, or let there be no cut to the right of $y$ in $I'$. The best histograms on $I'$ and on $I'\cap\{x>y\}$ share this cut (or the end of $I'$), and beyond a shared knot the least counts are equal. The same holds to the left. So $|\Delta(y)|\le\sum_r2M(c)\mathbf 1\{\text{no cut in the }r-1\text{ blocks before }c\}$, where $c$ is the $r$-th block on either side. By Hölder $\|\Delta(y)\|_2\le C\sum_r\sqrt N\,e^{-c\sqrt r}\le C\sqrt N$. Now use Lemma 2 below, with $\operatorname{Var}m(c_i)\le CN$. $\square$

**Lemma 2 (Efron and Stein with cuts).** Let the interval $I$ be divided into cells $c_1,\dots,c_k$ from left to right. Let $\Delta_i=m(I)-m(I_{<i})-m(c_i)-m(I_{>i})$, with $I_{<i},I_{>i}$ the unions of the cells before and after $c_i$. Then in the Poisson model
$$
\operatorname{Var}m(I)\le2\sum_i\bigl(\operatorname{Var}m(c_i)+\mathbb E\Delta_i^2\bigr).
$$
*Proof.* Let cell $i$ be drawn again. $m(I_{<i})$ and $m(I_{>i})$ do not change. So the change of $m(I)$ is the change of $g=m(c_i)+\Delta_i$. The mean square of the change is $2\,\mathbb E\operatorname{Var}(g\mid\text{other cells})\le4\operatorname{Var}m(c_i)+4\,\mathbb E\Delta_i^2$, as $m(c_i)$ does not depend on the other cells. Use the inequality of Efron and Stein. $\square$

$\Delta_i$ is a sum of two terms $\Delta(y)$: a cut at the left end of $c_i$ in the problem on $I$, then a cut at the right end in the problem on what is right of it.

*So one needs only this: a cut at a fixed place, for the same data, changes the count by $O(\sqrt N)$ in $L^2$. Two different samples are never compared.*

## 3. No long bins

A *stretch* is an interval $E$ of $H\ge1$ units in a zone $Z$, $|E|=H\ell$. Then $H\le K\le\sqrt N$ and $H^3=\frac{ns^2|E|^3}\varphi$.

**Lemma 3 (any density).** Let $f$ be any density on $\mathbb R$ and $E$ a stretch. For exactly $n$ observations, and in the Poisson model, there is an event with a probability of at most
$$
C\Bigl(1+\log^+\frac1{\varphi|E|}\Bigr)e^{-cH^3}\tag{3.0}
$$
off which every best histogram on every interval $I\supset E$ has a knot in the interior of $E$. This includes the parts of best histograms between two knots, and all histograms whose cost is within $\frac{\mathcal H}{300}$ of the least one, $\mathcal H=n^2s^2|E|^3$.

*Proof.* If there is no knot in $E$, a bin $[l,r)$ contains $E$. It may be empty, or infinitely long, or the region outside of all knots. Let $p_1<p_2<p_3$ divide $E$ into four equal parts. Cut the bin at $p_1,p_2,p_3$, and number the pieces from left to right. All have length at least $\frac{|E|}4$. Note $\mathcal H=H^3n\varphi$ and put
$$
\Theta(F)=\mathcal H\ \text{ if }F<8n\varphi,\qquad\Theta(F)=\max(\mathcal H,|E|F^2)\ \text{ otherwise}.
$$
*Gain.* Let $\beta=\sum h_k(F_k-F)^2$. For two pieces $j,k$ we have $\beta\ge\frac{h_jh_k}{h_j+h_k}(F_j-F_k)^2\ge\frac{|E|}8(F_j-F_k)^2$. (For an infinite bin $F=0$, and $\frac{h_jh_k}{h_j+h_k}=h_j$ if $h_k=\infty$.) Since $f$ is monotone on $E$ with slope at least $s$, $|F_2-F_3|\ge\frac{ns|E|}4$. So $\beta\ge\frac{\mathcal H}{128}$. If $F_k\ge8n\varphi$ for some $k$, then $F_2\le n\varphi\le\frac18F_k$ and $\beta\ge\frac{|E|}{11}F_k^2$. So $\beta\ge\frac1{128}\max_k\Theta(F_k)$.

*Noise.* Let $\vartheta_0=\frac1{1000}$. Suppose that $W(J)^2\le\vartheta_0\,h\,\Theta(F)$ for the pieces $J=[l,p_1),[p_1,p_2),[p_2,p_3),[p_3,r)$ of finite length, with $h=|J|$ and $F$ the mean of $nf$ on $J$. For an infinite piece nothing is needed. Then $\sum W_k^2/h_k\le\frac4{1000}\max\Theta(F_k)$, and by (2.1) the cuts lower the cost by at least $(\frac1{128}-\frac4{1000})\max_k\Theta(F_k)\ge\frac{\mathcal H}{300}$. So the histogram is not within $\frac{\mathcal H}{300}$ of the least cost.

*Classes.* It remains to bound the probability that the inequality fails for some $J=[l,p_1)$. The others are the same or easier. Let $h\in[2^m,2^{m+1})\frac{|E|}4$, $m\ge0$. Note that $n\varphi|E|=HN\ge H^3$. In each class below, failure means that $|W(J)|\ge x$ for some $J$ in the class, and $n\int_Jf\le v$ for all $J$ in the class.

* $F<8n\varphi$. Then $v=\min(2^{m+2}HN,n)$ and $x^2=\vartheta_02^{m}H^4N/4$. So $\frac{x^2}v\ge\frac{\vartheta_0H^3}{16}\max(1,\frac{2^{m+2}HN}n)$ and $x\ge\frac{\sqrt{\vartheta_0}}2\,2^{m/2}H^3$.
* $2^jn\varphi\le F<2^{j+1}n\varphi$, $j\ge3$. Then $\frac14 2^{m+j}HN\le n\int_Jf\le v=2^{m+j}HN$, and since $n\int f=n$ only $m\le2+\log_2^+\frac n{HN}$ occur. Here $x^2\ge\frac{\vartheta_0}42^{m+2j}(HN)^2$. So $\frac{x^2}v\ge\frac{\vartheta_0}42^jHN$ and $x\ge\frac{\sqrt{\vartheta_0}}22^jHN$.

*Probability.* Let $\mu$ be a median of $f$. If $\mu$ is not inside of $J$, $W(J)$ is a function of the data on one side of $\mu$. If it is, $W(J)=W(l,\mu)+W(\mu,p_1)$, and one of the two is at least $\frac x2$ in absolute value. Each has a time of at most $v$. So the event of a class is contained in at most three events, each for data of probability at most $\frac12$, and each with a Poisson probability of at most $2\exp(-\frac14\min(\frac{x^2}{4v},\frac x2))$ by (2.3). By (2.4) the same bound holds for fixed $n$, up to a constant factor. Sum over $m$ and $j$: the first case gives at most $Ce^{-cH^3}(1+\log^+\frac n{HN})$, the second one less, and $\frac n{HN}=\frac1{\varphi|E|}$. $\square$

*What the lemma says about data outside of $E$.* It does not say that they do not matter. With positive probability all other observations are so close together that one wide bin covers $E$. This is a part of the event. The lemma says that $f$ outside of $E$ does not matter, for data that are drawn from $f$.

**Lemma 4 (monotone density).** Let $f$ be monotone on $I$, $E=[\alpha,\beta]\subset I$ a stretch with midpoint $p$, and $\Phi(x)=n\bigl|\int_p^x|f-f(p)|\bigr|$. If a best histogram on an interval in $I$ has a bin $[l,r)\supset E$, then
$$
|W(l,p)|\ge\Phi(l)\qquad\text{or}\qquad|W(p,r)|\ge\Phi(r).\tag{3.1}
$$
In the Poisson model the probability that $|W(l,p)|\ge\frac12\Phi(l)$ for some $l\le\alpha$, or $|W(p,r)|\ge\frac12\Phi(r)$ for some $r\ge\beta$, is at most $4e^{-cH^3}$.

*Proof.* Cut at $p$. As $f$ is monotone, $nf(p)$ is between $F_1$ and $F_2$. So $|F_1-F_2|=\frac{\Phi(l)}{h_1}+\frac{\Phi(r)}{h_2}$. The cut does not gain, so by (2.1) this is at most $\frac{|W(l,p)|}{h_1}+\frac{|W(p,r)|}{h_2}$. This is (3.1).
$\Phi$ is a convex function of the distance $x$ to $p$, because $|f-f(p)|$ grows with the distance. Let $x_0=\frac{H\ell}2$. For $x\ge x_0$, $\Phi(x)\ge\Phi_0\frac x{x_0}$ with $\Phi_0:=\Phi(x_0)\ge\frac{ns x_0^2}2=\frac{H^2\sqrt N}8$. The time is at most
$$
v\le n\varphi x+\Phi(x)\le\Bigl(1+\frac{n\varphi x_0}{\Phi_0}\Bigr)\Phi(x)\le\Bigl(1+\frac{4\sqrt N}H\Bigr)\Phi(x)\le\frac{5\sqrt N}H\Phi(x).
$$
So $\frac12\Phi(x)\ge\frac14\Phi_0+\mu v$ with $\mu=\frac H{20\sqrt N}\le1$. By (2.2) the probability is at most $2e^{-\mu\Phi_0/4}\le2e^{-H^3/640}$ on each side. $\square$

*There are no units outside of $E$ in Lemma 4.* The larger $|f-f(p)|$ is, the more noise is allowed, and convexity does the rest. This is what [A, Lemma 2 and Lemma 4] do with two guards and several cases. Lemma 4 is needed for critical ends only.

## 4. Good zones

Let $Z=[a,b]$ be a zone with $K\ge K_0$, and $H=K^{1/8}$, with $K_0$ so large that $6H\le K$. Let $E_1,E_2,E_3$ be the first three stretches of $H$ units from $a$ inwards, and $E_1',E_2',E_3'$ the first three from $b$ inwards. Let $E=E_1\cup E_2\cup E_3$ and $E'=E_1'\cup E_2'\cup E_3'$. For an interval $I\supset Z$ let $S_Z$ be the event that

* every best histogram on $I$ has a knot inside of each of the six stretches,
* there are cuts $\tau_1$ inside of $E_2$ and $\tau_2$ inside of $E_2'$, for all intervals $I'\subset Z$ as in (Q1).

**Lemma 5.** On $S_Z$ (and almost surely)
$$
|N_P(Z)-m(Z)|\le2M(E)+2M(E'),\tag{4.1}
$$
and $|N_P(Z)-m(Z)|\le M(Z)$ always. In both models $\Pr(S_Z^c)\le C\bigl(1+\log^+\frac1{\varphi\ell}\bigr)e^{-cK^{1/16}}$. So
$$
\mathbb E\bigl(N_P(Z)-m(Z)\bigr)^2\le C\,n\varphi\ell\;K^{1/4}\Bigl(1+\log^+\frac1{\varphi\ell}\Bigr).\tag{4.2}
$$

*Proof of (4.1).* Let $P$ have the least number of bins, and let $\kappa_1\in E_1$, $\kappa_3\in E_3$, $\kappa_3'\in E_3'$, $\kappa_1'\in E_1'$ be knots of $P$. Let $m_0=m([\tau_1,\tau_2])$, and $M=M(E)+M(E')$. By (2.5), used twice, there is a best histogram $P'$ on $I$ that agrees with $P$ outside of $(\kappa_1,\kappa_3)$ and $(\kappa_3',\kappa_1')$ and has the knots $\tau_1,\tau_2$ with left counts.

* *Upper bound.* Replace the part of $P'$ between $\tau_1$ and $\tau_2$ by a best one with $m_0$ bins. The result is best on $I$, so it has at least as many bins as $P$. Both agree outside of $(\kappa_1,\kappa_1')$. So $P$ has at most $m_0+M$ bins between $\kappa_1$ and $\kappa_1'$. The bins of $P$ in $Z$ outside of $(\kappa_1,\kappa_1')$ lie in $E_1\cup E_1'$. So $N_P(Z)\le m_0+2M$.
* *Lower bound.* $P'$ has at least $m_0$ bins between $\tau_1$ and $\tau_2$, and at most $M$ of them are not between $\kappa_3$ and $\kappa_3'$, where it agrees with $P$. So $N_P(Z)\ge m_0-M$.
* *The problem on $Z$.* Its ends have left counts. So by the definition of a cut every best histogram on $Z$ has the knots $\tau_1,\tau_2$, and $m_0\le m(Z)\le m_0+M$.

Together (4.1). For the greatest number the same histograms give $m_0\le N_P(Z)\le m_0+M$ and $m_0\le m(Z)\le m_0+M$.

*Proof of the rest.* The second bound holds because both numbers are at most $M(Z)$. The probability is Lemma 3 for the six stretches, and (Q1) for rows of $k\ge cH-1$ blocks in $E_2$ and $E_2'$. By (2.6) the square of (4.1) has a mean of at most $CH^2N=CNK^{1/4}$. Off $S_Z$, Hölder gives $\|M(Z)\mathbf 1_{S_Z^c}\|_2\le\|M(Z)\|_3\Pr(S_Z^c)^{1/6}$ with $\|M(Z)\|_3\le CK\sqrt N$, and $K^2e^{-cK^{1/16}}\le C$. $\square$

*Remarks.* (i) No curvature and no uniqueness of the best histogram is used. (ii) It is enough that a best histogram on $I$ is best on an interval with ends outside of the stretches. So $I$ may be any interval that contains the three stretches at the end in question.

## 5. Proof of Theorem A

**Division of the arm.** Fix a shell $\{T\le t<2T\}$ and a number $\varphi=2^i$. The part of the shell with $\frac\varphi2<f\le\varphi$ is an interval $Y$, since $f$ is monotone. If it is not empty, $q:=\varphi T\le2\hat p(T)\le2$. Put $s_*=(\frac\varphi{nT^3})^{1/2}$. This is the slope whose unit is $T$. As $|f'|$ is monotone, the following sets are intervals:

* the *flat part* $\{x\in Y:|f'|<s_*\}$,
* the zones $Z_k=\{x\in Y:2^{k-1}s_*\le|f'|<2^ks_*\}$, $k\ge1$, with the units
$$
\ell_k=T\,2^{-\frac23(k-1)},\qquad N_k=n\varphi\ell_k=nq\,2^{-\frac23(k-1)},\qquad K_k=\frac{|Z_k|}{\ell_k}\le\frac T{\ell_k}=2^{\frac23(k-1)} .
$$
$Z_k$ is *good* if $K_k\ge K_0$, and *bad* otherwise. The intervals $Z$ of Theorem A are the good zones for all $T$ and $\varphi$. Since a good zone has $nP(Z)\ge\frac14K_0^3$, there are finitely many. The $X_Z$ are independent in the Poisson model, as functions of the data in disjoint sets, and by Lemma 1 $\operatorname{Var}\sum X_Z\le C\,nP(U)$.

**The rest** for one pair $(T,\varphi)$. I bound the $L^2$ norm of $N_P(Z)-m(Z)$ for good zones, and of $M(J)$ for the other parts $J$. All bounds hold in both models.

* *$nq<1$.* There are no good zones. Count the observations in $Y$: the norm is at most $\sqrt{nq+(nq)^2}\le\sqrt{2nq}$. From now on $nq\ge1$.
* *Flat part.* It has at most one unit of the slope $s_*$, and $s_*T=\varphi(nq)^{-1/2}\le\varphi$. So the norm is at most $C\sqrt{nq}$ by (2.6).
* *Bad zones.* $\|M(Z_k)\|_2\le C\sqrt{n\varphi|Z_k|}\le C\sqrt{K_0N_k}=C\sqrt{nq}\;2^{-\frac13(k-1)}$.
* *Good zones.* By (4.2), with $\log^+\frac1{\varphi\ell_k}\le\log^+\frac1q+k$ and $K_k^{1/8}\le2^{\frac1{12}(k-1)}$, the norm is at most $C\sqrt{nq}\;2^{-\frac14(k-1)}(1+k+\log^+\frac1q)^{1/2}$.

*Bins that lie in no single part.* Each occupied bin of $P$ in $\bar U$ that is not contained in the closure of one part belongs to the part with its first observation. At most two bins belong to one part $J$, and none if $J$ has no observation. So they are counted by $2\cdot\mathbf 1\{N(J)\ge1\}$. This is included in $M(J)$, and for a good zone it is at most $2\le2\sqrt{N_k}$.

The sum over $k$ is at most $C\sqrt n\,\sqrt q(1+\log^+\frac1q)^{1/2}\le C\sqrt n\,q^{1/4}$, since $q\le2$. The sum over $\varphi=2^i$ in one shell is geometric and at most $C\sqrt n\,\hat p(T)^{1/4}$. The sum over $T$ is $C\sqrt n\,\Lambda(U)$. $\blacksquare$

*Remarks.*

* The norms may be added because units shrink geometrically when $|f'|$ grows. This is the only use of the monotonicity of $|f'|$. At a critical point of infinite order most of the good zones are short, and the sum does not see how many there are.
* The proof is the same for all orders. There is no threshold that depends on $n$, and no row of blocks across zones.
* No bin has to stay on one side of $z$. A bin that crosses $z$ is excluded from the stretches by Lemma 3, which asks nothing of $f$ elsewhere.
* *Fixed $n$.* No probability has to be small against a power of $n$. This matters, since $\Pr(S_Z^c)$ is not small for a zone with $K$ near $K_0$, however large $n$ is. A transfer from the Poisson model with the factor $\sqrt n$ would fail. All $M(J)$ and all cuts are functions of the data in $U$, and only the outer pieces of Lemma 3 need the cut at the median.
* *Finitely many parts (for Lean).* There are infinitely many shells. Let $n\,P(U')\le1$ for the part $U'$ of $U$ closer to the end than some shell, and count the observations in $U'$: the norm is at most $\sqrt{2nP(U')}$, which may be made as small as one likes. On finitely many shells $f$ and $|f'|$ are bounded, and $f$ is bounded below, so there are finitely many $\varphi$ and $k$.

**Windows.** Let $W=[u,w]$ be compact, with $f\in C^2$, $f>0$ and $f'\ne0$ near $W$. Use the proof of Lemma 5 at the two ends of $W$ only, with $H=n^{1/24}$. Then $\|N_P(W)-m(W)\|_2\le C_f\,n^{\frac1{24}+\frac13}=o(\sqrt n)$ in both models. (For fixed $n$ the count $M(W)$ off the good event is at most $n$, and this event has a probability of at most $C_fe^{-n^{c}}$.)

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

## 8. All of the line, and what is not covered

Let $f$ satisfy `Shape`, and let $z_1,z_2,\dots$ be the finitely many ends of its pieces, with $\pm\infty$. Let $J_k$ be the maximal flat intervals.

> **Corollary (exactly $n$ observations).** Suppose that all infinite ends and poles are of order $\ne1$. For every $\varepsilon>0$ there are finitely many disjoint windows $W_i$, as in `IsWindow`, that carry all of $P\{f'\ne0\}$ but $\varepsilon$, such that for large $n$
> $$\operatorname{Var}\Bigl(m-\sum_iN_P(W_i)-\sum_kN_P(J_k)\Bigr)\le\varepsilon n,\qquad\Bigl\|\sum_i\bigl(N_P(W_i)-m(W_i)\bigr)\Bigr\|_2=o(\sqrt n).$$

*Proof.* For each side of each end on which $f$ is curved take a thin arm $U$ with $\Lambda(U)\le\varepsilon'\le1$. The rest of the curved pieces consists of finitely many windows $W_i$. Intervals with $f=0$ have no observations. So
$$
m-\sum_iN_P(W_i)-\sum_kN_P(J_k)=\sum_UN_P(U)+O(1),
$$
where the last term counts the bins with an end point of a piece inside, at most one for each. By Theorem A and (2.4) each $N_P(U)$ is within $C\sqrt{\varepsilon'n}$ of a constant, in $L^2$. The number of arms depends on $f$ only. So the variance is at most $C_f\varepsilon'n+C_f$. The windows are at the end of section 5. $\blacksquare$

*No independence of the arms is used.* The errors are added in $L^2$. In Lean this is `var_of_close` and `restSmall_of_parts` in [RestFixed.lean](../lean/TameBins/RestFixed.lean) and [RestMain.lean](../lean/TameBins/RestMain.lean).

*Critical ends.* Theorem B is stated for the Poisson model. The first sections of report B say that it gives `SmallArm` for fixed $n$ too, with a constant factor. With this the Corollary holds without the condition on the orders. This has to be written down with the repairs of sections 6 and 7.

**The form with gaps.** For the separate problem on a gap $[u,w]$ around $z$, or $[\Theta,\infty)$, the same holds with $I$ = gap, since $I$ is arbitrary in Theorem A and in the second part of Theorem B. So $\operatorname{Var}m(\text{gap})\le\varepsilon n$ for small gaps without flat intervals and large $n$.

**Not covered.**

1. *Flat intervals.* `RestSmall` also needs $\|N_P(J_k)-m(J_k)\|_2\le\varepsilon\sqrt n$ (`FlatClose`). This is a statement on the bins near the two ends of $J_k$. There are no forced knots inside of $J_k$, and a knot that is inserted at an end of $J_k$ may change the histogram on a fixed part of $J_k$. Written proofs are Theorem B of [flat-rayleigh.md](flat-rayleigh.md) and [V, section 7, Lemma 10]. Theorem A applies to the arms next to $J_k$ without a change.
2. *Critical ends at fixed $n$*, see above.
3. (Q1) and (Q2) are quoted. (Q1) is a theorem in Lean for the class on $[0,1]$. (Q2) is a theorem in Lean for that class as `envelope_at`, for best histograms on intervals that are not shorter than a fixed number of units. The version of section 2 is stated in Lean as `EnvelopeNear`.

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

**The interface.** The statements of sections 2 to 5 are in [ZoneInterface.lean](../lean/TameBins/ZoneInterface.lean) (namespace `TameBins.Zone`) and [LongInterface.lean](../lean/TameBins/LongInterface.lean). They compile. They are definitions of propositions, and each may be used as a hypothesis for the next. All are for exactly $n$ observations but `ZoneVariance`. The proofs of `ZoneMap`, `WinParts`, `NoLongBin` and `ArmThin` need none of the others.

| Statement | Content | Follows from | Lines |
|---|---|---|---:|
| `Long.NoLongBin` | Lemma 3, for all histograms within a fixed number of the least loss | (2.1), (2.3), (2.4) | 400 to 650 |
| `ZoneMap` | A zone as a part of one class | `exists_fill` | 250 to 400 |
| `ZoneCuts` | (Q1) for a part of a zone, as `Gap.Cuts` | `ZoneMap`, `exists_local_cuts`, `cuts_of_local`, `transfer_window` | 200 to 350 |
| `ZoneVariance` | Lemma 1 | `ZoneMap`, the tools of `DefectVar.lean` | 250 to 400 |
| `ZoneEnvelope` | (Q2), second and third moment | `EnvelopeNear`, `transfer_window` | 400 to 600 |
| `WinParts` | $m(Z)$ is the least number of bins of the best parts between the knots $a$ and $b$ | `segMin`, `seg_limit` | 150 to 300 |
| `ZoneCompare` | Lemma 5, in the form (4.2) | `NoLongBin`, `ZoneCuts`, `ZoneEnvelope`, `WinParts`, `best_with_cut` | 400 to 600 |
| `ArmPlain` | Theorem A | `ZoneVariance`, `ZoneCompare`, `ZoneEnvelope` | 600 to 900 |
| `ArmThin` | $\Lambda(U)\to0$ at the ends that are not critical | `Shape` | 250 to 400 |
| | **All ends that are not critical** | | **2,900 to 4,600** |

The proof of `EnvelopeNear` is not in this table. `armSmall_of_parts` (proved) says that `ArmPlain`, `ArmThin` and `ArmCritical` give `Rest.ArmSmall`. `ArmCritical` is `SmallArm` at the critical ends, which sections 6 and 7 have to give. `smallArm_of_plain` (proved) is the part without critical ends.

**How each step follows.**

* *`ZoneMap`.* The map of section 2, with $t=-\sigma a$. The statement has $n'^{1/3}\ge cK$, so $K\ge K_0$ makes $n'$ large, and "for all large $n'$" in `exists_local_cuts` becomes $K\ge K_0$.
* *`ZoneCuts`.* Divide the image of $[p_0,q_0]$ into blocks of length $b$ to $2b$ in units of $n'^{-1/3}$. There are at least $cK'-1$ of them if $[p_0,q_0]$ has $K'$ units. Couple the data in $Z$ with those of the problem for $(g,n')$, as in `cuts_likely` in [GapCuts.lean](../lean/TameBins/GapCuts.lean), but with another number $n'$ of expected observations. A cut on the image is a cut in $Z$ (`cuts_of_local`). The event depends on the data in $Z$ only, so `transfer_window` gives it for fixed $n$ with a constant factor. For few blocks the bound is at least 1 for a large $C$.
* *`ZoneVariance`.* The class of `ZoneMap`, and the variance of the count of an interval as in `window_variance_at`, whose constants depend on the class only. $Kn'^{2/3}\asymp KN\le4nP(Z)$.
* *`ZoneEnvelope`.* The map described after (Q2), with $S$ for the slope. A part with right counts at its ends is approximated by parts with left counts (`shift`, `loss_ends`), which are nearly best, so that `EnvelopeNear` with any fixed tolerance applies. Then the mean over the data outside of the window, and `transfer_window` for the second and the third power. For less than a fixed number of expected observations count them. The field `core` follows from `part` with `isBest_part`.
* *`WinParts`.* Nearly best partitions with left counts converge to a best part, with the same contents (`seg_limit`). In the other direction shift the knots with right counts a little to the right.
* *`ZoneCompare`.* The proof of Lemma 5. $E_i$ are stretches by `IsZone.stretch`, and `cube_eq` gives $H^3$. Take $[p_0,q_0]$ in the interior of $E_2$, so that the knots in $E_1$ and $E_3$ satisfy the strict inequalities of `best_with_cut`. `ZoneEnvelope` is used for $E$, $E'$ (second moment) and $Z$ (third moment), with $S=8s$. The knots $\kappa$ come from `Short.best`. The least and the greatest number: each best core has a list of contents in `best` (`IsBest.mem_best`).
* *`ArmPlain`.* Section 5, with the last remark there. The bound (4.2) is `fuzz`. $Y$ is the finite sum of the `winLo`, or `winHi`, of the good zones. They are independent by `field_iIndep`. Observations at the finitely many division points have probability 0.
* *`ArmThin`.* The four cases in section 1. Near the end $f$ is monotone. The bound $f\le Ct^{-L'}$ comes from $\theta$ by integration of $(\log f)'$.

**Critical ends** (estimates from the first version, to be revised with report B): Lemma 2 and Lemma 4, 250 to 400 lines. Lemma 6, 300 to 450. Cells, sites, rows, 600 to 900. Theorem B, first part 300 to 500, second part 350 to 500. In all 1,800 to 2,750 lines.

Stage 6 of [tame-lean-plan.md](tame-lean-plan.md) was estimated at 12,000 to 18,000 lines.

**Points to watch.**

* *Tolerance.* Lemma 3 has a gain of at least $\frac{\mathcal H}{300}$ for all bins and all samples. So no random tolerance is needed. (`LongInterface.lean` has $\frac{\mathcal H}{256n^2}$ as the bound, in the units of the loss. This asks for a smaller $\vartheta_0$ than in section 3: the gain is $\frac{\mathcal H}{128}$ minus four times $\vartheta_0\mathcal H$, so $\vartheta_0<\frac1{1024}$ is enough.)
* *Lemma 6 has no gain that is bounded below* (report B, finding 3). An earlier version of this section said the contrary. In step 2 with $c_2=0$ the gain tends to 0 if the bin ends directly behind $\tau$. For near fits one should prove instead that the bin with $\tau$ has no observation behind $\tau$. This has a fixed gain and is enough for counts. In step 1 the knot is moved to a fixed place. The other way is to work with best cores (`Gap.IsBest`), which are attained, so that a strict gain is enough. `ZoneInterface.lean` does this.
* *Order of quantifiers.* `exists_local_cuts` has $C,c$ first and then "for all large $n$", uniformly over the class. This is what is needed.
* *Constants.* $K_0$ is very large. With $\vartheta_0=\frac1{1000}$ the bound of Lemma 3 is less than 1 only for $H^3$ of the order $10^4$ or more.
