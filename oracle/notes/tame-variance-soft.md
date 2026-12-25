# Small regions add little to the variance: a short proof

*By an AI agent. Written proof, given the results quoted in section 2. Sections 1 to 5, 8 and 10 are repaired after [referee report A](../reviews/tame-variance-soft-referee-a.md), which found them correct after repairs. Sections 6 and 7 (critical ends) are rewritten after [referee report B](../reviews/tame-variance-soft-referee-b.md), which found them correct after repairs and has the proof for exactly $n$ observations. The new text has not been read by a referee. What the normal limit needs of Theorem A and Theorem B is proved in Lean (section 10). Not covered: flat intervals (section 8).*

Goal: the part `ArmSmall` of [RestInterface.lean](../lean/TameBins/RestInterface.lean), a large part of `RestSmall` in [NormalInterface.lean](../lean/TameBins/NormalInterface.lean). The note replaces most of [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T] and [unbounded-densities.md](unbounded-densities.md) = [U] in the proof of the normal limit. Also used: [variance-general.md](variance-general.md) = [V], [variance-h1.md](variance-h1.md) = [H1], [sparse-lean.md](sparse-lean.md).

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

> **Theorem B.** Let $U$ be a critical arm.
>
> 1. *Poisson model.* If $J\subset\bar U$ is a compact interval between two powers of 2, then $\operatorname{Var}m(J)\le C\,(nP(U)+1)$.
> 2. *Exactly $n$ observations.* Let $f$ and $U$ be fixed, $P(U)\le\frac12$. For large $n$ there is a power of 2 $a_n$ in $U$, not random, such that with the interval $I_n$ between $a_n$ and the outer end of $U$, and with $P$ as in Theorem A, $\|N_P(U)-m(I_n)\|_2=o(\sqrt n)$.

$U$ may have a pole as its end, and then $f$ is arbitrary on the other side of the pole. With $O=\bar U$ and $Y=m(I_n)$ this is `SmallArm` for each $\delta>0$, if the arm is so short that $CP(U)\le\frac\delta2$. $Y$ is `winLo` or `winHi` on a compact interval, on which $f$ is continuous and positive. No problem with a pole or on an unbounded interval is used.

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

Forced knots are used only where they are in Lean already: inside of a stretch on which, after an affine map, $f$ lies between two constants and $f'$ too. The only other forced knot is the one of Lemma 6, for the region where the observations are sparse.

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

In Lean the quoted fact for all lengths and with a tolerance is `EnvelopeNear` in [EnvelopeInterface.lean](../lean/TameBins/EnvelopeInterface.lean) (theorem `envelopeNear`). $J$ becomes a part of $[0,1]$ for a density with slope at most a constant and with $n'\asymp\nu^{3/2}$ if $\kappa\le1$, and $n'\asymp(\nu/\kappa)^{3/2}$ if $\kappa>1$. The variable there is a function of all data. Its mean over the data outside of the window, given those in the window, is a bound too, with the same moments.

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

Here norms cannot be added: $\sum_T\sqrt{\hat p(T)}$ may be infinite, for example for $f\sim\frac1{x\log^2x}$. Lemma 2 takes their place. This section and section 7 are written after [report B](../reviews/tame-variance-soft-referee-b.md) and follow the statements in [EdgeInterface.lean](../lean/TameBins/EdgeInterface.lean).

Let $U$ be a critical arm, $F=nf$, $\lambda(t)=t\,F(t)$, and $V$ the mass $n\int f$. $F$ decreases in $t$. By $|\theta-1|\le\frac18$, for $t<t'$ in $U$
$$
\Bigl(\frac{t'}t\Bigr)^{-1/8}\le\frac{\lambda(t')}{\lambda(t)}\le\Bigl(\frac{t'}t\Bigr)^{1/8},\qquad\frac{f(t)}{f(t')}\ge\Bigl(\frac{t'}t\Bigr)^{7/8}.\tag{6.1}
$$
As $V$ has the density $\lambda$ with respect to $\frac{dt}t$, integration gives $V(0,t)\ge8\lambda(t)$ at a pole and $V(t,\infty)\ge8\lambda(t)$ at an infinite end.

**A shell is one zone.** On $\{T\le t\le2T\}$ in $U$ we have $\frac{f(T)}{f(2T)}\le2^{9/8}<4$, and $\frac{|f'(T)|}{|f'(2T)|}\le\frac97\cdot2\cdot2^{9/8}<8$. So it is a zone with $\varphi=f(T)$, with $K\asymp\lambda(T)^{1/3}$ and $N\asymp\lambda(T)^{2/3}$.

**The row of cells.** Let $J=[2^i,2^j]$ be a compact interval in $U$, in the coordinate $t$. The absolute constants are chosen in the order $L\ge1$ (large, for dense shells), then $M_0\ge L$ (for sparse blocks). A shell in $J$ is *dense* if $\lambda\ge L$ somewhere on it.

* Take a maximal run of shells that are not dense. If its mass is at least $M_0$, divide it into *sparse cells* with a mass between $M_0$ and $2M_0$. On them $\lambda\le L$.
* If its mass is less than $M_0$, join it to the dense shell before it, or to the one after it if there is none before. So a *dense cell* is a dense shell with at most the mass $M_0$ added on each side.

If there is no dense shell and $V(J)<M_0$, nothing is divided. Then $\operatorname{Var}m(J)\le\mathbb EN(J)^2\le M_0+M_0^2$, and there is nothing to prove. Otherwise $J$ is a row of finitely many cells $1,\dots,k$, numbered in the direction of $t$. Each cell $j$ has mass at least $\frac12$, and its right end is at least twice its left end: for a sparse cell the mass is at most $L\log$ of this quotient, and $M_0\ge L$. Put
$$
a_j^2=1+\text{mass of cell }j,\qquad\text{so}\qquad\sum_ja_j^2\le3V(J)\le3nP(U).
$$

**Good cells.** For each cell $j=[c,d]$ there are an event $S_j$ of the data in $\bar U$ (*in all of $\bar U$, and not only in $J$*) and a variable $M_j\ge0$ of these data with the following properties.

* **(S1)** On $S_j$ there are two places $\tau_j\le\tau_j'$ in the cell, with counts, that depend on the data in the cell only. Let $P$ be a best histogram on an interval in $\bar U$ that contains the cell, or a part of such a histogram between two of its knots with the cell in between, with any counts at the ends. Then $P$ can be changed into a best histogram with the knot $\tau_j$, and also into one with the knot $\tau_j'$, and the number of bins changes by at most $M_j$. The number of bins of $P$ between $c$ and $\tau_j$, and between $\tau_j'$ and $d$, is at most $M_j$. Off $S_j$ the number of bins of $P$ in the cell is at most $M_j$.
* **(S2)** Let $l,r\in\bar U$ with $l\le\frac c2$ and $r\ge2d$. There is an event $S'$ of the data in $[l,r]$ with $\Pr(S')\ge p_0>0$ and $\Pr(S'\setminus S_j)\le C(e^{-\kappa V(l,c)}+e^{-\kappa V(d,r)})$.
* **(S3)** $\|M_j\|_3\le Ca_j$, and $\operatorname{Var}m(\text{cell }j)\le Ca_j^2$.

*Why (S1) does not say that all best histograms share a knot.* In a dense cell the cuts of (Q1) are for knots with left counts. A knot of $P$ may have the right count, and then only the exchange (2.5) is available. In a sparse cell the knot is shared, and $\tau_j=\tau_j'$.

**Runs.** *The probability that $S_j$ fails for $u$ consecutive cells is at most $Ce^{-c\sqrt u}$.* Proof: let $q=\lceil\sqrt u\,\rceil$. In the run choose at least $c\sqrt u-2$ cells at mutual distance at least $2q+1$, and at distance at least $q$ from the ends of the run. For each of them take $S'$ for the data within $q$ cells. These events are independent. All of them fail with probability at most $(1-p_0)^{c\sqrt u-2}$. Otherwise $S'\setminus S_j$ holds for one of them, and this has a probability of at most $C\sqrt u\,e^{-\kappa q/2}$, since each cell has mass at least $\frac12$. $\square$

**One cut.** Let $I'$ be a union of consecutive cells, $y$ a point between two of them, and $\Delta(y)$ as in the proof of Lemma 1. Then
$$
|\Delta(y)|\le4\sum_j\mathbf 1\{\text{all cells strictly between }y\text{ and }j\text{ fail}\}\,(M_j+1),\tag{6.2}
$$
where the sum is over the cells in $I'$.

*Proof.* Let $j$ be the first good cell to the right of $y$ in $I'$, and $\tau=\tau_j$. For a problem on $I''\ni\tau$ let $m_\tau(I'')$ be the least count of the best histograms with the knot $\tau$. It is the sum of the least counts of the problems on the two sides of $\tau$. By (S1) $m\le m_\tau\le m+M_j$, for $I'$ and for its part to the right of $y$. The part of the problem beyond $\tau$ is the same for both. Do the same to the left of $y$, with $\tau_{j'}'$ in the first good cell $j'$ on that side. (If there is no good cell on one side, use the end of $I'$.) What remains are the bins between the two knots, and by (S1) they are bounded by the $M$ of the two good cells and of the bad cells between them. One bin may contain $y$, or the end of a cell. This is the term $+1$. For the greatest count the signs are reversed. $\square$

**Conclusion.** By Hölder, (S3) and the bound for runs,
$$
\|\Delta(y)\|_2\le C\sum_j\|M_j+1\|_3\Pr(\text{all cells between fail})^{1/6}\le C\sum_je^{-c\sqrt{|i-j|}}a_j\qquad(y\text{ between }i\text{ and }i+1),
$$
and $\sum_y\|\Delta(y)\|_2^2\le C\sum_ja_j^2$ by the inequality of Cauchy and Schwarz. Lemma 2 with (S3) gives $\operatorname{Var}m(J)\le C(nP(U)+1)$. This is the first part of Theorem B, given (S1) to (S3).

**Dense cells.** Let $T$ be the start of the dense shell of the cell $[c,d]$, so $K\ge cL^{1/3}$. Use the six stretches of section 4 in this shell, with $H=K^{1/8}$. $S_j$ is the event that for each of them, with midpoint $p$,
$$
|W(l,p)|<\Phi(l),\qquad|W(p,r)|<\Phi(r)\qquad\text{for all }l,r\in\bar U\text{ on the two sides of the stretch},\tag{6.3}
$$
and that there are cuts $\tau_j$ in $E_2$ and $\tau_j'$ in $E_2'$.

*(S1).* By Lemma 4 $P$ has a knot in each stretch, so (2.5) changes $P$ only inside of $E=E_1\cup E_2\cup E_3$ into a best histogram with the knot $\tau_j$. The same holds for $\tau_j'$ and $E'$. Let $N_*$ be the number of observations in the cell but outside of the shell. Put $M_j=C(M(E)+M(E')+N_*+1)$ on $S_j$, and $M_j=C(M(\text{shell})+N_*+1)$ off $S_j$.

*(S3).* By Lemma 4 and (Q1) $\Pr(S_j^c)\le Ce^{-cK^{1/16}}$. The norms in $L^3$ are at most $CH\sqrt N\le Ca_j$ for $M(E)$, bounded for $N_*$, and $\|M(\text{shell})\|_6\Pr(S_j^c)^{1/6}\le CK\sqrt N\,e^{-cK^{1/16}}\le C\sqrt N$ for the bad event. For the variance compare the problem on the cell with the problem on its shell. On $S_j$ best histograms for both problems can be changed so that they have the knots $\tau_j,\tau_j'$. So $|m(\text{cell})-m(\text{shell})|\le CM_j$, and this is clear off $S_j$. So $\operatorname{Var}m(\text{cell})\le2\operatorname{Var}m(\text{shell})+C\|M_j\|_2^2\le Ca_j^2$ by Lemma 1.

*(S2).* $S'$ asks for the two cuts, and for (6.3) with $\frac12\Phi$ in place of $\Phi$ and only for places in $[l,r]$. By Lemma 4 and (Q1) $\Pr(S')\ge\frac12$ if $L$ is large. For places outside of $[l,r]$ let $x<l\le\frac c2$ (the other side is the same). By (6.1) $F(t)-F(p)\ge F(t)\bigl(1-(\frac tp)^{7/8}\bigr)$ for $t<p$. This is at least $\frac13F(t)$ for $t\le\frac p2$, and at least $\frac15F(t)$ for $t\le\frac34c$, because $c\le p$. As $l\le\frac c2$, the mass of $[\frac34c,c]$ is at most a constant times the mass of $[\frac c2,\frac34c]$. So with an absolute $c_1>0$
$$
\Phi(l)\ge c_1V(l,c),\qquad\Phi(x)\ge\Phi(l)+\tfrac13V(x,l).
$$
If $|W(l,p)|\le\frac12\Phi(l)$ and $|W(x,p)|\ge\Phi(x)$, then $|W(x,l)|\ge\frac12\Phi(l)+\frac13V(x,l)$. By (2.2) this happens for some $x$ with probability at most $2e^{-\Phi(l)/6}\le2e^{-c_1V(l,c)/6}$. On the other side $F(p)-F(t)\ge F(t)\bigl((\frac tp)^{7/8}-1\bigr)$, which is at least $\frac13F(t)$ for $t\ge2p$, and the rest is the same. This is (S2).

*There are no guards outside of $\bar U$.* (6.3) stops at the ends of $\bar U$. So the $S_j$ and $M_j$ are functions of the data in $\bar U$, and $P$ has to be best on an interval in $\bar U$. Section 7 provides this.

## 7. Sparse cells, and exactly $n$ observations

**Lemma 6 (the knot in a sparse block).** For all $L>0$, $B\ge0$ there are $G\ge1$, $A\ge2$ with the following property. Let $[x_1,x_2]\subset\bar U$ with $x_1>0$ and $\lambda\le L$ on it. Suppose that it contains exactly one observation $\tau$, that $V(x_1,\tau)\ge G$ and $x_2\ge A\tau$, and that for all $l\le x_1$ and $r\ge x_2$ in $\bar U$
$$
N[l,x_1)\le\tfrac32V(l,x_1)+B,\qquad N(x_2,r]\le2V(x_2,r)+B .\tag{7.1}
$$
Then every best histogram on an interval $I'\supset[x_1,x_2]$ in $\bar U$ (as in (S1)) has the knot $\tau$ with the right count. This includes the parts of best histograms between two knots, with any counts at the ends.

This is Lemma 8 of [tame-cuts.md](tame-cuts.md), with the proof there. In Lean it is `sparseKnot` in [EdgeSparseKnot.lean](../lean/TameBins/EdgeSparseKnot.lean). The idea: suppose that the bin with $\tau$ goes on behind $\tau$. There are few observations behind $\tau$ within a multiple of $\tau$, so the bin is low there. If the last knot before $\tau$ is far away, a cut at $\tau$ gains. If it is close, replace the knots just before $\tau$ by $q'$ and $\tau$, where $V(q',\tau)=\frac G2$. The bin $[q',\tau]$ costs at most $-\frac{G-1}\tau$, and all changes elsewhere cost at most $\frac{CL}\tau$. Both are exchanges of finitely many bins. No knot is moved by a small amount.

*The lemma is for best histograms and not for near fits.* If the bin with $\tau$ ends a little behind $\tau$, the gain of the exchange tends to $0$. So no fixed tolerance is possible here, other than in Lemma 3. For near fits one could prove only that the bin with $\tau$ has no observation behind $\tau$, which is enough for counts. It is not needed, because best histograms are attained in the setting with knots with left and right counts.

**The event for a sparse cell** $[x_1,x_2]$. Let $B=12$, take $G,A$ from Lemma 6, and $M_0=G+1+L\log A$. $S_j$: the cell has exactly one observation $\tau$, with $G\le V(x_1,\tau)\le G+1$, and (7.1) holds for all $l,r\in\bar U$. The mass from $\tau$ to $x_2$ is at least $L\log A$, and $\lambda\le L$. So $x_2\ge A\tau$, and Lemma 6 gives (S1) with $\tau_j=\tau_j'=\tau$ and $M_j=N(\text{cell})+1$. (S3) is clear, since the mass is at most $2M_0$ and $m\le N$.

*(S2).* $S'$ is the same event, with (7.1) replaced by $N[a,x_1)\le\frac54V(a,x_1)+B$ and $N(x_2,b]\le\frac32V(x_2,b)+B$ for $a,b\in[l,r]$. The three parts of $S'$ use disjoint data. This is why the right guard starts at $x_2$ and not at $\tau$. The pattern in the cell has a probability of at least $e^{-2M_0}$. By (2.2) the guards fail with probability at most $4e^{-B/4}<\frac14$. So $\Pr(S')\ge\frac34e^{-2M_0}$. If $S'$ holds and the first part of (7.1) fails at some $a<l$, then $W(a,l)\ge\frac12V(a,l)+\frac14V(l,x_1)$. By (2.2) this has probability at most $2e^{-V(l,x_1)/8}$. On the right $W(r,b)\ge\frac12V(r,b)+\frac12V(x_2,r)$ in the same way, with probability at most $2e^{-V(x_2,r)/4}$. This is (S2), and the first part of Theorem B is proved. $\blacksquare$

*At a pole $t$ also grows away from the pole.* So the pole is the left end in this section, and Lemma 6 covers both kinds of critical arms.

### Where the arm is cut off

Let $U$ be fixed, with $P(U)\le\frac12$ and with $2^J$ as its outer end, and let $n\to\infty$. Put $\Lambda=C_0\log n$ with a large absolute $C_0$. The *tip* $a_n$ is a power of 2.

* *Pole.* $V(0,\frac12a_n)\ge\Lambda^2$ and $V(0,a_n)\le4\Lambda^2$. This exists for large $n$: take the least power of 2 with the first property. By $V(0,t)\ge8\lambda(t)$ and (6.1) $V(0,2t)\le1.2\,V(0,t)$.
* *Infinite end.* $V(a_n,\infty)\le4$, for example the least such power of 2 above the outer end.

$I_n$ is the compact interval between $a_n$ and the outer end, and $Y=m(I_n)$. $Y$ depends on the data in $I_n$ only. By the first part $\operatorname{Var}Y\le C(nP(U)+1)$ in the Poisson model. Number the cells $j=1,2,\dots$ of $I_n$ from $a_n$ towards the outer end. Then
$$
a_j\le C\Lambda\,2^{j/16}.\tag{7.2}
$$
*Proof.* A sparse cell has mass at most $2M_0$. For a dense cell with the shell $T$ go back towards $a_n$ from $T$ as long as the shells are dense. These are at most $j$ shells, one in each cell. Where they begin, $\lambda\le L$ or the place is $a_n$. So $\lambda\le C(L+\lambda(a_n))2^{j/8}$ on the shell $T$ by (6.1), and $\lambda(a_n)\le\frac12\Lambda^2$ at a pole and $\lambda(a_n)\le\frac12$ at an infinite end. $\square$

(*Not* by (6.1) alone: a sparse cell may cover any number of shells. But after it $\lambda$ starts again from at most $L$.)

### No bin over a pole

**Lemma 7.** Let $z=0$ be a pole of the critical arm $U$, and $q=\frac12a_n$, so $V(0,q)\ge\Lambda^2$. For large $n$, off an event with a probability of at most $n^{-2}$ for exactly $n$ observations, every best histogram on every interval $I\supset U$ has a knot in $[0,2q]$. $f$ is arbitrary outside of $U$, and $n$ is large independently of $f$ if $2^J\ge4q$.

This is Lemma 7 of [tame-cuts.md](tame-cuts.md) with the repair in [its report](../reviews/tame-cuts-referee.md). In Lean it is `poleKnot` in [EdgePole.lean](../lean/TameBins/EdgePole.lean), with $(\log n)^2$ in place of $\Lambda^2$.

*Proof.* *Event.* For all intervals $Q$ with one end in $\{0,q,2q\}$ and $n\int_Qf<\infty$
$$
W(Q)^2\le\Lambda\Bigl(n\int_Qf+\Lambda\Bigr).
$$
By (2.3) for $n\int_Qf\in[2^{k-1},2^k)$, and for $n\int_Qf<1$, this fails in the Poisson model with probability at most $C\log n\,e^{-c\Lambda}$. For exactly $n$ observations it is at most $C\sqrt n$ times larger, since $\Pr(\operatorname{Poi}(n)=n)\ge\frac c{\sqrt n}$. For large $C_0$ and $n$ this is less than $n^{-2}$.

*Cuts.* If there is no knot in $[0,2q]$, a bin $[l,r)$ has $l<0$ and $r>2q$. (It may be infinite, or empty.) Cut it at $q$, also at $2q$ if $r\ge3q$, and also at $0$ if $|l|>q$. All pieces have length at least $q$ and an end in $\{0,q,2q\}$. Let $\mu_1=\frac{V(0,q)}q$. The piece that ends at $q$ has the mean $\mu_1$, or it has length at most $2q$ and mean at least $\frac12\mu_1$. The piece that starts at $q$ lies in $[q,3q)$, so its mean is at most $F(q)=\frac{\lambda(q)}q\le\frac18\mu_1$. (If $r<3q$, it is in $U$ because $4q\le2^J$.) Let $\mu_*$ be the largest mean, so $\mu_*\ge\frac12\mu_1$. In (2.1) the last sum is at least
$$
\frac q2\Bigl(\mu_*-\frac{\mu_1}8\Bigr)^2\ge\frac q2\Bigl(\frac34\mu_*\Bigr)^2\ge0.28\,q\mu_*^2\ge0.14\,\Lambda^2\mu_*,
$$
since $q\mu_*\ge\frac12\Lambda^2$. There are at most four pieces, and on the event the first sum in (2.1) is at most
$$
4\Lambda\mu_*+\frac{4\Lambda^2}q\le(4\Lambda+8)\mu_*.
$$
This is smaller for $\Lambda\ge40$, so the cuts gain. $\square$

### Second part of Theorem B

Exactly $n$ observations. Let $P$ be a best histogram on $I\supset U$ with the least count. (For the greatest one the proof is the same.)

*The outer end.* Let $E^\circ$ be the union of three stretches of $n^{1/24}$ units next to the outer end of $U$, as $E'$ in section 4. By Lemma 3 and (Q1), off an event with a probability of at most $C_fe^{-n^{c}}$, $P$ has a knot in each of them, and there is a cut $\tau^\circ$ in the middle one. Best histograms on $I_n$ have the knot $\tau^\circ$, since the outer end is a knot with a left count for them. By (2.6) $\|M(E^\circ)\|_2\le C_fn^{\frac1{24}+\frac13}=C_fn^{3/8}$.

*The bad event* $B$ is this one and, at a pole, that of Lemma 7. So $\Pr(B)\le2n^{-2}$ for large $n$.

*Off $B$: from $P$ to a problem in $\bar U$.* At a pole $P$ has a knot $\kappa\in[0,a_n]$, and at an infinite end put $\kappa=\infty$. **Let $R\subset\bar U$ be the interval between $\kappa$ and the outer end of $U$.** It contains $I_n$. Let $m(R)$ be the least count of the problem on $R$, where $\kappa$ has its count in $P$. As in the proof of Lemma 5, with $\tau^\circ$ at one end only,
$$
|N_P(R)-m(R)|\le C(M(E^\circ)+1).
$$
In detail: let $m_0$ be the least count of the problem between $\kappa$ and $\tau^\circ$. By (2.5) $P$ can be changed inside of $E^\circ$ into a best histogram with the knot $\tau^\circ$, and its part between $\kappa$ and $\tau^\circ$ may be replaced by one with $m_0$ bins. This does not lower the count of $P$, so $|N_P(R)-m_0|\le C(M(E^\circ)+1)$. Lemma 3 and (2.5) also hold for the problem on $R$, so $|m(R)-m_0|\le CM(E^\circ)$.

*From $R$ to $I_n$.* (S1) applies to the problems on $R$ and on $I_n$ and to all cells. In the first good cell $j$, counted from $a_n$, let $\tau=\tau_j$ (or $\tau_j'$ at an infinite end, the one that faces $a_n$). With $m_\tau$ as in the proof of (6.2), $m_\tau-m\in[0,M_j]$ for both problems, and the part between $\tau$ and the outer end is the same for both. On the other side of $\tau$ count the bins. So
$$
|N_P(U)-Y|\le E_1+n\mathbf 1_B,\qquad E_1=C\Bigl[N(\bar U\setminus I_n)+M(E^\circ)+\sum_j\mathbf 1\{\text{cells }1,\dots,j-1\text{ fail}\}(M_j+1)+1\Bigr].\tag{7.3}
$$
If no cell is good, the sum covers all of $I_n$. Beyond $a_n$ the bins are counted by the observations.

*The norm of $E_1$ in the Poisson model.* $\|N(\bar U\setminus I_n)\|_2\le C\Lambda^2$. By Hölder, as in section 6, and (S3) the sum has the norm $C\sum_je^{-c\sqrt j}a_j$. For $j\le\log_2n$ use (7.2). These terms add up to at most $Cn^{1/16}\Lambda$. For the others $a_j\le C\sqrt n$, and they add up to at most $C\sqrt n\,\sqrt{\log n}\,e^{-c\sqrt{\log n}}$. So $\|E_1\|_2=o(\sqrt n)$.

*Exactly $n$ observations.* $E_1$ is a function of the data in $\bar U$, and $P(U)\le\frac12$. So (2.4) gives $\mathbb E_{\text{fixed }n}E_1^2\le C\,\mathbb E_{\text{Poisson}}E_1^2=o(n)$. And $n^2\Pr(B)\le2=o(n)$. So $\mathbb E(N_P(U)-Y)^2=o(n)$. $\blacksquare$

*Why no guards at a large distance are needed.* Each $S_j$ stops at the ends of $\bar U$. All that depends on data outside of $\bar U$ is in $B$, and $B$ is so rare that $n^2\Pr(B)$ is small. The error $E_1+n\mathbf 1_B$ is *not* a function of the data in $\bar U$, and it cannot be replaced by one (section 12 of tame-cuts.md). This is why `SmallArm` in [RestInterface.lean](../lean/TameBins/RestInterface.lean) asks only for $Y$ to be such a function.

*In the Poisson model* the same proof gives the same result. There $n\mathbf 1_B$ is replaced by the number of observations on $B$.

## 8. All of the line, and what is not covered

Let $f$ satisfy `Shape`, and let $z_1,z_2,\dots$ be the finitely many ends of its pieces, with $\pm\infty$. Let $J_k$ be the maximal flat intervals.

> **Corollary (exactly $n$ observations).** For every $\varepsilon>0$ there are finitely many disjoint windows $W_i$, as in `IsWindow`, that carry all of $P\{f'\ne0\}$ but $\varepsilon$, such that for large $n$
> $$\operatorname{Var}\Bigl(m-\sum_iN_P(W_i)-\sum_kN_P(J_k)\Bigr)\le\varepsilon n,\qquad\Bigl\|\sum_i\bigl(N_P(W_i)-m(W_i)\bigr)\Bigr\|_2=o(\sqrt n).$$

*Proof.* For each side of each end on which $f$ is curved take an arm $U$ that is thin with $\Lambda(U)\le\varepsilon'\le1$, or critical with $P(U)\le\varepsilon'\le\frac12$. The rest of the curved pieces consists of finitely many windows $W_i$. Intervals with $f=0$ have no observations. So
$$
m-\sum_iN_P(W_i)-\sum_kN_P(J_k)=\sum_UN_P(U)+O(1),
$$
where the last term counts the bins with an end point of a piece inside, at most one for each. By Theorem A, Theorem B and (2.4) each $N_P(U)$ is within $C\sqrt{\varepsilon'n}$ of a constant, in $L^2$, for large $n$. The number of arms depends on $f$ only. So the variance is at most $C_f\varepsilon'n+C_f$. The windows are at the end of section 5. $\blacksquare$

*No independence of the arms is used.* The errors are added in $L^2$. In Lean this is `var_of_close` and `restSmall_of_parts` in [RestFixed.lean](../lean/TameBins/RestFixed.lean) and [RestMain.lean](../lean/TameBins/RestMain.lean).

**The form with gaps.** For the separate problem on a gap $[u,w]$ around $z$, or $[\Theta,\infty)$, the same holds with $I$ = gap, since $I$ is arbitrary in Theorem A and in the second part of Theorem B. So $\operatorname{Var}m(\text{gap})\le\varepsilon n$ for small gaps without flat intervals and large $n$.

**Not covered.**

1. *Flat intervals.* `RestSmall` also needs $\|N_P(J_k)-m(J_k)\|_2\le\varepsilon\sqrt n$ (`FlatClose`). This is a statement on the bins near the two ends of $J_k$. There are no forced knots inside of $J_k$, and a knot that is inserted at an end of $J_k$ may change the histogram on a fixed part of $J_k$. Written proofs are Theorem B of [flat-rayleigh.md](flat-rayleigh.md) and [V, section 7, Lemma 10]. Theorem A applies to the arms next to $J_k$ without a change.
2. (Q1) and (Q2) are quoted. (Q1) is a theorem in Lean for the class on $[0,1]$. (Q2) is a theorem in Lean for that class as `envelope_at`, for best histograms on intervals that are not shorter than a fixed number of units. The version of section 2 is `envelopeNear` in Lean.

## 9. One inequality for all monotone densities?

**Simulation.** Optimal histograms of Poisson samples by dynamic programming, with a program that finds the free knots without a fixed grid. The candidates are both sides of each observation and places in the gaps. In each of 12 rounds the program computes, for every place, the least excess of a histogram with a knot there. It keeps the places with a small excess and their neighbours, and halves the distances. The table has $\operatorname{Var}(m_S)/(nP(S))$ for the greatest count and $n=300$. It is the mean of the values from three groups of 100 samples, so a single variance has an error of about 8%. A maximum over many $S$ is too large for this reason. Program and output: [free_knot_variance](../sim/free_knot_variance/README.md).

| Density | mean of $m$ | $S$ = all | largest value, $P(S)=\frac18$ | same, $P(S)=\frac1{128}$ | $S$ = every second of 32 intervals |
|---|---:|---:|---:|---:|---:|
| uniform (exact formula) | 21.4 | 0.40 | 0.36 | 0.28 | 0.25 |
| $2x$ | 41.5 | 0.36 | 0.38 | 0.43 | 0.25 |
| $\propto(1+x)^{-1.2}$ on $x>0$ | 93.5 | 0.37 | 0.40 | 0.55 | 0.36 |
| $\propto x^{-0.9}$ on $(0,1)$ | 104.9 | 0.37 | 0.39 | 0.57 | 0.32 |
| $1/(x\log^2x)$ on $x>e$ | 90.9 | 0.34 | 0.40 | 0.66 | 0.33 |
| pole $1/(x(1-\log x)^2)$ on $(0,1)$ | 61.1 | 0.40 | 0.40 | 0.68 | 0.30 |

*Checks.* For the uniform density a histogram is best if and only if all its heights are equal to $N$, the number of observations. So the greatest count has a knot at each $\frac kN$ that has exactly $k$ observations to its left. No program for free knots is used in this row. (The ties are exact there, and the program does not find all of them.) For each other density the count was computed again for 8 samples with twice as many places at the start, 15 rounds, a larger tolerance, and the *least* count in place of the greatest one. It was the same in 39 of 40 cases. In the last four rows samples with an observation in the outer $0.0002$ of the probability on either side are changed there, to avoid numbers that are too large.

*An earlier table.* The first version of this table came from a grid with refinement. Report B did not confirm it: the program of the referee gave $0.15$ for the pole, where the table had $0.31$, and $0.14$ to $0.20$ for $2x$, where it had $0.39$. On the same 15 samples of $2x$ that program finds 28 to 31 bins on average, and the program here 38. On 15 samples for the pole it finds 48 to 52, and the older program here 59. Its count grows when its grid gets finer, and for $2x$ its histograms cost more in most of the samples. So its grid is too coarse where $f$ is nearly flat, as report B supposed. The new values agree with the first table up to the error of the simulation. The largest change is at the pole.

The intervals of each length divide the line into parts of equal probability. In 62 random monotone densities with up to 12 pieces (steps, plateaus, slopes, $f(1)/f(0)$ between 1 and about 8, half of them below 1.4, $n=120$ and $400$, greatest or least count) the variance of the full count was never above $0.44n$. An earlier run of 57 gave $0.49n$ at most, with $n=150$. The larger values for small $S$ are natural: if $nP(S)\le1$, the count is nearly the number of observations, and the ratio is up to 1. **So there is no sign of a counterexample with $C=1$.** (These two runs used the older program with a grid. A first version of it gave ratios up to 16 at poles and tails. They went away when the costs were added from the other side, the small ones first. So I take them for an effect of rounding and of the tolerance for ties: costs at distance $t$ are of the size $1/t$.)

The knot of Lemma 6 was tested on $F=\lambda/t$ with planted isolated observations, with the mass $g$ on both sides, about 330 to 490 windows per setting for $\lambda=0.3$ and 130 to 200 for $\lambda=1$. With $g=3$ and $B=2$ the knot was always there, for both values. With $g=1$ and $B=4$ it was missing in 101 of 480 and in 90 of 197 windows.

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

**The interface.** The statements of sections 2 to 5 are in [ZoneInterface.lean](../lean/TameBins/ZoneInterface.lean) (namespace `TameBins.Zone`) and [LongInterface.lean](../lean/TameBins/LongInterface.lean). They are definitions of propositions, and each may be used as a hypothesis for the next. All of them are now theorems (`noLongBin`, `zoneMap`, `zoneCuts`, `zoneVariance`, `zoneEnvelope`, `winParts`, `zoneCompare`, `armPlain`, `armThin`). The table and the text below are the plan from before. All are for exactly $n$ observations but `ZoneVariance`. The proofs of `ZoneMap`, `WinParts`, `NoLongBin` and `ArmThin` need none of the others.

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

`armSmall_of_parts` (proved) says that `ArmPlain`, `ArmThin` and `ArmCritical` give `Rest.ArmSmall`. `ArmCritical` is `SmallArm` at the critical ends, by sections 6 and 7. `smallArm_of_plain` (proved) is the part without critical ends.

**How each step follows.**

* *`ZoneMap`.* The map of section 2, with $t=-\sigma a$. The statement has $n'^{1/3}\ge cK$, so $K\ge K_0$ makes $n'$ large, and "for all large $n'$" in `exists_local_cuts` becomes $K\ge K_0$.
* *`ZoneCuts`.* Divide the image of $[p_0,q_0]$ into blocks of length $b$ to $2b$ in units of $n'^{-1/3}$. There are at least $cK'-1$ of them if $[p_0,q_0]$ has $K'$ units. Couple the data in $Z$ with those of the problem for $(g,n')$, as in `cuts_likely` in [GapCuts.lean](../lean/TameBins/GapCuts.lean), but with another number $n'$ of expected observations. A cut on the image is a cut in $Z$ (`cuts_of_local`). The event depends on the data in $Z$ only, so `transfer_window` gives it for fixed $n$ with a constant factor. For few blocks the bound is at least 1 for a large $C$.
* *`ZoneVariance`.* The class of `ZoneMap`, and the variance of the count of an interval as in `window_variance_at`, whose constants depend on the class only. $Kn'^{2/3}\asymp KN\le4nP(Z)$.
* *`ZoneEnvelope`.* The map described after (Q2), with $S$ for the slope. A part with right counts at its ends is approximated by parts with left counts (`shift`, `loss_ends`), which are nearly best, so that `EnvelopeNear` with any fixed tolerance applies. Then the mean over the data outside of the window, and `transfer_window` for the second and the third power. For less than a fixed number of expected observations count them. The field `core` follows from `part` with `isBest_part`.
* *`WinParts`.* Nearly best partitions with left counts converge to a best part, with the same contents (`seg_limit`). In the other direction shift the knots with right counts a little to the right.
* *`ZoneCompare`.* The proof of Lemma 5. $E_i$ are stretches by `IsZone.stretch`, and `cube_eq` gives $H^3$. Take $[p_0,q_0]$ in the interior of $E_2$, so that the knots in $E_1$ and $E_3$ satisfy the strict inequalities of `best_with_cut`. `ZoneEnvelope` is used for $E$, $E'$ (second moment) and $Z$ (third moment), with $S=8s$. The knots $\kappa$ come from `Short.best`. The least and the greatest number: each best core has a list of contents in `best` (`IsBest.mem_best`).
* *`ArmPlain`.* Section 5, with the last remark there. The bound (4.2) is `fuzz`. $Y$ is the finite sum of the `winLo`, or `winHi`, of the good zones. They are independent by `field_iIndep`. Observations at the finitely many division points have probability 0.
* *`ArmThin`.* The four cases in section 1. Near the end $f$ is monotone. The bound $f\le Ct^{-L'}$ comes from $\theta$ by integration of $(\log f)'$.

**Critical ends.** The statements are in [EdgeInterface.lean](../lean/TameBins/EdgeInterface.lean) (namespace `TameBins.Edge`). There `armCritical_of_parts` is proved: `ArmMove`, `SlowEnd`, `TipExists`, `RowGoal`, `RowVar` and `EdgeError` give `Zone.ArmCritical`. Also proved is `rowGoal_of_parts`: `SmallCell`, `DenseCell`, `SparseCell`, `Division` and `RunBound` give `RowGoal`. All statements on best histograms are for lists of knots, for a sample of any size and for a mass function that is not tied to this size. So they serve the Poisson model and exactly $n$ observations. All rows of the table are theorems now, by several agents (files `Edge*.lean`, `LongMono*.lean`). With them [NormalLimitAll.lean](../lean/TameBins/NormalLimitAll.lean) has `Zone.armCritical`, `Rest.armSmall` and `normalLimit`.

| Statement | Content | Section |
|---|---|---|
| `ArmMove`, `SlowEnd` | All ends in the coordinate $t$, and (6.1) from $\theta\in[\frac78,\frac98]$ | 1, 6 |
| `PartsWin`, `OptExists`, `CutInsert` | Counts of a window, existence, the exchange (2.5) | 2 |
| `LineBound`, `PoissonEnvelope` | (2.2), and (Q2) for data in the Poisson model | 2 |
| `Long.tame`, `Long.tame_far` | Lemma 4, with a fixed gain | 3 |
| `SparseKnot` | Lemma 6 | 7 |
| `SmallCell`, `DenseCell`, `SparseCell` | (S1), (S2), (S3) | 6, 7 |
| `Division`, `RunBound` | The row of cells with (7.2), and runs of bad cells | 6, 7 |
| `RowCut` | (6.2) | 6 |
| `EfronCuts`, `RowVar` | Lemma 2, and the first part of Theorem B | 2, 6 |
| `TipExists`, `PoleKnot` | $a_n$, and Lemma 7 | 7 |
| `OuterEnd` | The knot $\tau^\circ$ at the outer end | 7 |
| `EdgeError` | (7.3), the norm of $E_1$ and the transfer | 7 |

Stage 6 of [tame-lean-plan.md](tame-lean-plan.md) was estimated at 12,000 to 18,000 lines.

**Points to watch.**

* *Tolerance.* Lemma 3 has a gain of at least $\frac{\mathcal H}{300}$ for all bins and all samples. So no random tolerance is needed. (`LongInterface.lean` has $\frac{\mathcal H}{256n^2}$ as the bound, in the units of the loss. This asks for a smaller $\vartheta_0$ than in section 3: the gain is $\frac{\mathcal H}{128}$ minus four times $\vartheta_0\mathcal H$, so $\vartheta_0<\frac1{1024}$ is enough.)
* *Lemma 6 has no gain that is bounded below* (report B, finding 3), see section 7. It is used for best histograms (`Gap.IsBest`), which are attained, so a strict gain is enough.
* *Order of quantifiers.* `exists_local_cuts` has $C,c$ first and then "for all large $n$", uniformly over the class. This is what is needed.
* *Constants.* $K_0$ is very large. With $\vartheta_0=\frac1{1000}$ the bound of Lemma 3 is less than 1 only for $H^3$ of the order $10^4$ or more.
