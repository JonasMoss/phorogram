# From the sample to the limit problem, for the oracle and for a pilot

**Superseded by [ratio-one-general.md](../ratio-one-general.md).** Kept because a referee report refers to it.

**Status.** Written by an AI agent. Not refereed, no human has read it, nothing is in Lean. Marks: **[P]** proved here, **[Q]** quoted from other notes, **[H]** heuristic, **[N]** numerical.
**Main point.** The passage from the sample does not need boxes at the small scale, boundary data, visiting probabilities or local times. Cut $[0,1]$ into windows of fixed length $R$ in *natural* units instead. There the count is of order $\lambda^{1/5}$ with probability near one, distant data decouple exactly (Lemma 1), and errors of size $o(1)$ in total variation do no harm.
**What is left of the limit problem** is one statement (H) on the Gaussian lattice problem of [grid-law.md](../grid-law.md), Theorem 0, with a price. It has one parameter and no boundary data.
**Proved:** (H) gives $m_f/J\to c_*\int(f'^2/f)^{4/15}$ and $m_g/m_f\to1$, for kernel pilots from the same sample, for $f\in C^{1,1}$ and $T\ll G\le n^{7/11-\epsilon}$ (Theorem 1). Without (H): $m_g/m_f\to1$ for $T\ll G\le n^{11/28-\epsilon}$ if the slope error is $o((T/G)^{1/2})$ (Theorem 2).
**Not proved:** (H). Grids $n^{7/11}\le G\ll n^{3/4}$. Pilots with (S) alone. The unconditional result on the paper's grid $n^{5/12}$.

GL = grid-law.md, GP = [grid-pilots.md](../grid-pilots.md), RO = [ratio-one.md](../ratio-one.md), MC = [mean-constant.md](../mean-constant.md), LT = [limit-theorem.md](../limit-theorem.md).

**Notation.** $T=n^{1/3}$, $\lambda=G/T$, $w=\lambda^{-2/5}$, $J=T\lambda^{1/5}=Tw^{-1/2}$, $p=w^3=\lambda^{-6/5}$. Note $\lambda w^{5/2}=1$. Natural length is $T|I|$, natural height is $T^2(P_n-P)$. The mesh is $1/\lambda$. In these units a bin of length $l$ costs $\frac{\sigma^2l^3}{12}+\frac{(\Delta Y)^2}l$ in $nL$, if the target has slope $\sigma$, and $Y$ has variance $f$ per unit length.

## 1. The hypothesis

**Lattice problem.** $\xi_i$ iid $N(0,1)$, $i\in\mathbb Z$. A bin of $k$ sites costs $\frac{\theta k^3}{12}+\frac{(\sum\xi)^2}k+\beta\theta^{2/5}$. $K_{\theta,\beta}$ is the optimal set as in GL, section 3, and $\psi(\theta,\beta)=\Pr(0\in K_{\theta,\beta})$. For $\beta=0$ this is $\psi(\theta)$ of GL. For fixed $\beta$ and small $\theta$ the set exists and is unique by Lemma 1.

> **(H)** There are $b>0$ and a function $\nu_*$ on $[-b,b]$, continuous at $0$, with $\theta^{-4/15}\psi(\theta,\beta)\to\nu_*(\beta)$ as $\theta\to0$ for every $|\beta|\le b$. Put $c_*=\nu_*(0)$.

By GL, Theorem 0, $0<c_*<\infty$. For the ratio alone less is enough:

> **(H′)** (i) $\lim_{h\to0}\limsup_{\theta\to0}\theta^{-4/15}\{\psi(\theta,-h)-\psi(\theta,h)\}=0$. (ii) $\psi(\theta')/\psi(\theta)\to1$ when $\theta\to0$ and $\theta'/\theta\to1$.

(H) implies (H′). (i) is (D) of RO for the lattice. I do not see how (i) gives (ii).

## 2. Results

$f$ is a density on $[0,1]$ with $f\in C^{1,1}$, $\inf f>0$ and $\inf|f'|>0$. For $f\in C^{1,\alpha}$ see section 7.

**Pilots.** Either $g$ is deterministic, or $g=g_b$ is the reflected Gaussian kernel estimate from the same sample with deterministic $b$, $b\log n\to0$, $nb^3/\log n\to\infty$. A deterministic $g$ is absolutely continuous with $|g'|\le M_0$ and $\sup_{[\zeta,1-\zeta]}|g'-f'|\to0$ for each $\zeta>0$. In both cases let $\omega$ be the oscillation of $g'$ over intervals of length $R/T$ in $[\zeta,1-\zeta]$. We need $\lambda\,\omega\to0$ in probability for all $R,\zeta$. (For $g_b$, $\omega\le C_R\{\frac1T+\frac{(\log n)^{1/2}}{T(nb^5)^{1/2}}\}$ with probability tending to one. For $b\ge cn^{-1/5}$ the condition follows from (2.1).) The oracle is the case $g=f$.

**Theorem 1 [P, given (H)].** Let $\lambda\to\infty$ and
$$\lambda^{11/10}\log n/T\to0,\qquad\text{for instance }G\le n^{7/11-\epsilon}.\tag{2.1}$$
Under (H), for all minimizers at once, in probability
$$\frac{m_f}J\to c_*\int_0^1\Bigl(\frac{f'^2}f\Bigr)^{4/15}dx,\qquad\frac{m_g}J\to\text{the same limit},\qquad\frac{m_g}{m_f}\to1.$$
Under (H′) $m_g/m_f\to1$ still holds.

**Theorem 2 [P, no hypothesis].** Let $\lambda\to\infty$, $\ \lambda^{28/5}(\log n/T+\omega)\to0$, and $\lambda^{1/2}\sup_{[\zeta,1-\zeta]}|g'-f'|\to0$ in probability for each $\zeta$. Then $m_g/m_f\to1$ in probability.
*For $b\asymp n^{-1/5}$ this covers all $G$ with $T\ll G\le n^{11/28-\epsilon}$.* ($\frac{11}{28}=0.393$. There $\lambda\le n^{0.06}$ and the slope error is about $n^{-1/5}$.)

Theorem 2 has explicit exponents, unlike RO, Theorem 1. It asks for the slope error $\lambda^{-1/2}$, which is the condition for equal cuts suggested in RO, section 6. It does not claim equal cuts, and $g$ may not depend on the sample in an arbitrary way.

**A bandwidth from the sample.** If $\hat b$ takes values in $\{2^{-j}\}$ and $\hat b/b_n$ is tight in $(0,\infty)$ for a deterministic $b_n$, both theorems hold for $g_{\hat b}$: up to a small probability only boundedly many values occur. [P]

**The idea of the proof.** Take windows of natural length $2R$ with $R$ fixed.
* *Far data* act only through a random exact common knot at tight distance.
* *A constant error* $g-f$ on a window costs nothing, since it telescopes. *A small slope error* is a small drift of the path, so it changes the law of the window by $o(1)$ in total variation, plus a change of $\sigma$, that is of $\theta$.
* *Dependence of $g$ on the window:* the slope of $g_b$ at the window is asymptotically independent of the inside, since the inside moves it by $(nb^3)^{-1}$ and its noise is $(nb^3)^{-1/2}$.
* *The lattice of heights* and the rest are small errors of cost. They are absorbed by a small price (Theorem 1) or by a bound on near ties (Theorem 2).

## 3. Lemma 1: exact common knots, with a density that does not depend on $\lambda$

RO, step 3, forces a *fixed* grid point, with probability $\lambda^{-C_1}$. **Do not fix the point.** The place where $Y$ is least on a short interval works with a probability bounded below.

*Setting.* $q$ runs through the class $\mathcal Q_\eta$ of targets with $|q'-\sigma|\le\eta|\sigma|$ on an interval $I_0$ of natural length at most $2(\log n)^2$, $|\sigma|\ge c$. $\eta$ is a small constant. The path is the sample or the Gaussian lattice. The fits are minimizers for $q$, with price $\beta p$, $|\beta|\le b$, on an interval with grid ends that contains or is contained in $I_0$. In the first case assume that no bin meeting the middle half of $I_0$ is longer than $\frac14$ of $I_0$.

**Lemma 1 [P, by the proof of MC, Lemma 5].** There are $c,C$ such that for large $\lambda$ (and $n$), with probability at least $1-Ce^{-c\sqrt d}$, a given interval of natural length $d\ge1$, in $I_0$ and in the middle half of $I_0$ in the first case, contains a grid point $t^*$, a function of the path only, that is a knot of **every** such fit for **every** $q\in\mathcal Q_\eta$ at once.

*Proof.* Scale so that $\sigma=1$ and the variance is one. Use the event $\mathcal A$ of MC, Lemma 5, around an integer $i$: buffers, walls, a spike $S$ in the middle, a cone with tip $t^*$, guards. Define $t^*$ as the argmin of the path over the **grid points** of $S$. Four things change.

1. *Probability.* All conditions except the cone within distance $\kappa$ of its tip hold with probability bounded below in the limit $\lambda\to\infty$, by Donsker's theorem and strict margins. Near the tip we need: *the probability that some grid $t\in S$ with $\frac1\lambda\le|t-t^*|\le\kappa$ has $Y(t)<Y(t^*)+\Lambda|t-t^*|$ is at most $C\Lambda\sqrt\kappa+C\sqrt\lambda/T$ for large $\lambda$.* (No second term in the Gaussian case. In the sample it tends to zero, as $\lambda\ll T$. It comes from the lattice of heights with step $1/T$.)
Take $|t-t^*|\in[d',2d']$ with $d'\lambda\ge1$, and divide $S$ into blocks of $\lceil d'\lambda/4\rceil$ steps. The minima over two blocks at distance of order $d'$, with a block between them if $d'\lambda\ge8$, then differ by at most $h=2\Lambda d'$. Given the increments outside the block between them this has probability at most $C(h+\frac1T)/\sqrt{d'}$. (If $d'\lambda<8$ there are boundedly many steps between the two points, and the bound for a sum of a few steps does the same.) The walk must also stay above this level, up to an error of order $\sqrt{d'}$ with Gaussian tails, on both sides up to the ends of $S$. This has probability at most $C(d'/\rho_1)^{1/2}(d'/\rho_2)^{1/2}$, with $\rho_i$ the distances to the ends. The sum over the blocks is bounded. So scale $d'$ contributes $C\Lambda\sqrt{d'}+C/(T\sqrt{d'})$. Sum over dyadic $d'$ in $[\frac1\lambda,\kappa]$. The steps are Poisson with mean $n/G\to\infty$, or normal, so the local bounds are uniform.
2. *The target.* On $\mathcal A$ take as noise path of $q$ the path $Y^q=Y-D$, $D(t)=T\int(q-f)$ in natural time, minus its linear part at $i$. A linear part telescopes on comparisons with common ends. Then $|D'(t)|\le C\eta|t-i|$, and the distance of $D$ from its chord is at most $C\eta l_1l_2$. This is a small share of the gain $\frac12l_1l_2$ in the buffer step. Biases of bins agree with $\frac{l^3}{12}$ up to a factor $1+O(\eta)$. So steps 1 to 3 of MC, which have fixed margins, are unchanged.
3. *The price.* A comparison in $\mathcal A$ adds boundedly many knots, at a cost $O(p)$, and removes at most $C\lambda$ knots, at a cost at most $Cb\lambda p=Cb\lambda^{-1/5}$. Both tend to zero.
4. *The last step.* Let $c_1\le\dots\le c_2$ be the knots in $S$ and $a_0,b_0$ their neighbours. Replace them by $t^*$. As in MC the noise of the two outer bins falls by at least $\frac45y^*(\Lambda-C\eta)\{|c_1-t^*|+|c_2-t^*|\}$, and their bias changes by at most $2(1+C\eta)$ times the same sum. **Every error is proportional to this sum:** the drift is Lipschitz with constant $C\eta$, and at most $\lambda|c_2-c_1|$ knots are lost, which costs $b\lambda^{-1/5}|c_2-c_1|$. So the change pays unless $c_1=c_2=t^*$. This is why the common knot is exact.

*Rate.* Truncate the guards of $\mathcal A_i$ at distance $\sqrt d$. The truncated events for $i$ at mutual distance $C\sqrt d$ are independent (Poisson or Gaussian model), each with probability at least $p_0>0$. So all of them fail with probability at most $e^{-c\sqrt d}$. A guard is violated beyond distance $\sqrt d$ (and up to $C(\log n)^2$) with probability at most $Cde^{-c\sqrt d}$. The conditioning on $N=n$ costs a constant. $\square$

**Long bins [P].** With probability tending to one no bin of $K_q$ that meets $[\zeta,1-\zeta]$ is longer than $C\log n$, for $q=f,g$ and price $0$. A split at the middle has $|\Delta_f+\Delta_e|\ge cl$ in natural units: for a bin inside $[\frac\zeta2,1-\frac\zeta2]$ because the slope error is small, otherwise because the bin has macroscopic length and $\int|e'|\to0$. The noise contrast is at most $C(\log n/l)^{1/2}$ by Bernstein's inequality. Use (1) of GP. So Lemma 1 applies to the global fits with $I_0$ of length $2(\log n)^2$.

*Consequence.* Between two common knots all these fits for one $q$ solve the same finite problem. So they agree there, whatever is outside.

## 4. Lemma 2: moments of the count in a window

**Lemma 2 [P, given quoted steps].** Let $M_0,b$ be fixed and $\lambda^{4/5}\log\lambda=o(T)$. For an interval $I$ of natural length $S$, $1\le S\le T$, with $P(I)\le\frac12$, there is $\mathcal K$ with $\mathbb E\mathcal K^r\le C_r$ for all $r$, such that $\#(K\cap I)\le\mathcal K\,S\,w^{-1/2}$ for all minimizers $K$, global or constrained to have given knots at the ends of $I$, for all targets with $|q'|\le M_0$ and all prices $\beta p$, $|\beta|\le b$. The same holds for the Gaussian lattice.

*Proof.* This is GP, section 4.1, with equal cells. *Energy:* step 1 there gives a curve $u^*$ with $u^*=Z$ at the knots and energy at most $C\sum(1+O_B^2)$, plus short runs. It compares with one bin between knots of $K$, so it holds for constrained and global fits. A price changes a comparison on a unit block by at most $Cb\lambda p\to0$. *Visited cells:* take dyadic cells of natural length $\ell_Y=c_0Yw$, $Y=2^k$. GL, Lemma 2 with $S=[0,1]$, and the leaf sum with fourth powers, give at most $\mathcal K S\{(Yw)^{-1/2}Y^{1/8}+(\log\lambda)^2\}$ visited cells. (For the Gaussian lattice let $\varepsilon\to0$ in GL, Lemma 2: move the curve at one contact in every second visited cell by the distance of the two paths, which costs energy $o(1)$.)
*Adjacent bins.* Let $s_1,s_2$ be the chord slopes of $Z$ on adjacent bins, $l=l_1+l_2$. Merging does not pay, so
$$\frac{l_1l_2}l(s_2-s_1)^2\le C\,l\,l_1l_2+Cbp,\qquad\text{hence}\quad|s_2-s_1|\le C\Bigl\{l+\Bigl(\frac{pl}{l_1l_2}\Bigr)^{1/2}\Bigr\}.\tag{4.1}$$
*Transition weights.* Given the first bin, the height at the end of the second lies in an interval of length $2l_2|s_2-s_1|_{\max}$. Its lattice has step $1/T$ and its standard deviation is of order $\sqrt{l_2}$. **For $\beta<0$ the plain sum over $l_2$ is not bounded if $l_1$ is tiny.** Use the weight $\phi(l)=l^{-1/2}$. The sum over $l_2\le\ell$, $l_1\le\ell$, of the transition probability times $\phi(l_2)$ is at most
$$C\lambda\Bigl\{\ell^2+w^{3/2}l_1^{-1/2}\ell\Bigr\}+\frac{C\lambda}T(1+\log(\lambda\ell))\ \le\ C\Bigl\{\lambda\ell^{5/2}+\lambda w^{3/2}\ell+\frac\lambda T\sqrt\ell(1+\log(\lambda\ell))\Bigr\}\phi(l_1).$$
With $\ell=\ell_Y$ this is $C\{c_0^{5/2}Y^{5/2}+c_0Y+o(1)Y\}\phi(l_1)$. So level $0$ has weight at most $\frac1{16}$ for small $c_0$, and level $k$ at most $C2^{5k/2}$. The weights $\phi$ cost a factor $(\lambda S)^{1/2}$ once. As in GL (8), the mean number of admissible chains in $I$ with $m$ bins and sum of levels at most $s$ is at most $(\lambda S)^Ce^{Cs-2m}$. The sum of levels is at most $C\mathcal KSw^{-1/2}$. So the count exceeds $Cx\,Sw^{-1/2}$ with probability at most $\Pr(\mathcal K>x)+(\lambda S)^Ce^{-cxS\lambda^{1/5}}$. $\square$

**Corollary 3 (windows) [P].** Let $W_j$ be windows of natural length $2R$ that tile $[\zeta,1-\zeta]$. Let $N_j(q)$ be the largest number of knots in $W_j$ of the problem for $q$ **constrained** to have knots at the ends of $W_j$. Then
$$\Bigl|m_q-\sum_jN_j(q)\Bigr|\le\Bigl(\frac{C}{R}+C\zeta\Bigr)J\,\mathcal K',\qquad\mathbb E\mathcal K'\le C,$$
on an event with probability tending to one, for $q=f,g$. The same with the smallest number. And $\mathbb E\#(K_{\theta,\beta}\cap W)=2R\lambda\,\psi(\theta,\beta)$ agrees with the mean of the constrained count in a window up to $Cw^{-1/2}$, for $\theta\asymp\lambda^{-3}$ and natural length $2R$.
*Proof.* The two fits agree between the first and the last common knot in $W_j$. The unit cell at distance $d$ from an end lies outside with probability at most $Ce^{-c\sqrt d}$. By Lemma 2 and Cauchy and Schwarz it then adds at most $Cw^{-1/2}e^{-c\sqrt d/2}$ in mean. Sum over $d$ and over the $CT/R$ windows. The ends $[0,\zeta]$, $[1-\zeta,1]$ are covered by Lemma 2 with $S=\zeta T$. All cells are occupied with probability tending to one. $\square$

For $g_b$: $|g_b'|\le M_0$ everywhere and $\sup_{[\zeta/2,1-\zeta/2]}|g_b'-f'|\to0$, with probability tending to one, since $nb^3\gg\log n$. Near the ends $g_b'$ is wrong by $O(1)$, and this is why Lemma 2 allows any bounded slope.

## 5. Lemma 4: the pilot does not see the window

Let $x_j$ be the middle of $W_j$ and $S_j=g'(x_j)$. Let $\Pi_j$ be the sample inside $W_j$.

**Lemma 4 [P].** For $g=g_b$ and fixed $R$, uniformly over pairs with $|x_j-x_k|\ge\zeta$, the joint law of $(\Pi_j,\Pi_k,S_j,S_k)$ is within $o(1)$ in total variation of the law with $(\Pi_j,\Pi_k)$ replaced by independent Poisson samples that are independent of $(S_j,S_k)$. This holds after the kernel is cut off smoothly at distance $\frac\zeta4$, which changes $g'$ by $O(e^{-cb^{-2}})=O(n^{-10})$.

*Proof.* The windows have mass $O(R/T)$, so the inside is Poisson up to $O(R/T)$ in total variation. After the cut $S_j$ is a sum over points near $x_j$ only. Write $S_j=\frac1{nb^2}\sum_iV_i$, $V_i=\varphi'(\frac{x_j-X_i}b)$ up to sign.

*Smoothness.* Points in $(x_j+\frac b4,x_j+\frac b2)$ have $V$ with a density bounded below on an interval. So the law of such a $V$ is a mixture that contains a uniform law with weight $c$. The number of these points that carry the uniform part is at least $cnb$ with probability $1-e^{-cnb}$. A sum of $M$ independent uniform variables has a unimodal density bounded by $CM^{-1/2}$, so a shift by $a$ changes its law by at most $Ca M^{-1/2}$ in total variation. Hence, given all other points, a shift of $S_j$ by $a$ changes its law by at most $Ca\,nb^2(nb)^{-1/2}=Ca(nb^3)^{1/2}$.

*The shift.* Compare two outcomes of the inside. The inside part of $S_j$ is $\frac1{nb^2}\sum_{X_i\in W_j}\varphi'(\frac{x_j-X_i}b)$, with $|\varphi'|\le\frac{CR}{Tb}$ there and about $T^2R$ terms. Its standard deviation is at most $CR^{3/2}/(nb^3)$. If the numbers inside are $k$ and $k'$, use the same $n-\max(k,k')$ points outside in both cases, and $|k-k'|=O_P(T\sqrt R)$ extra points. An extra point is near $x_j$ with probability $O(b)$, so they shift $S_j$ by $O_P(T\sqrt R\,b/(nb^2))$. Given the extra points and the inside the common points are iid. So the total variation distance is at most
$$C\bigl\{R^{3/2}(nb^3)^{-1/2}+(Rb/T)^{1/2}\bigr\}+e^{-cnb}\to0 .$$
For two windows the smoothing points near $x_j$ and near $x_k$ are disjoint sets, and each enters only one of $S_j,S_k$. $\square$

*On the count in the plan.* The plan gives a change of at most $\lambda^{-3/2}$ in all cost differences when mass $\sqrt{n/G}$ moves between neighbouring cells. In natural units that move changes the slope by about $\lambda^{-3/2}(nb^3)^{-1}$ at distance below $Tb$, so on one natural unit the count is right for $nb^3\ge1$. **But resampling a whole window changes the slope by $R^{3/2}/(nb^3)$ and costs on it by up to $R^{C}/(nb^3)$, which exceeds the unit $\lambda^{-6/5}$ if $nb^3\ll\lambda^{6/5}$.** A pathwise comparison then fails. Lemma 4 is about laws and needs only $nb^3\to\infty$.

## 6. Proofs of the theorems

Fix $R$, $\zeta$, a window $W=W_j$, $\sigma=f'(x_j)$, $f_0=f(x_j)$. Four problems on $W$, all with knots at both ends:

* **A:** the sample, target $g$. **B:** the Gaussian path $\tilde Y$ below, target linear with slope $s=S_j$, price $\beta p$. **C:** the Gaussian lattice with variance $f_0$ and slope $s$, same price. **D:** as C with slope $\sigma$.

**Step 1 (A to B: a small error of cost).** Put $\bar g(x)=f_0+s(x-x_j)$. Constants in the target are irrelevant. Then $|g-\bar g-c|\le CR\omega/T$ on $W$ for some constant $c$. In problem A with $\bar g$ in place of $g$ the noise path is $Y=T^2\{P_n-\int\bar g\}$. By the strong approximation of a Poisson process by a Brownian motion (Komlós, Major, Tusnády) there is a Gaussian path $\tilde Y$ with the same mean and variance function, and
$$\sup_W|Y-\tilde Y|\le\rho:=C_R\frac{\log n}T\quad\text{with probability}\to1.$$
Take both paths to agree at the ends of $W$, at the cost of a linear term, which telescopes. Let $\delta_i$ be the difference at the $i$-th knot. The noise of a chain changes by
$$\sum_i\Bigl\{2s_i(\delta_i-\delta_{i-1})+\frac{(\delta_i-\delta_{i-1})^2}{l_i}\Bigr\},\quad\text{at most}\quad2\rho\sum_i|s_{i+1}-s_i|+4\rho^2\lambda\,\#\text{bins}.$$
For a minimizer of A or B with $|\beta|\le b$ use (4.1) and Lemma 2. The slope sum is at most $C\{R+\#\text{bins}\cdot(p\lambda)^{1/2}\}$, where the second term is absent at price $0$. The passage from $g$ to $\bar g$ costs at most $2(n\int(H-\bar g-c')^2)^{1/2}(n\int(g-\bar g-c)^2)^{1/2}$ up to a constant common to all chains. So for these chains $|{\rm cost}_A-{\rm cost}_B|\le\varepsilon$ up to a common constant, with
$$\varepsilon=C_R\mathcal K\Bigl\{\omega+\frac{\log n}T\bigl(1+\lambda^{1/10}\mathbf 1_{\beta\ne0}\bigr)+\lambda^{6/5}\frac{(\log n)^2}{T^2}\Bigr\}.\tag{6.1}$$

**Step 2 (B to C: laws).** Given $s$, $\tilde Y$ has independent Gaussian increments on $2R\lambda$ cells. Compared with C the variances differ by a factor $1+O(R/T)$ and the drift is $T\int(f-\bar g)$, with derivative at most $C(|s-\sigma|R+R^2/T)$ in natural units. So the total variation distance is at most
$$C\frac RT(R\lambda)^{1/2}+CR^{3/2}\Bigl(|s-\sigma|+\frac RT\Bigr)\to0 .$$

**Step 3 (a price absorbs $\varepsilon$).** Let $N_A$ be a count of A at price $0$, and $N_B^{\beta}$ a count of B at price $\beta p$. For $0<h\le b$
$$N_B^{h}-\frac{2\varepsilon}{hp}\le N_A\le N_B^{-h}+\frac{2\varepsilon}{hp}.\tag{6.2}$$
Indeed ${\rm cost}_B(K_A)-hpN_A\ge{\rm cost}_B(K_B^{-h})-hpN_B^{-h}$ and ${\rm cost}_A(K_A)\le{\rm cost}_A(K_B^{-h})$. Add them, with two errors $\varepsilon$. The other side is the same.
After multiplication by $w^{1/2}$ the error is $\frac{2\lambda\varepsilon}h$. **It tends to zero in probability exactly under (2.1) and $\lambda\omega\to0$.**

**Step 4 (proof of Theorem 1).** C with price $\beta p$ is the lattice problem with
$$\theta_s=\frac{s^2}{\lambda^3f_0},\qquad\beta_s=\beta f_0^{-3/5}|s|^{-4/5}.$$
By Corollary 3 the mean of $w^{1/2}N_C^{-h}$ is $2R\lambda^{4/5}\psi(\theta_s,-h_s)+O(1)$. Since $\lambda^{4/5}\theta_s^{4/15}=(s^2/f_0)^{4/15}$ and $s-\sigma\to0$, (H) gives the limit $2R\,(\sigma^2/f_0)^{4/15}\nu_*(-h_s)$, uniformly in $j$, up to $O(1)$. ($\psi$ is monotone in $\beta$, so pointwise convergence to a limit continuous at $0$ is enough: bound $\nu_*(-h_s)$ by values at two fixed points.)
Put $U_j=w^{1/2}N_B^{-h}/(2R)$ for window $j$. By Lemma 2 it has bounded second and fourth moments. By Lemma 4 and step 2 the pairs $(U_j,U_k)$, $|x_j-x_k|\ge\zeta$, are within $o(1)$ in total variation of independent variables, given $(S_j,S_k)$, whose conditional means tend to deterministic limits, up to $O(1/R)$. So the average of $U_j$ over the $T(1-2\zeta)/2R$ windows has variance at most $C\zeta+C/R+o(1)$. With (6.2) and Corollary 3
$$\limsup\frac{m_g}J\le\int(f'^2/f)^{4/15}\nu_*(-h_x)\,dx+C(\zeta+R^{-1/2})$$
up to a probability that is small with $\zeta$ and $1/R$. The lower bound is the same with $+h$. Let $n\to\infty$, then $R\to\infty$, $\zeta\to0$, $h\to0$. The case $g=f$ has $S_j=\sigma$.
Under (H′) replace the limits by $q_n(x)=\lambda^{4/5}\psi(\theta_\sigma(x))$, bounded above and below by GL, Theorem 0. By (i) the prices $\pm h$ change it by little, by (ii) so does $s$ in place of $\sigma$. Both counts are $J\int q_n(1+o(1))$. $\square$

**Step 5 (near ties in B at price $0$).** *Let $\varepsilon_0\le1$ be deterministic. On $\varepsilon\le\varepsilon_0$, for $A_1\ge1$,*
$$|N_A-N_B|\le\mathcal N+\frac{C R\lambda^{1/5}}{A_1},\qquad\mathbb E\,\mathcal N\le C_RA_1^{5/2}\lambda^3\varepsilon_0^{1/2}.$$
Let $p_0\in K_A\triangle K_B$. The knots with a neighbouring bin longer than $\ell'=A_1\lambda^{-1/5}$ in their own fit number at most $CR/\ell'$ in each fit. Let the two bins at $p_0$ be shorter. Let $V$ be the least cost in B of a chain through $p_0$ whose two bins there are at most $\ell'$ long, and $V^\neg$ that of a chain without $p_0$. If $p_0\in K_A$, then $V^\neg={\rm cost}_B(K_B)\le V\le{\rm cost}_B(K_A)\le{\rm cost}_B(K_B)+2\varepsilon$. If $p_0\in K_B$, then $V={\rm cost}_B(K_B)\le V^\neg\le{\rm cost}_B(K_A)\le V+2\varepsilon$. So $|V-V^\neg|\le2\varepsilon_0$.
Condition on all values of $\tilde Y$ at grid points except $z=\tilde Y(p_0)$. Then $V^\neg$ is fixed, $z$ is normal with density at most $C\lambda^{1/2}$, and $V$ is the least of at most $(\lambda\ell')^2$ parabolas in $z$, one for each pair of neighbours, with leading coefficient $\frac1{l_1}+\frac1{l_2}$. Each is within $2\varepsilon_0$ of $V^\neg$ on a set of length at most $C(\varepsilon_0\ell')^{1/2}$. There are $2R\lambda$ points $p_0$. The mean number of such $p_0$ is at most $CR\lambda\cdot(\lambda\ell')^2\cdot\lambda^{1/2}(\varepsilon_0\ell')^{1/2}$. Insert $\ell'$. $\square$

**Step 6 (proof of Theorem 2).** At price $0$, C with slope $s$ is C with slope $\sigma$ and the path multiplied by $|\sigma/s|$. This changes the law by at most $C|s/\sigma-1|(R\lambda)^{1/2}\to0$ in total variation. So **C and D have the same law up to $o(1)$**, and $\mathbb E[w^{1/2}N_C\mid S_j=s]=\mathbb E\,w^{1/2}N_D+o(1)$ by Lemma 2. In step 5 $w^{1/2}\mathcal N$ has mean at most $C_RA_1^{5/2}\lambda^{14/5}\varepsilon_0^{1/2}$. This tends to zero with $\varepsilon_0=k_0C_R\{\omega_n+\log n/T+\dots\}$ for each $k_0$, where $\omega_n$ is a deterministic bound of $\omega$ with probability tending to one and $\lambda^{28/5}\omega_n\to0$. The third term of (6.1) is smaller. Let $A_1\to\infty$ and $k_0\to\infty$ after $n$.
So $w^{1/2}N_j(g)$ and $w^{1/2}N_j(f)$ have the same mean up to $o(1)$, for each $R$. The variance of the averages tends to zero as in step 4. With Corollary 3, $m_g-m_f=o_P(J)$. By GL, Theorem 2(a), $m_f\ge cJ$ with probability tending to one. $\square$

## 7. Weaker conditions, and what fails

* **$f\in C^{1,\alpha}$ [P].** Only $\omega$ and the drift change. $\omega$ contains $CT^{-\alpha}$. So Theorem 1 holds if also $\lambda T^{-\alpha}\to0$, and Theorem 2 if $\lambda^{28/5}T^{-\alpha}\to0$. For $f\in C^1$ only, neither is proved for all $\lambda$. *What is missing:* the count of a window does not change much if the slope of the target varies by $o(1)$ inside it. This changes the cost by $o(1)$, not by $o(1/\lambda)$, and there is no change of measure for it.
* **Zeros of $f'$ [sketch].** If $f'\ne0$ almost everywhere, cover $\{|f'|\le c\}$ by finitely many intervals of small total length. Lemma 2 bounds the counts there. In the rest long bins must be excluded near the zeros, as in LT, Lemma 1. I have not written this out.
* **Condition (S) alone: open.** The slope of a general pilot may depend on the inside of a window in any way. Theorem 1 of RO covers this for small errors, through near ties. With Lemma 1 its windows can be taken of length $(\log n)^3$ instead of a power of $\lambda$. This should make its constants explicit. Not done.
* **$n^{7/11}\le G\ll n^{3/4}$: open.** The gap is:
> **Lemma X (missing).** For minimizers in a window at small prices of both signs, $\sum_i|s_{i+1}-s_i|=O_P(\lambda^{-1/5})$ and $\sum_i\min(l_i,1)^{-1}=O_P(\lambda^{3/5})$.

  These are the orders if slopes change by $w$ at a knot and bins have length $w$ [H]. Without logarithms $\lambda\varepsilon$ is then $\lambda^{4/5}/T+\lambda^{8/5}/T^2$, which is small exactly for $G\ll n^{3/4}$. With $\rho\asymp\log n/T$ one loses $\log n$. I can prove the bounds $R$ and $\lambda^{6/5}$ only.
* **The paper's grid without (H): open.** $\lambda=n^{1/12}$ would need an exponent below $4$ in place of $\frac{28}5$ in Theorem 2. The loss is in the union over $(\lambda\ell')^2$ pairs in step 5, of which only a few are plausible. With (H′) the paper's grid and $b\asymp n^{-1/5}$ are covered.

## 8. How (H) relates to the Poisson limit problem

This section is for the work on the limit problem. RO, section 2, has the problem: points $(\ell,z)$, clock $\tau$, cost $\frac{(\Delta t)^3}{12}+\frac{(\Delta z)^2}{\Delta t}+\beta$. $\nu(\beta)$ is its number of knots per unit of $\ell$.

**Uniformity over all boundary data is false [P].** *Let the chain start and end at any height $|z|\le A$ at no cost, on $0<\ell<L$ with $L$ fixed, price $0$. Then the number of knots of the optimal chain tends to infinity almost surely as $A\to\infty$.*
*Proof.* Fix $\tau$. Let $b_M$ be the least $\sum(\Delta t)^3/12$ over partitions of $[0,\tau_L]$ into at most $M$ bins with ends in the closed range of $\tau$. It is attained. Some bin of an optimal partition contains a point of the range in its interior, because $\tau$ has infinitely many jumps. So $b_{M+1}<b_M$. As $A\to\infty$ there are chains with $M$ knots whose times are as close as we like to those of an optimal partition for $b_{M+1}$, and whose heights are as close to each other as we like. Their cost is below $b_M$ for large $A$. A chain with fewer than $M$ knots costs at least $b_M$. $\square$
So a hypothesis on boxes must restrict the data. The form that would do is

> **(H-box)** Let $\mathcal D_k(r)$ be the pairs $(A,B)$ of boundary functions for which every chain within $k\,r$ of the least cost crosses the box $0<\ell<r$ in one strip of height $k\,r^{3/2}$, chosen by $(A,B)$. For every $k$: $\ \sup_{|\beta|\le b}\sup_{(A,B)\in\mathcal D_k(r)}|\frac1r\mathbb EN_r(\beta;A,B)-\nu(\beta)|\to0$ as $r\to\infty$, and $\nu$ is continuous at $0$.

together with

> **Lemma T (missing, tightness).** For every $\epsilon>0$ there is $k$ such that for all $r\ge r_0$ and all small $\theta$ the following holds for $K_{\theta,\beta}$, $|\beta|\le b$: among the boxes of natural length $r^2w$ that $K_{\theta,\beta}$ visits, weighted by their number of knots, at most a share $\epsilon$ has outside data that are not in $\mathcal D_k(r)$.

*(H-box) and Lemma T should give (H) with $c_*=\kappa\,\nu(0)$* **[H]**, where $\kappa$ is the constant of MC. The total local time is no problem: MC, Corollary 4, compares the tube time at any small width with that at a fixed width, uniformly over all curves of bounded energy, also curves chosen from the data. So the local time per natural unit tends to $\kappa$ for every fit, and no continuity of $u\mapsto L^0(Z-u)$ on energy balls is needed. The factor is $\kappa\lambda^{1/5}$ units of $\ell$ per natural unit. The passage from (H-box) and Lemma T is not written: it also needs that the strip is chosen by the outside while the hitting of the strip depends on the inside.
**It is better to prove (H) for the lattice directly, if the regeneration argument allows it.** All scales from $w$ to natural length one are then in one stationary model, and Lemma 1 stops the recursion at the top.

**Numbers [N].** [Programs](../../sim/ratio_one/run_lattice.sh), [output](../../sim/ratio_one/results_lattice.txt). $u=\theta^{1/3}=1/\lambda$, price $0$ and $\pm\beta$. "Jump" is $\{\psi(\theta,-\beta)-\psi(\theta,\beta)\}/\psi(\theta,0)$, standard error in brackets.

| $u$ | jump, $\beta=0.05$ | $0.1$ | $0.2$ | $0.4$ | first common knot: median | 90% |
|---|---|---|---|---|---|---|
| 0.1 | 0.077 (0.001) | 0.140 (0.001) | 0.250 (0.002) | 0.423 (0.002) | 3.0 | 5.6 |
| 0.03 | 0.075 (0.001) | 0.134 (0.001) | 0.234 (0.002) | 0.392 (0.003) | 3.7 | 6.5 |
| 0.01 | 0.068 (0.001) | 0.122 (0.002) | 0.207 (0.003) | 0.352 (0.004) | 4.1 | 7.2 |
| 0.003 | 0.057 (0.003) | 0.103 (0.004) | 0.185 (0.007) | 0.309 (0.009) | 4.8 | 7.7 |
| limit problem, RO, $L=256$ | 0.064 | 0.109 | 0.182 | 0.293 | | |

* The lattice jumps are close to those of the limit problem and do not grow as $u\to0$. This supports (H′)(i).
* *Common knots.* Two fits to the same noise after different first units share an exact knot after 3 to 5 natural units. The distance grows slowly, by about half a unit when $u$ falls by a factor three. Lemma 1 says that it is tight, but its $p_0$ is tiny (MC uses $y_0=10^{-5}$). So the growth would stop only far beyond these sizes. **The table does not confirm the boundedness.**
* *The constant.* The fraction of time with $|X|\le a$, over $2a$, is $0.62$ (0.01) at $a=0.1$ for $u=0.0003$. So $\kappa$ is about $0.6$ from this side, as in [local-model.md](../local-model.md), section 6. With $\nu(0)\approx1.41$ the formula $c_*=\kappa\nu(0)$ gives about $0.85$, or $0.73$ with $\kappa=0.52$. The lattice counts are $0.948$, $0.950$, $0.931$, $0.934$ at $u=0.01$, $0.003$, $0.001$, $0.0003$. **So the value $c_*\approx0.95$ of [fine-grid-counts.md](../fine-grid-counts.md) may be too high**, with a slow decline still to come. At $u=0.0003$ a natural unit has only about three units of $\ell$, so this is no contradiction. If the counts settle above $0.9$, then the heuristic formula or $\kappa$ or $\nu(0)$ is wrong. This should be checked.

## 9. Weakest points

1. **Lemma 1, item 1.** The estimate near the tip, uniform in $\lambda$, and the claim in item 4 that every error is proportional to $|c_1-t^*|+|c_2-t^*|$. Everything rests on exact common knots.
2. **Lemma 2.** It relies on GP, section 4.1, step 1 (short runs), and extends GL (7), (8) to negative prices by the weight $l^{-1/2}$.
3. **Lemma 4.** The coupling of the points outside for different numbers inside.
4. **Step 1 of section 6.** The coupling is used on windows of fixed $R$. The slope $S_j$ and the inside are first made independent, then the inside is coupled.

## 10. Status table

| Step | Status |
|---|---|
| Sample to lattice problem, $G\le n^{7/11-\epsilon}$, $f\in C^{1,1}$, $\inf f,\inf\lvert f'\rvert>0$ | proved, sections 3 to 6 |
| Kernel pilot from the same sample, deterministic $b$ or tight on a dyadic menu | proved, Lemma 4 |
| $m_g/m_f\to1$ and the constant, given (H) | proved, Theorem 1 |
| $m_g/m_f\to1$ without hypothesis, $G\le n^{11/28-\epsilon}$, slope error $\ll(T/G)^{1/2}$ | proved, Theorem 2 |
| (H), (H′) | **open** |
| (H) from the Poisson limit problem | open: (H-box) and Lemma T, and the passage |
| $n^{7/11}\le G\ll n^{3/4}$ | open: Lemma X |
| Pilots with (S) alone, $f\in H^1$ | open |
