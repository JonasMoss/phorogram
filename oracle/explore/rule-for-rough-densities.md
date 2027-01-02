# Our rule for rough densities

*Written by an AI agent. No human has read this. A second AI agent checked every step of the proofs in sections 2 to 5 and the three cited Lean statements, and found no gap after small repairs ([review](../reviews/rule-for-rough-densities.md)). The main results are now also in **Lean**: Lemma 1, Theorem 2 and the limit after the data in Theorem 1 ([section 7](#7-what-lean-proves)). The rest is **Paper** (written proof). For earlier work see [which densities](which-densities.md#earlier-work). Nothing is claimed to be new.*

**Question.** Does the [rule for bounded variation](../notes/bounded-variation.md) have the oracle's limit $CJ$ for every density with $V_p<\infty$ for some $p>\frac23$ ([definition](which-densities.md#one-family))?

**Answer.** Yes, for bounded densities on $[0,1]$.

* **$p>\frac23$:** the first estimate is good enough, and the best bins after the data have the limit $CJ$. So the rule has it, too.
* **$p=\frac23$ with condition (A):** the best bins have their limits, both before and after the data. But *no* rule from the data has the limit for all these densities.
* So the best bins and the rules really have different classes. The border for rules lies inside $p=\frac23$, see [section 1](#1-results).

## 1. Results

$f$ is a density on $[0,1]$ with $0\le f\le M$. For an interval $I$ let $b_I^2=\int_I(f-\bar f_I)^2$. For $0<\eta\le1$ let
$$\alpha(\eta)=\sup\Bigl\{\sum_Ib_I^{2/3}:\ I\text{ disjoint},\ \sum_I|I|\le\eta\Bigr\},\qquad V=\alpha(1).$$
For $\eta>1$ put $\alpha(\eta)=V$. There are three conditions, and each implies the next one.

* $V_p<\infty$ for some $p>\frac23$.
* (D) $V<\infty$ and $\sum_{i\ge0}\alpha(2^{-i})<\infty$.
* (A) $V<\infty$ and $\alpha(\eta)\to0$ as $\eta\to0$.

The first implies the second, since Hölder gives $\alpha(\eta)\le V_p^{2/(3p)}\eta^{1-2/(3p)}$.

**The derivative.** $D(x)$ is the slope of $f$ at $x$ in the mean-square sense:
$$r^{-3}\int_{|y-x|<r}\bigl(f(y)-f(x)-D(x)(y-x)\bigr)^2dy\to0\qquad(r\to0).\tag{1}$$
If $V<\infty$, it exists at almost every $x$ (section 2). Where $f'(x)$ exists, $D(x)=f'(x)$. Let $J=\int_0^1(f|D|)^{2/3}$.

$L_*$ is the smallest loss of a histogram on a finite partition of $[0,1)$, chosen after the data. $C$ is the oracle's constant (`sharpC`), and $c_0=6^{2/3}/4\approx0.8255$.

> **Theorem 1 (best bins)** (after the data **Lean**, [`bestBins`](../lean/RoughRisk/Final.lean); the rest **Paper**)**.** Let (A) hold. Then $J\le12^{1/3}M^{2/3}V<\infty$, and
>
> * after the data: $n^{2/3}\,\mathbb EL_*\to C\,J$,
> * before the data: $n^{2/3}\inf_\pi\mathbb EL_\pi\to c_0\,J$, where $L_\pi$ is the loss on the fixed partition $\pi$.
>
> The lower bounds need no condition on $V$: if $f$ is bounded and (1) holds on a measurable set $S$, then both lower limits are at least the constant times $\int_S(f|D|)^{2/3}$.

> **Theorem 2 (the rule)** (**Lean**, [`roughRule`](../lean/RoughRisk/Final.lean), for $V_p$ [`rough_rule`](../lean/RoughRisk/Final.lean))**.** Let (D) hold, for example $V_p<\infty$ with $p>\frac23$. Let $q$ be the first estimate of the [rule](../notes/bounded-variation.md#2-the-rule), and $\widehat H$ the rule for $[0,1]$. Then
> $$n^{2/3}\,\mathbb E\int(q-f)^2\to0\qquad\text{and}\qquad n^{2/3}\,\mathbb EL(\widehat H)\to C\,J.$$

> **Theorem 3 (no rule at the border)** (**Lean**, [`rule_fails`](../lean/Survey/RuleFails.lean), for histogram rules [`histogram_rule_fails`](../lean/Survey/RuleFails.lean))**.** For every sequence of measurable estimates $q_n$ from $n$ observations, with values in $L^2[0,1]$, there is a density $f$ with $\frac12\le f\le\frac32$, condition (A) and $J=0$, such that
> $$\limsup_n\,n^{2/3}\,\mathbb E\int(q_n-f)^2=\infty.$$

For the density in Theorem 3 the best bins after the data have $n^{2/3}\,\mathbb EL_*\to0$, by Theorem 1 (also in Lean). A histogram rule is an estimate, so every histogram rule fails for some $f$ with (A).

**Where the border is** (**Paper**). Theorem 3 can be made to work with $\alpha(\eta)$ just above $(\log\frac1\eta)^{-2/3}$. Condition (D) needs about $(\log\frac1\eta)^{-1}$. In between we do not know.

## 2. A slope almost everywhere

> **Lemma 1** (**Lean** under (A), [`slopeExists`](../lean/RoughRisk/Slope/Exists.lean))**.** If $V<\infty$, then (1) holds at almost every $x$ for some $D(x)$.

This is a case of known theorems (Calderón and Zygmund; [Brudnyi 2015](https://arxiv.org/abs/1511.03971), p. 3). In one dimension there is a short proof.

*Step 1: a large good set.* Let $F_K$ be the set of $x\in[0,1]$ such that $b_I^2\le K^2|I|^3$ for all closed $I\ni x$ in $[0,1]$ with $|I|\le\frac1K$. It is closed, since $b_I$ is continuous in the ends of $I$. Each $x\notin F_K$ lies in some $I$ with $b_I^{2/3}>K^{2/3}|I|$. By Vitali's covering lemma there are disjoint ones among them with $|F_K^c|\le5\sum|I|\le5K^{-2/3}V$. So $|F_K^c|\to0$.

*Step 2: $f$ is Lipschitz on it.* Let $x\in F_K$ be a Lebesgue point of $f$, and $x\in I$ with $|I|=r\le\frac1K$. Halve $I$ again and again and keep the half with $x$. The mean of $f$ changes by at most $\sqrt2K|I_i|$ when $I_i$ is halved, since $|\bar f_{I_{i+1}}-\bar f_{I_i}|\le|I_{i+1}|^{-1/2}b_{I_i}$. So
$$|f(x)-\bar f_I|\le3Kr,\qquad\int_I(f-f(x))^2\le10K^2r^3.\tag{2}$$
For two such points $x,y$ with $|x-y|\le\frac1K$ this gives $|f(x)-f(y)|\le6K|x-y|$. As $f$ is bounded, $f$ is Lipschitz on the set $E'$ of these points. Let $F$ be the closure of $E'$. Then $F\subset F_K$ and $|F|=|F_K|$. Let $g=f$ on $E'$, extended to $F$ by continuity, linear on the gaps of $F$ and constant outside. So $g$ is Lipschitz on $[0,1]$, and $h=f-g$ is $0$ almost everywhere on $F$.

*Step 3: the gaps.* Let $G$ be a gap of $F$ with $|G|\le\frac1{2K}$. By (2) at points of $E'$ near one end of $G$, $\int_Gh^2\le C_K|G|^3$. Let $x\in(0,1)$ be a density point of $F$. For small $r$ every gap that meets $(x-r,x+r)$ lies in $(x-2r,x+2r)$, since otherwise a stretch of length $r$ would be missing there. So these gaps have total length $o(r)$, and
$$\int_{|y-x|<r}h^2\le C_K\sum_G|G|^3\le C_K\Bigl(\sum_G|G|\Bigr)^3=o(r^3).$$
At almost every $x$ also $g$ is differentiable. There (1) holds with $D=g'$. Let $K\to\infty$. $\square$

$D$ is measurable, as it is $g'$ on $F_K$. By (1), $b_I^2/|I|^3\to D(x)^2/12$ for $I\ni x$, $|I|\to0$. For $N$ equal bins $V\ge\int_0^1Nb_{I(x)}^{2/3}dx$. Fatou's lemma gives $\int|D|^{2/3}\le12^{1/3}V$, which is the bound for $J$ in Theorem 1.

## 3. The first estimate

Lean has the oracle inequality for one interval (`piece_risk`, [Height](../lean/JumpRisk/LineTree/Height.lean)). On $(0,1]$, with $m=\lfloor n/3\rfloor$ and $s=\lfloor\log_2m\rfloor+1$, it says: *if some lines on a dyadic tree with $|T|$ pieces and depth at most $m$ have squared error $e$, then*
$$\mathbb E\int_0^1(q-f)^2\le800\Bigl\{e+(|T|+s)\frac Mm\Bigr\}.$$
It needs only that $f$ is measurable with $0\le f\le M\le2^s$. There is no logarithm at $|T|$. The height $M$ need not be known, and $M\le2^s$ holds for large $n$. The other unit intervals have no observations, so $q=0$ there.

> **Lemma 2.** Let (D) hold. For $\lambda\to0$ there are dyadic trees $T_\lambda$ with $|T_\lambda|=o(\lambda^{-1/3})$, squared error at most $\lambda|T_\lambda|$, and depth at most $\log_2(M^2/\lambda)+1$.

With $\lambda=\frac1m$ this gives $e=o(m^{-2/3})$, $|T|=o(m^{1/3})$, and the depth is below $m$ for large $m$. As $s=o(m^{1/3})$, the first claim of Theorem 2 follows.

*Proof.* Let $E_1(I)^2$ be the squared error of the best line on $I$. So $E_1(I)\le b_I$. Halve $I$ as long as $E_1(I)^2>\lambda$. Since $E_1(I)^2\le M^2|I|$, this stops at the depth claimed. Each piece has error at most $\lambda$. Let $N_j$ be the number of intervals of length $2^{-j}$ that are halved. Then $|T|=1+\sum_jN_j$. Fix $\delta\in(0,1)$.

* *Long intervals, $2^j\le\delta\lambda^{-1/3}$.* $N_j\le2^j$, so together at most $2\delta\lambda^{-1/3}$.
* *Short intervals, $2^j\ge\lambda^{-1/3}/\delta$.* The $N_j$ intervals are disjoint with $b_I^{2/3}>\lambda^{1/3}$. So $N_j\le V\lambda^{-1/3}$, and their total length is at most $V\lambda^{-1/3}2^{-j}$. Use the definition of $\alpha$ once more: $N_j\le\lambda^{-1/3}\alpha(V\lambda^{-1/3}2^{-j})$. The sum over these $j$ is at most $\lambda^{-1/3}\sum_{i\ge0}\alpha(V\delta2^{-i})$. By (D) the last sum goes to $0$ with $\delta$.
* *In between.* There are at most $2\log_2\frac1\delta+1$ such $j$, for every $\lambda$. If $I$ is halved, then $E_1(I)^2>\lambda\ge\delta^3|I|^3$. By (1), $E_1(I)^2/|I|^3\to0$ for $I\ni x$, $|I|\to0$, at almost every $x$. So the union of the halved intervals at level $j$ has length $\kappa_j$ with $\kappa_j\to0$ as $j\to\infty$, for fixed $\delta$. Hence $N_j=2^j\kappa_j$, and the sum over these $j$ is $o(\lambda^{-1/3})$.

Let $\lambda\to0$ and then $\delta\to0$. $\square$

**For $V_p$** the second step reads $N_j\le V_p\lambda^{-p/2}2^{-j(3p/2-1)}$. It decays geometrically exactly if $p>\frac23$. For $p=\frac23$ each of about $\log_2\frac1\lambda$ levels can have $V\lambda^{-1/3}$ intervals. Theorem 3 shows that this loss is real.

**Proof of Theorem 2, second part.** Step 5 of the rule gives $\|\widehat H-f\|\le\|H-f\|+2\|q-f\|+(n+1)^{-1/2}$ for every fit $H$. Take the infimum over $H$, square, and take means. The mean squares of the last two terms are $o(n^{-2/3})$, and the cross term is small by Cauchy and Schwarz, since $\mathbb EL_*=O(n^{-2/3})$. So $n^{2/3}\,\mathbb EL(\widehat H)$ has the limit of $n^{2/3}\,\mathbb EL_*$, which is $CJ$ by Theorem 1. This step uses only $f\in L^2$. $\square$

**Simulation** ([code](rule-for-rough-densities.py)). The zigzag with ratio $\frac1{16}$ has $V<\infty$ but not (A). With ratio $\frac1{64}$, $V_p<\infty$ for $p\le\frac45$. The tree of Lemma 2 with $\lambda=\frac1n$ has these sizes $|T|/n^{1/3}$.

| Ratio | $n=10^3$ | $10^4$ | $10^5$ | $10^6$ | $10^7$ |
|:--|--:|--:|--:|--:|--:|
| $\frac1{16}$ | 1.00 | 1.11 | 1.55 | 1.04 | 1.37 |
| $\frac1{64}$ | 1.00 | 1.11 | 0.86 | 0.96 | 0.67 |

The theory for $\frac1{64}$ is a decay like $n^{-1/12}$, which is slow.

## 4. The best bins

### What the proof for bounded variation used

* *Lower bound:* only that $f$ is bounded and differentiable almost everywhere. But it compares $f$ with a line point by point. Here we have (1) only.
* *Upper bound:* the same for the blocks, and the variation for blocks with a large mesh risk.

The new parts are a lower bound that works with (1), and condition (A) in place of the variation.

### Setting

Let $T\ge2$ be an integer, $N=\lceil n^{1/3}/T\rceil$, and cut $[0,1)$ into $N$ equal blocks. $B_n(x)$ is the block of $x$. So $n/N^3\to T^3$ and $Nn^{-1/3}\to\frac1T$. Let $p_I=\int_If$ and $\Gamma(I)=N_I/n-p_I$. The loss of a bin is
$$\int_I\Bigl(\frac{N_I}{n|I|}-f\Bigr)^2=b_I^2+\frac{\Gamma(I)^2}{|I|},\qquad\text{with mean}\quad b_I^2+\frac{p_I(1-p_I)}{n|I|}\le b_I^2+\frac Mn.\tag{3}$$

*The model.* $W$ is Brownian motion on $[0,1]$. For a partition $\pi$ of $[0,1]$ into pieces of length $\ell$ and $a,b\ge0$ let
$$\Psi_\pi=\sum_{\pi}\Bigl(\frac{a^2T^3\ell^3}{12}+b\,\frac{(\Delta W)^2}{\ell}\Bigr),\qquad\psi_\pi=\sum_\pi\Bigl(\frac{a^2T^3\ell^3}{12}+b\Bigr).$$
Three facts.

* (M1) If $\pi$ runs over the partitions on a mesh of equal cells, $\mathbb E\inf_\pi\Psi_\pi\ge T\,C(ab)^{2/3}$ (**Lean**, `modelRisk_ge`, [Constant](../lean/SharpRisk/Constant.lean)). It follows for the infimum over all $\pi$ with pieces of length at least $\eta$. For such $\pi$ move the knots to a fine mesh. The change in $\Psi_\pi$ goes to $0$ uniformly in $\pi$, for each path. The mesh minima are at most the cost of one piece, which is integrable.
* (M2) For the mesh of $T^2$ cells let $e_T(a,b)=\mathbb E\min_\pi\Psi_\pi$. Then $e_T(a,b)/T\to C(ab)^{2/3}$ as $T\to\infty$ (**Lean**, `modelRisk_tendsto`, same file).
* (M3) $\psi_\pi\ge T\,c_0(ab)^{2/3}$ for all $\pi$. With $u=T\ell$ a piece costs $a^2u^3/12+b=u\,(a^2u^2/12+b/u)\ge u\,c_0(ab)^{2/3}$, with equality at $u^3=6b/a^2$. For $ab>0$, bins of this length rounded up to the mesh of $T^2$ cells, and a shorter last one, give $\min_\pi\psi_\pi/T\to c_0(ab)^{2/3}$. For $a=0$ one bin is enough, and for $b=0$ take all the cells.

*Counts.* Let (1) hold at $x$, and let $z$ be the left end of $B_n(x)$. The process $G_n(t)=\sqrt{nN}\,\Gamma([z,z+t/N))$ converges in law to $\sqrt{f(x)}\,W$ on $[0,1]$. By (1), $Np_I\to f(x)\ell$ for pieces $I$ of the block with length $\ell/N$. The central limit theorem for multinomial counts gives the finite-dimensional limits. For neighbours $I,I'$ we have $n^2\,\mathbb E\Gamma(I)^2\Gamma(I')^2\le6p_Ip_{I'}$, so the fourth-order moment of the increments of $G_n$ is at most $6M^2(\ell+\ell')^2$. This gives tightness (Billingsley, *Convergence of Probability Measures*, section 13, for the version with limits from the right, which has the same suprema). As $W$ is continuous, the convergence also holds for the supremum norm.

### Lower bound

> **Lemma 3 (joining short pieces).** Let $0<\eta\le1$. Every finite partition of $[0,1)$ can be made coarser so that all pieces have length at least $\eta$ and $\sum\ell^3$ grows by at most $6\eta$.

*Proof.* Go from left to right and close a group as soon as its length is at least $\eta$. A rest shorter than $\eta$ joins the last group. So a group consists of one old piece of length $\ell$ and others with total length $u<2\eta$. Since $(\ell+u)^3-\ell^3\le3u(\ell+u)^2\le6\eta(\ell+u)$, the sum over the groups is at most $6\eta$. $\square$

Joining does not increase the noise, by Cauchy and Schwarz:
$$\frac{(\sum_i\Gamma(I_i))^2}{\sum_i|I_i|}\le\sum_i\frac{\Gamma(I_i)^2}{|I_i|},\qquad\text{and}\qquad\frac{\sum p_{I_i}}{\sum|I_i|}\le\max_i\frac{p_{I_i}}{|I_i|}\le\sum_i\frac{p_{I_i}}{|I_i|}.$$

**After the data.** Fix $x$ with (1), let $a=|D(x)|$, $b=f(x)$, and let $B=B_n(x)$. Let $\pi$ be any partition of $[0,1)$. Cut it at the ends of $B$. This gives inner bins, and at most two end pieces $P$ whose bin sticks out of $B$. The loss on $P$ is at least $b_P^2$, for any height. So the loss on $B$ is at least
$$\sum_{\text{all pieces}}b_I^2+\sum_{\text{inner}}\frac{\Gamma(I)^2}{|I|}.$$

1. *From $f$ to the line.* Let $g$ be the line in (1) and $\rho_n=N^3\int_B(f-g)^2$. So $\rho_n\to0$. For $\varepsilon>0$ we have $b_I(f)^2\ge\frac{b_I(g)^2}{1+\varepsilon}-\frac1\varepsilon\int_I(f-g)^2$. All pieces together lose at most $\rho_n/(\varepsilon N^3)$, which is $o(1/n)$.
2. *Joining.* Let $\eta=T^{-3}$. Use Lemma 3 in the block. As $b_I(g)^2=a^2|I|^3/12$, the bias of $g$ grows by at most $6\eta a^2/(12N^3)$, and $n$ times this tends to at most $\frac{a^2}2$. At most two of the new pieces contain an end piece. They touch the ends of $B$ and have length at least $\eta/N$. Their noise was not paid for. Let $Z$ be the largest $\Gamma(P)^2/|P|$ over pieces $P\subset B$ with $|P|\ge\eta/N$ at the left end, plus the same at the right end.
3. *The ends are cheap:* $n\,\mathbb EZ\le32M(\log_2\frac1\eta+1)$ if $M/N\le\frac12$. Let $N(t)$ count the observations in $[z,z+t)$, with mass $p(t)$. Then $(N(t)-np(t))/(1-p(t))$ is a martingale, and Doob's inequality gives $\mathbb E\sup_{t\le u}\Gamma([z,z+t))^2\le8p(u)/n\le8Mu/n$. For lengths between $2^i\eta/N$ and $2^{i+1}\eta/N$ the mean of the supremum of $\Gamma^2/|P|$ is at most $16M/n$. There are at most $\log_2\frac1\eta+1$ such ranges, and two ends.
4. *The limit.* $n$ times the remaining cost is the infimum of a functional of $G_n$ over partitions with pieces of length at least $\eta$. It is nonnegative, and continuous in the supremum norm at continuous paths, since there are at most $\frac1\eta$ pieces. By Fatou's lemma and (M1),
$$\liminf_n\,n\,\mathbb E\bigl[\text{loss of the best fit on }B_n(x)\bigr]\ge\frac1{1+\varepsilon}\Bigl(T\,C(ab)^{2/3}-\frac{a^2}2-32M(3\log_2T+1)\Bigr).$$

Here the best fit on a block is the infimum over the cuts of this block alone. For every $\pi$ the loss is the sum over the blocks, so $L_*$ is at least the sum of these infima. They are measurable, since rational knots are enough: a knot can move a little to the left without changing a count. Let $\varepsilon\to0$. Then
$$n^{2/3}\,\mathbb EL_*\ge Nn^{-1/3}\int_0^1n\,\mathbb E[\text{loss on }B_n(x)]\,dx.$$
Use Fatou on $S_R=\{x\in S:|D(x)|\le R\}$. The lower limit is at least $\int_{S_R}C(f|D|)^{2/3}-\frac{R^2}{2T}-\frac{32M(3\log_2T+1)}T$. Let $T\to\infty$ and then $R\to\infty$. $\square$

**Before the data.** The mean loss is at least $\sum(b_I^2+\frac{p_I}{n|I|})-\frac Mn$, as $\sum p_I^2/|I|\le\int f^2\le M$. The proof is the same with $\frac{p_I}{n|I|}$ for the noise. In step 3, the noise of two end pieces is at most $\frac{2M}n$. In step 4, $p_I/|I|\to f(x)$ uniformly over pieces of $B_n(x)$ with length at least $\eta/N$, and (M3) replaces (M1). $\square$

### Upper bound

Let (A) hold, and use the mesh of $T^2$ equal cells in each block. For a block $B$ let $\mathcal E_B$ be $n$ times the mean loss of the best mesh partition of $B$, chosen after the data. At a point $x$ with (1),
$$\mathcal E_{B_n(x)}\to e_T(x):=e_T(|D(x)|,f(x)).$$
Indeed, by (1) the bias terms converge, $n\,b_I^2\to D(x)^2T^3\ell^3/12$, and the counts converge in law. The minimum is at most the cost of one bin, which converges in law together with its mean. So the minimum is uniformly integrable.

Let $K>0$. A block is *bad* if $\mathcal E_B>KT$. This does not depend on the data.

* *Good blocks:* the best mesh partition. Times $n^{2/3}$ they cost $Nn^{-1/3}\int\mathbf 1\{\mathcal E_{B_n(x)}\le KT\}\,\mathcal E_{B_n(x)}\,dx$. The upper limit is at most $\int\min(e_T/T,K)$, by Fatou with the bound $KT$.
* *Bad blocks:* let $\beta_n$ be their total length. In each one go from left to right and cut as soon as $b_I^2=\frac Mn$. This is possible, since $b_{[z,t)}$ is continuous and nondecreasing in $t$. Only the last bin of a block has less. By (A) the number of full bins is at most $(n/M)^{1/3}\alpha(\beta_n)$. There are $\beta_nN$ last bins. By (3) each bin costs at most $\frac{2M}n$. So $n^{2/3}$ times the cost is at most
$$2M^{2/3}\alpha(\beta_n)+2M\beta_n\,Nn^{-1/3}.$$

Also $\limsup_n\beta_n\le|\{e_T\ge KT\}|$, and by (M2) the upper limit of this as $T\to\infty$ is at most $\beta^{(K)}=|\{C(f|D|)^{2/3}\ge K\}|$. Let $n\to\infty$ and then $T\to\infty$, with dominated convergence in the first part:
$$\limsup_n\,n^{2/3}\,\mathbb EL_*\le\int\min\bigl(C(f|D|)^{2/3},K\bigr)+2M^{2/3}\alpha\bigl(\beta^{(K)}+\tfrac1K\bigr).$$
Now let $K\to\infty$. Then $\beta^{(K)}\to0$, and by (A) the last term goes to $0$.

*Before the data* the proof is the same. $\mathcal E_B$ is the smallest mean cost over mesh partitions, its limit is $\min_\pi\psi_\pi$ over the mesh, and (M3) replaces (M2). $\blacksquare$

This is the full proof of statement 2 in [which-densities.md](which-densities.md#the-roughness-v).

## 5. No rule at the border

*Idea.* A spike that is too small to be found costs a rule $\frac{\log n}n$, if its place is unknown. The best bins see it and pay $\frac1n$. At $p=\frac23$ there is room for so many spikes that the logarithm stays.

**The densities.** For $k=1,2,\dots$ let $h_k=2^{-k-1}$ and $K_k=2^{4^k}$. Cut $[0,1]$ into $K_k$ groups, and each group into $G_k=K_k^2$ cells of length $u_k=K_k^{-3}$. In each group choose one cell at random, all independent and uniform. $\varphi_k$ is $h_k$ on the left half of each chosen cell, $-h_k$ on the right half, and $0$ elsewhere. Let $f=1+\sum_k\varphi_k$. As $\int\varphi_k=0$ and $\sum h_k=\frac12$, $f$ is a density with $\frac12\le f\le\frac32$.

**Condition (A) holds, always.** One spike has squared norm $s_k=h_k^2K_k^{-3}$. If $b_I(\varphi_k)>0$, then $I$ contains a jump of each spike that it meets. A spike has 3 jumps, so it meets at most 3 such intervals of a disjoint family. As $b_I(\varphi_k)^2\le\int_I\varphi_k^2$ and $t\mapsto t^{1/3}$ is subadditive,
$$\sum_Ib_I(\varphi_k)^{2/3}\le3K_ks_k^{1/3}=3h_k^{2/3}.$$
This is summable in $k$. Since $b_I(f)^{2/3}\le\sum_kb_I(\varphi_k)^{2/3}$, we get $V<\infty$. For the first $m$ stages the sum over intervals with total length at most $\eta$ is at most (number of jumps)$\,\cdot\eta^{1/3}$, and the other stages add at most $3\sum_{k>m}h_k^{2/3}$. So (A) holds.

**$J=0$.** The spikes of stage $k$ cover a set of length $K_k^{-2}$. Outside of a set of length $\sum_{k>m}K_k^{-2}$, $f$ equals a step function. At the density points of these sets with (1), $D=0$. Let $m\to\infty$.

**The sample size.** Let $n_k=\lfloor K_k^3\log K_k/(8h_k^2)\rfloor$. So $n_k\le\log G_k/(16s_k)$.

**A spike is not found.** Fix $k$ and a group. Condition on all other random places, in all stages. The $G_k$ possible densities differ by $2s_k$ in squared norm and are at least $\frac12$. So the Kullback distance between the laws of the samples is at most $n_k\cdot2s_k/\frac12=4n_ks_k\le\frac14\log G_k$. Let the guess be the place for which $q_n$ is closest to the density on this group. By Fano's inequality it is wrong with probability at least $1-\frac14-\frac{\log2}{\log G_k}\ge\frac12$, as $K_k\ge4$. If it is wrong, the loss on this group is at least $\frac{s_k}2$, since the true density has distance at least half of $\sqrt{2s_k}$ from $q_n$.

**One density for all $k$.** Let $\zeta_k(f)\in[0,1]$ be the expected share of wrong groups, given $f$. Its mean over the random $f$ is at least $\frac12$. So $\zeta_k(f)\ge\frac14$ with probability at least $\frac13$. Hence with probability at least $\frac13$ this happens for infinitely many $k$. Fix such an $f$. For these $k$
$$n_k^{2/3}\,\mathbb E\int(q_{n_k}-f)^2\ge n_k^{2/3}\,\frac{K_ks_k}8\ge\Bigl(\frac{K_k^3\log K_k}{16h_k^2}\Bigr)^{2/3}\frac{h_k^2}{8K_k^2}=\frac{(h_k\log K_k)^{2/3}}{8\cdot16^{2/3}}\to\infty,$$
since $h_k\log K_k=2^{-k-1}\cdot4^k\log2=2^{k-1}\log2$. $\blacksquare$

*The border.* Here $\alpha(K_k^{-2})$ is of order $h_k^{2/3}$. The proof works for any summable $h_k^{2/3}$ and any fast growing $K_k$ with $h_k\log K_k\to\infty$. So $\alpha(\eta)$ need only be a little larger than $(\log\frac1\eta)^{-2/3}$.

## 6. Open

1. Conditions between (A) and (D). Is $\alpha(\eta)=o((\log\frac1\eta)^{-2/3})$ enough for some rule, or for ours?
2. (A) is not necessary for Theorem 1. [A weaker condition](which-densities.md#not-the-largest-class) is enough. Is it necessary after the data?
3. The line $\mathbb R$. (For poles on $[0,1]$ see [the note on the square](square.md#4-a-rule).) The sum over the unit intervals needs a bound like $\sum_k\alpha$ with local heights. For bounded variation this is `rate_bound`.

## 7. What Lean proves

The code is in `oracle/lean/RoughRisk`, about 3700 lines. Check it with `lake build RoughRisk` and `lake env lean oracle/lean/RoughRiskCheck.lean`. The definitions are in [Interface](../lean/RoughRisk/Interface.lean): `RoughLE f p V` is $V_p\le V$, `NoGather` is (A), `Graded` is (D), and `SlopeAt` is (1). A density is a measurable function on the line with values in $[0,M]$ and integral 1 over $[0,1]$.

| Statement | Lean |
|:--|:--|
| $V_p<\infty$ with $p>\frac23$ gives (D), and (D) gives (A) | `RoughLE.graded`, `Graded.noGather` |
| Bounded variation has $V_1<\infty$, and $H^1$ has $V_2<\infty$ | `roughLE_of_bv`, `roughLE_of_ac` |
| Lemma 1, and $J\le12^{1/3}M^{2/3}V$ | `slopeExists`, `rate_le` |
| The first estimate has risk $o(n^{-2/3})$ under (D) | `roughPilot` |
| $n^{2/3}\,\mathbb EL_*\to CJ$ under (A) | `bestBins` |
| One rule has the limit $CJ$ for all densities of bounded variation and all with (D) | `roughRule` |
| The same for all $f$ with $V_p<\infty$ for some $p>\frac23$ | `rough_rule` |
| If $f$ is differentiable almost everywhere, this is the limit with $f'$ | `roughLimit_eq` |
| An example outside of bounded variation, with a positive limit | `rough_example` |

**The example** is $x+\frac34\cdot\mathbf 1\{x\in(2^{-k-1},2^{-k}]\text{ for an even }k\}$. It jumps by $\frac34$ infinitely often near $0$. So it is not of bounded variation, even after a change on a null set, but $V_p<\infty$ for every $p<1$.

**Shorter proofs.** Three steps are simpler in Lean than above.

* *Lemma 1, step 3.* No gaps are needed. Cut $(x-r,x+r)$ into equal pieces that each contain a good point.
* *Lemma 2.* Count the levels from the first $K$ with $2^K>m^{1/3}V$. Each level has $o(m^{1/3})$ bad intervals, and (D) gives a summable bound. So one use of dominated convergence replaces the long, middle and short intervals.
* *Theorem 1, lower bound.* The comparison with a line from the proof for bounded variation still works if the distance to the line is measured in $L^2$. Lemma 3, steps 2 to 4 and the convergence of processes are not needed.

**Not in Lean:** the limit before the data in Theorem 1, and the lower bounds on a part of $[0,1]$. For Theorem 3 Lean has another proof than section 5: it picks the spikes stage by stage, with second moments in place of Fano's inequality.
