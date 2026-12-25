# The gap theorem in Lean: what is proved and what is left

*By an AI agent. Status: sections 2 to 5 are proved in Lean, without `sorry` and without additional axioms, in `lean/TameBins/Gap*.lean`. Section 6 is a written proof of the rest for all densities of the class whose critical ends satisfy the first part of `GapEnds`. It is not in Lean, it is not refereed, and it depends on two other written proofs that are not refereed either. So `GapLaw` is **not** proved in Lean. Section 7 says what is left.*

Notation as in [gap-smooth.md](gap-smooth.md) = [GS] and `lean/TameBins/Defs.lean`. $f$ is a density on the line, $D$ a closed interval, bounded or not, that contains the support. $n$ observations. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms. A **piece** is an open interval $(a,b)$ on which $f$ is $C^2$ and positive, $f'\ne0$, and $f$ is convex or concave (`Curved`). A density of the class `Shape` has finitely many pieces, zero intervals and flat intervals.

## 1. Summary

| Statement | Status | Lean |
| --- | --- | --- |
| `GapLaw` follows from `RestSmall` (needed for the normal limit anyway) and one statement in probability, `GapRest` | proved | `gapLaw_of_rest` in `GapMain` |
| Best histograms on the line as lists of knots, end bins may be infinite. They exist and have exactly the best contents | proved | `GapCore`, `GapExist` |
| Almost surely, knots with a force are shared, for every density | proved | `common_knots` in `GapKnots` |
| Between two shared knots in a piece all best histograms agree, if $f$ varies there by at most an absolute factor $1+c$ and the number of observations is at least 3/4 of the expected number | proved | `agree` in `GapCurved` |
| In a compact interval inside a piece, all best histograms have the same knots, with probability $\to1$ | proved | `agree_window` in `GapWindow` |
| `GapRest`, if $\sqrt{\lvert f'\rvert}$ is integrable at the critical ends | written, from [tame-cuts.md](tame-cuts.md) and [flat-rayleigh.md](flat-rayleigh.md), section 6 | |
| `GapRest` at critical ends that satisfy only the second part of `GapEnds` | written by others, section 6.4 | |

**So the gap in a compact window inside a piece is not only $o(\sqrt n)$. It is 0 with probability $\to1$.** What is left concerns only the neighbourhoods of the ends of the pieces, whose size tends to 0 with $n$.

**The answer to the first question: rigidity alone does not give the gap theorem, not even without flat intervals.** The rigidity lemma compares two best histograms *between shared knots*. Where no shared knots are known, the lemmas give only the trivial bound: the number of bins there. Fixed windows leave out a region of small but fixed probability, and it has a number of bins of order $n^{2/3}$, which is more than $\sqrt n$. A variance bound for the counts in this region, as in `RestSmall`, does not help by itself: it bounds $m^+-\mathbb Em^+$ and $m^--\mathbb Em^-$, and says nothing on $\mathbb E(m^+-m^-)$. So shared knots are needed at distances from the ends of the pieces that tend to 0 with $n$.

## 2. The reduction to one statement in probability

`NormalLimit` contains the convergence of the second moments of the centred counts $Y^\pm_n=(m^\pm-\mathbb Em^\pm)/\sqrt n$.

> **Lemma 1** (`converges_of_unif`, `converges_pair`, `gap_of_small`). Assume `NormalLimit`. If $(Y^-_n,(m^+-m^-)/\sqrt n)$ converges weakly, then also the means of all continuous functions of at most quadratic growth converge. In particular, if $f$ has no flat interval and $(m^+-m^-)/\sqrt n\to0$ in probability, then the conclusion of `GapLaw` holds for $f$.

*Proof.* If $Y_n\Rightarrow Y$ and $\mathbb EY_n^2\to\mathbb EY^2<\infty$, then $Y_n^2$ is uniformly integrable: $\mathbb E(Y_n^2-\min(Y_n^2,R))\to\mathbb E(Y^2-\min(Y^2,R))$, and this is small for large $R$. So $(Y^-_n)^2$ and $(Y^+_n)^2$ are uniformly integrable. Put $R_n=(m^+-m^-)/\sqrt n=Y_n^+-Y_n^-+c_n$ with $c_n=\mathbb ER_n$. $R_n$ converges weakly, so it is tight, and $Y_n^\pm$ are tight. So $c_n$ is bounded. So $R_n^2\le3((Y_n^+)^2+(Y_n^-)^2+c_n^2)$ is uniformly integrable. Weak convergence and uniform integrability of the squares give convergence of the means of functions of at most quadratic growth. For the second part, a pair whose second component tends to 0 in probability has the weak limit $(Y,0)$. $\square$

Now flat intervals $J_1,\dots,J_K$. Let $M_k$ be the greatest count of the problem on $J_k$ alone, with knots at both ends (`onFlat winHi f`).

> **`GapRest`.** For all $f$ of the class with `GapEnds`: $\bigl(m^+-m^--\sum_kM_k\bigr)/\sqrt n\to0$ in probability.

> **Theorem 2** (`gapLaw_of_rest`). `RestSmall` and `GapRest` imply `GapLaw`.

*Proof.* From other files: `Normal.window_normal` (normal limit of the counts in windows, also jointly with any bounded function of the data outside the windows), `FlatPiece.flat_limit` and `flat_prod` (the centred $M_k/\sqrt n$ converge jointly to independent centred Rayleigh variables, times $\sqrt{p_k}$).

By `RestSmall` $Y^-_n$ is, up to a variable of variance at most $\varepsilon$, a sum of centred counts of windows. The windows and the flat intervals are disjoint. So for the characteristic functions
$$\mathbb E e^{i(tY_n^-+\sum_ks_kM_k/\sqrt n)}-e^{-vqt^2/2}\,\mathbb Ee^{i\sum_ks_kM_k/\sqrt n}\to0,\qquad q=P(f'\ne0)$$
(`least_joint`). The windows are taken one after the other, the statistic of the others is a function of the data outside. With $\mathbb EM_k/\sqrt n\to\sqrt{\pi p_k/2}$ the pair $(Y_n^-,\sum_kM_k/\sqrt n)$ has the claimed limit. By `GapRest` the same holds with $m^+-m^-$ in place of $\sum_kM_k$. Now Lemma 1. $\square$

So `GapLaw` needs no moment bound and no normal limit for the gap itself.

## 3. Best histograms on the line, and shared knots

A *core* is a list of knots $(t,i)$, $t$ increasing in $D$, $i$ nondecreasing, $N(t)\le i\le N(t+)$, where $N(t)$ is the number of observations to the left of $t$. If $D$ is unbounded, the first and the last bin may be infinitely long. Their loss is 0. A *best core* has the least loss. The definition of best histograms in `Defs.lean` uses near fits.

> **Theorem 3** (`exists_core`, `IsBest.mem_best`). For $n>0$, the contents of the bins of the best cores are exactly the elements of `best f D X`.

*Proof.* Take histograms whose losses tend to the infimum, with the same contents (there are finitely many contents). Go from left to right. The two ends of a bin with observations have a subsequence that converges, or the bin becomes infinitely long. The length of a bin with observations does not tend to 0, since its loss $\frac{1}{h}\bigl(\delta^2-2\delta P\bigr)$, $\delta\ge\frac1n$ its proportion of the observations and $P$ its probability, would tend to $\infty$, and the other losses are bounded below. The loss of a bin is continuous in its ends, and tends to 0 if the length tends to $\infty$. $N(t)\le i\le N(t+)$ is a closed condition. So there is a limit, and it is a best core. In the other direction, an infinite bin is replaced by a long one. $\square$

> **Theorem 4** (`common_knots`). For every density and every interval $D$, almost surely: if a best core has an inner knot at a place where $f$ is continuous, and its force is not zero, then all best cores have this knot, with the same count.

*Proof.* This is Lemma A of [GS], whose proof does not use the shape of $f$. Let the least loss be $V(X)$. Suppose a best core $s$ has the knot $z$ with a negative force, and a best core $s'$ does not. The loss of $s$ falls if $z$ moves to the right, so $z$ sits at an observation $X_i$ that is counted on its right. Move $X_i$ to the right by a small $r$. $z$ can move too, so $V$ falls strictly. Move $X_i$ to the left by $r$. $s'$ is still a core with the same loss, because it has no knot at $X_i$, or one with the other count, which can stay. So $V$ does not rise. Fix the other observations, and let $E_\rho$ be the set of the values $x$ of $X_i$ with $V(x+r)<V(x)$ and $V(x-r)\le V(x)$ for $0<r<\rho$. If $x<y$ are in $E_\rho$ and $y-x<\rho$, then $V(y)<V(x)$ and $V(x)\le V(y)$, a contradiction. So $E_\rho$ is countable, and $\bigcup_kE_{1/k}$ has probability 0. A positive force is the same from the other side. $\square$

## 4. Agreement between two shared knots

> **Theorem 5** (`agree`). There is an absolute constant $c>0$ with the following property. Let $p,q$ be knots, with places $a<p<q<b$ in a piece $(a,b)$, such that $|f(x)-f(y)|\le c f(y)$ on $[p,q]$, and the number of observations between them is at least $\frac34nP[p,q]$. Then, almost surely, all best cores that have the knots $p$ and $q$ agree between them.

*Proof.* Let $\mathfrak m=\min_{[p,q]}f$. $f'$ and $f''$ keep their signs on a piece. So with $e$ the end where $|f'|$ is least, $\bigl|\int_e^xf''\bigr|\le|f'(x)|$, and the integral $I$ in Lemma B of [GS] (`Rigid.rigidity`) is at most $2|f(q)-f(p)|\le2c\,\mathfrak m$. This is where convexity is used, and it replaces all conditions on $f''$. Neighbouring bins of a best core have heights that differ by at most twice the difference of the means of $f$ on them, as in step 1 of [GS]. The means are monotone. So any two heights on $[p,q]$ differ by at most $2|f(q)-f(p)|\le2c\,\mathfrak m$. The mean height is at least $\frac34\mathfrak m$ by the hypothesis on the number of observations. So for $c\le\frac1{32}$ all heights are at least $\frac12\mathfrak m$ (`highBins`).

Take two best cores, and use induction on the number of their inner knots. The part of a best core between two of its knots is a best list between them (`isBest_part`). If some inner knot of one of them has a force, it is shared by Theorem 4. Split there. The agreement holds on both sides by induction, with the same $\mathfrak m$. If no inner knot has a force, Lemma B of [GS] applies. $\square$

**Chains.** If $p_0<\dots<p_k$ are shared knots and Theorem 5 applies to each neighbouring pair, then all best cores agree between $p_0$ and $p_k$. The total variation of $f$ does not matter.

## 5. Compact windows

> **Theorem 6** (`shared_likely`, `agree_window`). Let $(a,b)$ be a piece and $a<u<w<b$. With probability $\to1$: all best cores share a knot in $(u,w)$, and all best cores have the same knots in $[u,w]$.

There are three steps. The first two are deterministic.

**Step 1: a cut is a shared knot** (`cut_shared`). Let $lo<p_0<\tau<q_0<hi$ in a piece. Call $\tau$ a *cut* if for all $\alpha\in[lo,p_0]$ and $\beta\in[q_0,hi]$ every best list between the knots $(\alpha,N(\alpha))$ and $(\beta,N(\beta))$ contains the knot $(\tau,N(\tau))$. Let the hypotheses of Theorem 5 hold on $[lo,hi]$. Then each best core $s$ with a knot $p$ in $[lo,p_0)$ and a knot $q$ in $(q_0,hi)$ has the knot $\tau$.

*Proof.* The counts at $p$ and $q$ may be $N(p+)$, $N(q+)$. Choose $\alpha_k\downarrow p$ with $N(\alpha_k)$ equal to the count of $p$, or $\alpha_k=p$, and $\beta_k\downarrow q$ in the same way. The best list between $\alpha_k$ and $\beta_k$ exists and contains $\tau$. Its loss is at most that of $s$ between $p$ and $q$ with the end places changed, and this tends to the loss of $s$ there. The parts to the left and to the right of $\tau$ have limits (`seg_limit`, the proof of Theorem 3 without infinite bins). So there is a list from $p$ through $\tau$ to $q$ with a loss that is not larger than that of $s$. Put it into $s$. This is a best core $s'$ that contains $p,\tau,q$. By Theorem 5 $s$ and $s'$ agree between $p$ and $q$. So $s$ contains $\tau$. $\square$

**Step 2: knots in a window** (`knot_inside`). Let $\delta(l,r)$ be the error of the proportion of observations in $[l,r)$. Say that $v$ has the cost $\kappa$ if $\frac{\delta(l,v)^2}{v-l}+\frac{\delta(v,r)^2}{r-v}\le\kappa$ for all $l<v<r$. Let $u<m<w$ have the cost $\kappa$, and
$$3\kappa<g:=\frac{P[u,m]^2}{m-u}+\frac{P[m,w]^2}{w-m}-\frac{P[u,w]^2}{w-u}.$$
Then each best core has a knot in $[u,w]$.

*Proof.* If not, add the knots $u,m,w$ with their left counts. The loss of a bin is $(\delta^2-P^2)/h$. By the hypothesis the terms $\delta^2/h$ of the four new bins sum to at most $3\kappa$. If the old bin around $[u,w]$ is finite, $P^2/h$ of the old bin is at most the sum of these terms over the three parts at $u$ and $w$, by Cauchy and Schwarz, and so at most the sum over the four new bins minus $g$. If the old bin is infinite, its loss is 0, and the infinite new bins too, and $g$ is at most the sum of the two middle terms. So the loss falls by at least $g-3\kappa>0$. $\square$

$g>0$ if $f$ is strictly monotone and $m$ is the midpoint, because the two means differ (`gain_pos`).

**Step 3: probability.** `cut_cheap` in `NearCut` (from another agent) says that at a point of a piece the cost $\kappa n^{-2/3}$ has a probability $\to1$, for every $\kappa>0$. Here the constant cost $\kappa$ is enough. The same event at one point between $p_0$ and $q_0$ gives the number of observations in Theorem 5, for all $p<p_0$ and $q>q_0$ at once, since $|\delta(p,q)|\le2\sqrt{\kappa(hi-lo)}\le\frac14P[p_0,q_0]$ for small $\kappa$ (`count_of_cut`).

A cut exists with probability $1-Ce^{-cn^{1/6}}$ (`cuts_likely`). By `Normal.exists_unit` the window $[lo,hi]$ is, in other units, the half $[0,\frac12]$ of a continuous density $g$ on $[0,1]$ with smooth pieces and $g'\ne0$. Best lists in $[lo,hi]$ become marked minimizers for $g$ (`segMin`, `zoom_best`). For $g$ and Poisson data, a row of about $n^{1/3}$ blocks has a cut, up to the probability $Ce^{-cn^{1/6}}$ (`Rigid.exists_row`). The data in the window have the same law for $f$ and for $g$, and data outside $[0,\frac12]$ are added independently (`moved_couple`). A fixed sample size costs a factor $C\sqrt n$ (`Rigid.outer_transfer`).

*Proof of Theorem 6.* Choose a small $[lo,hi]\subset(u,w)$ on which $f$ varies by at most the factor in Theorem 5. By steps 2 and 3 every best core has a knot in a given interval to the left of the middle part of $[lo,hi]$, and one to the right of it. By step 3 there is a cut in the middle part. By step 1 it is shared. For the second statement, each point $x$ of $[u,w]$ has a neighbourhood where all best cores agree: take shared knots on both sides of $x$, and Theorem 5. Finitely many of these neighbourhoods cover $[u,w]$. $\square$

## 6. The rest of the proof on paper

### 6.1 What is used

[TC] is [tame-cuts.md](tame-cuts.md), [FR] is [flat-rayleigh.md](flat-rayleigh.md), both by other agents. I use these statements and did not check their proofs again.

* **Cells and envelopes** [TC, sections 3, 4]. The piece is filled with cells $R_j$. $N=(nf^2/|f'|)^{2/3}$, $\ell=(f/(n|f'|^2))^{1/3}$, $q_j=\sqrt N$ at the start of a tame cell, $q_j=\sqrt{\kappa_0}$ for a Low cell. The number of bins with first observation in $R_j$ is at most $M_j$ for all best histograms, where $M_j$ depends on the data in $R_j$ only and $\|M_j\|_3\le Cq_j$. On the arms used, $\sup q_j=o(\sqrt n)$ [TC, (3.2)]. A tame cell has $nP(R_j)\in[\frac12Kq_j^2,8Kq_j^2]$, and $f$ varies on it and on its steps by at most the factor $1+CK/q$, $q$ the least value of $\sqrt N$ on the cell. $C$, $K$, $\kappa_0$ are constants.
* **Decoupled units** [TC, Lemmas 5 to 9]. Off an event of probability $o(1)$, a decoupled unit gives a knot that all best histograms share. The probability that $u$ consecutive counted cells have no decoupled unit is at most $Ce^{-cu^{1/16}}$. If the guards are only checked up to a distance of $\sqrt u$ cells, this bound holds with data in the $u$ cells only.
* **Few bins outside the counted cells** [TC, Proposition 2, items 1 to 5]: outside the flat intervals, $o(\sqrt n)$ in $L^2$, for all best histograms.
* **Non-critical arms** [TC, Lemma 1]: $N\ge c_fn^{0.1}$ on the counted cells.
* **Flat intervals** [FR, Theorem B].
* The deviation bound [TC, (b), (c)].

A special end is *critical* if it is infinite or a pole, and $t|f'|/f\to1$ there.

**Windows.** [TC] treats the arms between the special points and the windows, with a knot at the window ends. In the whole problem there is none. So extend each arm by a fixed small length $2\rho$ into the window, and count only the cells that start before the first $\rho$ of this. By Theorem 6 every best histogram has a knot in the second $\rho$, with probability $\to1$. So no bin that meets a counted cell goes beyond the end of the extended arm. This is what [TC, Lemma 5] needs there. What is left of the window is still a compact interval in the piece, and it is covered by Theorem 6.

**Poisson samples and fixed $n$.** [TC] has Poisson samples in most places. The guards of a cell are inequalities for $W=N-nP$ on intervals next to the cell. Let $W$ on some of them be too large for the guard, where the interval contains a fixed part of a window, so $nP\ge cn$. By definition of the left guard then $|W|\ge nP/\sqrt N\ge cn/\sqrt{\sup N}$, and this is more than $\sqrt n$ by a factor that tends to $\infty$, since $\sup N=o(n)$. The probability of this for some interval tends to 0, for Poisson samples and for fixed $n$. (The right guards refer to the arm only.) So all other events and envelopes depend on the data outside of fixed parts of the windows. For fixed $n$ the law of these data has a density of at most $C_f$ with respect to the Poisson one [TC, section 11]. So bounds for probabilities and means carry over, with a factor $C_f$. If there is no piece with $f'\ne0$, there is nothing to do but the flat intervals.

### 6.2 Good cells

Call a counted cell $R_j$ *good* for the sample if there are knots $p,q$ in the same piece that all best histograms share, with $p$ to the left and $q$ to the right of $R_j$, such that all best histograms agree between $p$ and $q$. Then all best histograms have the same bins with first observation in $R_j$: such a bin contains a point of $R_j$, and no bin contains $p$ or $q$ in its interior, so it lies between $p$ and $q$.

> **Proposition 7.** Let the expected value of $\sum_jM_j1(R_j\text{ is not good})$ over all counted cells be $o(\sqrt n)$, or let this sum be $o(\sqrt n)$ in probability. Then `GapRest` holds for $f$.

*Proof.* By [FR, Theorem B] there is a best histogram $s$ with $m^-$ occupied bins, of which at most three meet each flat interval, and a best histogram $s'$ with at most two knots in each closed flat interval and $m^+-\sum_kM_k+o(\sqrt n)$ occupied bins. (Theorem 3 identifies the best histograms there with the best cores.) Compare $s$ and $s'$. The bins that meet flat intervals are $O(1)$ in both. The bins with first observation in a good cell, or inside of a fixed window, are the same, up to $O(1)$ at the ends of the windows. The numbers of all other bins are $o(\sqrt n)$ in both, by the hypothesis and by the third item of 6.1. So $m^+-\sum_kM_k-m^-=o(\sqrt n)$ in probability. $\square$

### 6.3 The theorem

> **Theorem 8.** Let $f$ be in `Shape`, and let $\sqrt{|f'|}$ be integrable at each critical end. Then `GapRest` holds for $f$, if the statements in 6.1 are correct. No condition is needed at other ends, at critical points, zeros, jumps or mild poles.

*Proof.* We verify the hypothesis of Proposition 7 for each arm.

**Non-critical arms.** Put $\omega=\log n$ and $u=\lceil\omega^{20}\rceil$. By the second item of 6.1, the probability that some $u$ consecutive counted cells have no decoupled unit is at most $Cn e^{-c\omega^{5/4}}\to0$. So, with probability $\to1$, two consecutive decoupled units are at most $u+1$ cells apart. Let $p<q$ be their knots. All $\sqrt N$ between are at least $cn^{0.05}$. So $f$ varies between $p$ and $q$ by at most the factor $1+C\omega^{20}n^{-0.05}$, which is less than the factor in Theorem 5 for large $n$. As the units are different cells, the knots lie in the middle halves of two cells, and $y=nP[p,q]\ge cn^{0.1}$. By [TC, (c)] $|W(p,q)|\le\sqrt{\Lambda y}+\Lambda\le\frac14y$ with $\Lambda=C\log n$, off an event of probability $n^{-9}$ (Poisson samples, and $Cn^{-8}$ for fixed $n$). So Theorem 5 applies to $p,q$. Hence all best histograms agree between the first and the last decoupled unit of the arm.

Cells that are not good are thus among those before the first or after the last decoupled unit. Choose $u'_n\to\infty$ with $u_n'\sup_jq_j=o(\sqrt n)$. This is possible since $\sup q_j=o(\sqrt n)$. With probability at least $1-Ce^{-cu_n'^{1/16}}\to1$ there are at most $u_n'$ such cells at each end, and the sum of their $M_j$ has a mean of at most $Cu'_n\sup q_j=o(\sqrt n)$.

**Critical arms.** With a large window, $0.9\le\theta\le1.1$ on the arm, where $\theta=t|f'|/f$ and $t$ is the distance to the pole, or $|x|$. Put $\lambda=ntf$. Then $\lambda=\theta N^{3/2}$, $\ell/t=1/(\theta\sqrt N)$, and $\bigl|\frac{d\log\lambda}{d\log t}\bigr|\le0.1$. Let $M$ be a large constant.

*(i) Cells with $q_j<M$, and Low cells.* On them $N\le C_M$, so $nf=N^{3/4}\sqrt{n|f'|}\le C_M\sqrt{n|f'|}$. The number of their bins is at most the number of their observations. This has the mean
$$\int nf\le C_M\sqrt n\int_{\{N\le C_M\}}\sqrt{|f'|}=o(\sqrt n)\qquad(M\text{ fixed},\ n\to\infty),$$
since $\sqrt{|f'|}$ is integrable on the arm, and each point of the arm leaves the set $\{N\le C_M\}$ as $n\to\infty$.

*(ii) Cells with $q_j\ge M$.* Let $u=\lceil q_j^{1/4}\rceil$, and take the next $u$ cells on each side. As long as $t$ has changed by at most the factor 2, $\lambda$ has too, so $q_i\ge c q_j$, the cells are tame, there are no steps, and each cell changes $\log t$ by at most $CK/q_j$. The sum of these changes is at most $CKq_j^{-3/4}$, which is small for large $M$. So this holds for all $2u$ cells, and $f$ varies on them by at most a factor $1+CKq_j^{-3/4}$, less than the factor in Theorem 5.

*Do these cells exist?* Towards the window, yes, because of the extended arm. Towards an infinite end the row stops where $nP(\text{beyond})=1$. If this were among the $u$ cells, then $\lambda\ge cq_j^3$ there, and up to twice the distance, so $nP(\text{beyond})\ge cq_j^3>1$, a contradiction. Towards a pole the row stops at a point with $\lambda\le C\log^2n$. If this is among the $u$ cells, then $q_j\le C\log n$. There are at most $C\log n$ such cells, and the sum of their $M_j$ has a mean of at most $C\log^2n$.

$R_j$ is good if there is a decoupled unit among the $u$ cells on each side, and $|W(p,q)|\le\frac14nP[p,q]$ for all $p,q$ in the middle halves of two different cells of the run. For the second condition $nP[p,q]\ge cKq_j^2$, and [TC, (b)] for the pairs of cells bounds the probability that it fails by $Cu^2e^{-cq_j^2}$. So
$$\Pr(R_j\text{ is not good})\le Ce^{-cq_j^{1/64}},\qquad\mathbb E\bigl(M_j1(R_j\text{ is not good})\bigr)\le\|M_j\|_3\Pr(\cdot)^{2/3}\le C'q_j^{-1/2}\le\frac{C'}Mq_j^{1/2}.$$
On the other hand $\ell\sqrt{n|f'|}=N^{1/4}$, so $\sqrt n\int_{R_j}\sqrt{|f'|}\ge cKq_j^{1/2}$. The sum over all these cells is at most $\frac{C}M\sqrt n\int\sqrt{|f'|}$.

Let first $n\to\infty$ and then $M\to\infty$ in (i) and (ii). The sum over the arm is $o(\sqrt n)$ in mean. $\square$

**Corollary 9.** For $f$ as in Theorem 8 the conclusion of `GapLaw` holds, by Theorem 2 and the version of `RestSmall` that is [TC, Corollary 2]. (The proof of Theorem 2 uses both statements only for the density at hand.)

**Remark.** The non-critical arms need no moment and no sum over cells: with probability $\to1$ *all* best histograms agree there except near the two ends. So for densities without flat intervals and critical ends, best histograms differ only within $u'_n$ cells of the special points, for every $u'_n\to\infty$, and in the parts that are not counted.

### 6.4 Critical ends without integrable $\sqrt{|f'|}$

In (i) the number of observations in Low cells is then more than $\sqrt n$. The bins there have a bounded number of observations, and rigidity does not apply. Under the second part of `GapEnds`, [count-gap-heavy-tails.md](../reviews/count-gap-heavy-tails.md), section 4, has a different proof of agreement for infinite ends: almost surely two best histograms with common knots at two observations agree between them if the bins between are occupied. For poles this is in [unbounded-densities-referee.md](../reviews/unbounded-densities-referee.md) (Lemma M\*). The knots of the decoupled units in [TC] are at observations, so this can replace Theorem 5 on the whole critical arm. I did not check these proofs, and I did not check how empty bins are treated there.

## 7. What is open

**In Lean.** Theorem 2 leaves `RestSmall` and `GapRest`. Everything in 6.1 is needed for `RestSmall` too, and it is most of the work: cells, envelopes on the line, guards, the shape event with uniform constants, long bins, and the parts that are not counted ([TC, section 14] has a plan). If this is there for *best cores* (`IsBest`) and not only for extreme counts, then `GapRest` needs in addition:

| Step | Uses | Lines, a guess |
| --- | --- | ---: |
| Part B of [FR]: Theorem B | [FR, section 10] | see there |
| Good cells and Proposition 7 | `exists_core`, `agree`, `agree_window` | 250 |
| Non-critical arms | `agree`, consecutive decoupled units | 250 |
| Critical arms, first part of `GapEnds` | the same, and the sum over cells | 350 |
| Critical ends, second part of `GapEnds` | Lemma M, analytic functions of two variables, null sets | 1500 or more |

**A cheaper goal for Lean** is `GapRest` with the first part of `GapEnds` only.

**What others should provide:** the statement "off an event of probability $o(1)$, a decoupled unit gives a knot $(\tau,N(\tau))$ that is in every $s$ with `IsBest f D X s`", and the envelope for every such $s$. `cut_shared` and `knot_inside` in this note prove statements of this kind from cuts, on every scale. They can be used in place of the forced knots of [TC] where cuts are easier to get.

**What is not known:** the case of non-analytic densities at critical ends where $\sqrt{|f'|}$ is not integrable. This is excluded by `GapEnds`.
