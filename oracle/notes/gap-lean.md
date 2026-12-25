# The gap theorem in Lean: what is proved and what is left

*By an AI agent. Status: sections 2 to 7 are proved in Lean, without `sorry` and without additional axioms, in `lean/TameBins/Gap*.lean`. They give `GapRest` for every density of the class without critical ends, where critical means a pole or an infinite end of order exactly 1. For the other densities `GapRest` follows from one statement on critical ends, `GapCritical`. Section 8 is a written proof of it if $\sqrt{\lvert f'\rvert}$ is integrable there. It is not in Lean, it is not refereed, and it depends on another written proof that is not refereed. So `GapLaw` is **not** proved in Lean. Section 9 says what is left.*

Notation as in [gap-smooth.md](gap-smooth.md) = [GS] and `lean/TameBins/Defs.lean`. $f$ is a density on the line, $D$ a closed interval, bounded or not, that contains the support. $n$ observations. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms. A **piece** is an open interval $(a,b)$ on which $f$ is $C^2$ and positive, $f'\ne0$, and $f$ is convex or concave (`Curved`). A density of the class `Shape` has finitely many pieces, zero intervals and flat intervals.

## 1. Summary

| Statement | Status | Lean |
| --- | --- | --- |
| `GapLaw` follows from `RestSmall` (needed for the normal limit anyway) and one statement in probability, `GapRest` | proved | `gapLaw_of_rest` in `GapMain` |
| Best histograms on the line as lists of knots, end bins may be infinite. They exist and have exactly the best contents | proved | `GapCore`, `GapExist` |
| Almost surely, knots with a force are shared, for every density | proved | `common_knots` in `GapKnots` |
| Between two shared knots in a piece all best histograms agree, if $f$ varies there by at most an absolute factor $1+c$ and the number of observations is at least 3/4 of the expected number | proved | `agree` in `GapCurved` |
| In a compact interval inside a piece, all best histograms have the same knots, with probability $\to1$ | proved | `agree_window` in `GapWindow` |
| In a zone and in a thin arm, the numbers of bins of any two best histograms differ by an error with a small second moment | proved | `zoneAgree` in `GapZoneMain`, `armAgree_of` in `GapArm` |
| `GapRest` for each density without critical ends | proved | `gapRest_plain` in `GapRestMain` |
| `GapRest` for all densities follows from `GapCritical` | proved | `gapRest_of_critical` in `GapRestMain` |
| `GapLaw` follows from `Zone.ArmCritical` (normal limit at critical ends) and `GapCritical` | proved | `gapLaw_of_critical` in `GapRestMain` |
| `GapCritical`, if $\sqrt{\lvert f'\rvert}$ is integrable at the critical ends | written, from [tame-cuts.md](tame-cuts.md), section 8 | |
| `GapCritical` at ends that satisfy only the second part of `GapEnds` | written by others, section 8.3 | |

**So the gap in a compact window inside a piece is not only $o(\sqrt n)$. It is 0 with probability $\to1$.** The rest of the gap comes from short arms at the ends of the pieces, and from the flat intervals.

**The answer to the first question: rigidity alone does not give the gap theorem, not even without flat intervals.** The rigidity lemma compares two best histograms *between shared knots*. Where no shared knots are known, the lemmas give only the trivial bound: the number of bins there. Fixed windows leave out a region of small but fixed probability, and it has a number of bins of order $n^{2/3}$, which is more than $\sqrt n$. A variance bound for the counts in this region, as in `RestSmall`, does not help by itself: it bounds $m^+-\mathbb Em^+$ and $m^--\mathbb Em^-$, and says nothing on $\mathbb E(m^+-m^-)$. So shared knots are needed at distances from the ends of the pieces that tend to 0 with $n$. Section 6 finds them with the cuts of `Zone.zoneCuts`.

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

## 6. Arms at ends that are not critical

A shorter way than through [tame-cuts.md](tame-cuts.md). From other files, all proved in Lean:

* `Zone.zoneCuts`: cuts in a zone, uniformly over all zones. `Long.noLongBin`: every best core has a knot in a stretch, off an unlikely event. `Envelope.zoneEnvelope`: a bound for the number of bins with a second and a third moment.
* `Zone.Cell.division`, `Zone.Cell.cell_cases`: a thin arm as a union of cells. `Zone.armThin`: short arms at an end that is not critical are thin, with $\Lambda$ as small as we like.
* `FlatPiece.flat_compare`: the comparison on flat intervals, for section 7.

**Two best histograms are compared directly.** All of these statements hold for every best core, not only for those with the least or the greatest number of bins. So the counts $m^\pm(Z)$ of the problem on a zone are not needed for the gap, and neither is the comparison of best histograms with them (`Zone.ArmPlain`). The zones are the same for all best cores, because they depend only on $f$ and $n$.

For a core $s$ and an interval $I$ let $b_I(s)$ be the number of occupied bins between neighbouring knots that both lie in $I$ (`inside`).

### 6.1 A zone

A *zone* $Z=[a,b]$ has $\varphi/4\le f\le\varphi$ and a slope of one sign between $s$ and $8s$ (`IsZone`). Its unit is $\ell=(\varphi/(ns^2))^{1/3}$, and $K=(b-a)/\ell$ is its number of units. Put $\nu=n\varphi\ell$, $L=1+\log^+\frac1{\varphi\ell}$ and $H=K^{1/8}$. Then $s(b-a)\le\varphi$ gives $K^2\le\nu$.

> **Lemma 7** (`block`). There are constants $c_0,C,c,K_0$ such that for all large $n$, all densities $f$, and all zones in a piece with $P(Z)\le\frac12$ and $K\ge K_0$: let $\ell\le g$, $[x,x+64g]\subset(a,b)$ and $2048\,sg\le c_0\varphi$. Off an event of probability at most $CLe^{-c\sqrt{g/\ell}}$ all best cores share a knot in $(x+g,x+63g)$.

*Proof.* By `noLongBin` every best core has a knot in $(x,x+g)$ and one in $(x+63g,x+64g)$. By `zoneCuts` there is a cut in $(x+g,x+63g)$. On $[x,x+64g]$ we have $|f(u)-f(v)|\le512sg\le\frac14c_0\varphi\le c_0f(v)$. So for small $c_0$ step 1 of section 5 makes the cut a shared knot, if there are enough observations. The middle part $[x+g,x+63g]$ has more than $\frac{15}{16}$ of the probability of $[x,x+64g]$. With $\mu$ its expected number of observations, it has at least $\frac45\mu$ observations off an event of probability $e^{-\mu/200}$ (`few_obs`, the exponential bound for binomial variables), and $\frac45\cdot\frac{15}{16}=\frac34$. Here $\mu\ge n\frac\varphi4\cdot62g\ge\nu g/\ell\ge\sqrt{g/\ell}$. $\square$

> **Theorem 8** (`zoneAgree`). There are $C,K_0$ such that for all large $n$, all densities $f$, all $D$, and all zones $Z$ in a piece with $P(Z)\le\frac12$ and $K\ge K_0$ there is a variable $E$ with
> $$\mathbb EE^2\le C\,\nu K^{1/4}L\quad\text{and almost surely}\quad|b_Z(s)-b_Z(s')|\le E\text{ for all best cores }s,s'.$$

This is the error of `Zone.zoneCompare`, `fuzz` times $n$.

*Proof.* Let $M$ be a large fixed number, and $g=H\ell/24$. Put $M+1$ places $x_0,\dots,x_M$ at equal distances $\Delta$, with $x_0=a+g$ and $x_M+64g=b-g$. As $K=H^8$, we have $\Delta\ge4000g$ if $K_0$ is large. $f$ varies on $[x_i,x_{i+1}+64g]$ by at most $8s(\Delta+64g)\le16\varphi/M$, so by at most the factor in Theorem 5 if $M$ is large.

Let $\mathcal B$ be the union of the $M+1$ events of Lemma 7 at the places $x_i$, and of the $M$ events that there are less than $\frac45$ of the expected observations in $[x_i+63g,x_{i+1}+g]$. So $P(\mathcal B)\le C_MLe^{-c'\sqrt H}$. Off $\mathcal B$ all best cores share the knots $\tau_i\in(x_i+g,x_i+63g)$, $0\le i\le M$. The interval $[x_i+63g,x_{i+1}+g]$ has more than $\frac{15}{16}$ of the probability of $[x_i+g,x_{i+1}+63g]$, since $\Delta\ge4000g$. So Theorem 5 applies between $\tau_i$ and $\tau_{i+1}$. Hence all best cores agree on $[\tau_0,\tau_M]$ and
$$|b_Z(s)-b_Z(s')|\le\max_{s}b_{[a,\tau_0]}(s)+\max_sb_{[\tau_M,b]}(s)\le Y_1+Y_2,$$
where $Y_1,Y_2$ are the envelopes of $[a,a+3H\ell]$ and $[b-3H\ell,b]$. On $\mathcal B$ the difference is at most the envelope $Y_0$ of $Z$. So $E=Y_1+Y_2+1_{\mathcal B}Y_0$. By `zoneEnvelope` $\mathbb EY_i^2\le C(1+12H)\cdot3H\nu\le C'\nu H^2$ for $i=1,2$, and $\lVert Y_0\rVert_3^2\le CK\cdot K\nu$. Hölder's inequality gives
$$\mathbb E1_{\mathcal B}Y_0^2\le\lVert Y_0\rVert_3^2\,P(\mathcal B)^{1/3}\le C\nu H^{16}L\,e^{-c'\sqrt H/3}\le C''\nu L.$$
As $H^2=K^{1/4}$, the sum is as claimed. $\square$

### 6.2 A thin arm

An arm is *thin* with the number $\Lambda$ if it lies in a piece except for its end, has at most half of the probability, and $\sum_j\lambda_j^{1/4}\le\Lambda$ over its dyadic shells, $\lambda_j\le1$ the length of the shell times the greatest value of $f$ (`Zone.Thin`).

> **Theorem 9** (`armAgree_of`). There is a constant $C$ such that for all large $n$, all densities and all thin arms $A$ there is a variable $E$ with $\mathbb EE^2\le(C\Lambda)^2n$ and almost surely $|b_A(s)-b_A(s')|\le E$ for all best cores $s,s'$.

*Proof.* `division` gives finitely many cells in $A$ with disjoint interiors. Off the cells there is only a set $V$, and the number of observations in $V$ has a second moment of at most $\Lambda^2n$. Each cell $c$ has a number $r_c$ with $\sum_cr_c\le C\Lambda\sqrt n$, and by `cell_cases` one of two cases holds.

* All best cores have few bins in the cell: $b_c(s)+2\cdot1\{c\text{ has an observation}\}\le E_c$ with $\lVert E_c\rVert_2\le Cr_c$. Then the same $E_c$ bounds the difference of two best cores, plus the indicator term.
* The cell is a zone with at least $K_0$ units. Then Theorem 8 gives $E'$ with $\lVert E'\rVert_2\le Cr_c$ (`fuzz_sq`), and $r_c\ge\frac12$ (`one_le_root`), so $E_c=E'+2$ is as in the first case.

Every occupied bin in $A$ has its first observation in $V$ or in the interior of a cell. At most two bins with first observation in the interior of a given cell do not lie in it, and none if the cell has no observation. So
$$b_A(s)\le N(V)+\sum_c\bigl(b_c(s)+2\cdot1\{c\text{ has an observation}\}\bigr)\le N(V)+\sum_c\bigl(b_c(s')+E_c\bigr)\le b_A(s')+N(V)+\sum_cE_c .$$
Exchange $s$ and $s'$, and add the errors with the triangle inequality in $L^2$. $\square$

With `armThin` and Chebyshev's inequality: at an end $e$ that is not critical, for every $\delta>0$, there are arbitrarily short arms $A$ with

$$\limsup_nP\bigl(|b_A(s)-b_A(s')|>\delta\sqrt n\text{ for some best cores }s,s'\bigr)\le\delta\tag{1}$$

(`sameArm`). The exceptional set need not be measurable, and $P$ is the outer probability.

## 7. `GapRest`

> **`GapCritical`.** Let $f$ be in the class with `GapEnds`. At each critical end at which $f$ is curved, (1) holds: for every $\delta>0$ there are arbitrarily short arms $A$ with (1).

> **Theorem 10** (`gap_of_arms`). Let $f$ be in the class, and let (1) hold at each end at which $f$ is curved. Then $\bigl(m^+-m^--\sum_kM_k\bigr)/\sqrt n\to0$ in probability.

**Corollary 11.** The conclusion of `GapRest` holds for each density in the class without critical ends (`gapRest_plain`). The condition `GapEnds` is not needed there. `GapCritical` implies `GapRest` (`gapRest_of_critical`).

*Proof of Theorem 10.* Cut the line as for `RestSmall` (`Rest.Cuts`): each curved gap between special points becomes an arm, a window and an arm, and the other pieces are the closed flat intervals $\bar J_k$. The number of pieces does not depend on the lengths of the arms. Let $\eta>0$. Choose arms with (1) for $\delta=\eta$. By Theorem 6 all best cores have the same number of bins in each window, with probability $\to1$. `flat_compare` with Chebyshev's inequality gives, with probability at least $1-\eta$ for large $n$, for every best core $s$ and each $k$:

* (a) $b_{\bar J_k}(s)\le M_k+\eta\sqrt n$;
* (b) there is a best core $s'$ that contains $s$, with new knots only in the open interval $J_k$, and $b_{\bar J_k}(s')\ge M_k-\eta\sqrt n$;
* (c) there is a best core $s'$ with the same knots outside of $\bar J_k$ and $b_{\bar J_k}(s')\le1$.

Take a sample for which all this holds. Let $W(s)$ be the sum of $b_I(s)$ over the arms and windows $I$, and $F(s)$ that over the flat intervals. Then $|W(s)-W(s')|\le C\eta\sqrt n$ for all best cores, and the number of bins of $s$ is $W(s)+F(s)+O(1)$. $C$ and $O(1)$ depend on the number of pieces only. Let $s$ have $m^-$ bins and $t$ have $m^+$ bins.

*Upper bound.* By (a) $m^+-m^-\le W(t)-W(s)+F(t)+O(1)\le\sum_kM_k+C'\eta\sqrt n+O(1)$.

*Lower bound.* By (c), $b_{\bar J_k}(s)\le7$: otherwise the best core in (c) has less than $m^-$ bins, since the knots outside of $\bar J_k$ are the same and only a bounded number of bins meets an end of $\bar J_k$. So $F(s)=O(1)$. Apply (b) to $s$ for $k=1$, to the result for $k=2$, and so on. New knots in $J_k$ do not change the knots in the other $\bar J_i$. So there is a best core $s'$ with $F(s')\ge\sum_kM_k-C\eta\sqrt n$. It has at most $m^+$ bins. So $m^+-m^-\ge W(s')-W(s)+F(s')-O(1)\ge\sum_kM_k-C'\eta\sqrt n-O(1)$.

$\eta$ is as small as we like. $\square$

## 8. Critical ends, on paper

### 8.1 What is used

[TC] is [tame-cuts.md](tame-cuts.md), by another agent. I use these statements and did not check their proofs again.

* **Cells and envelopes** [TC, sections 3, 4]. The piece is filled with cells $R_j$. $N=(nf^2/|f'|)^{2/3}$, $\ell=(f/(n|f'|^2))^{1/3}$, $q_j=\sqrt N$ at the start of a tame cell, $q_j=\sqrt{\kappa_0}$ for a Low cell. The number of bins with first observation in $R_j$ is at most $M_j$ for all best histograms, where $M_j$ depends on the data in $R_j$ only and $\|M_j\|_3\le Cq_j$. On the arms used, $\sup q_j=o(\sqrt n)$ [TC, (3.2)]. A tame cell has $nP(R_j)\in[\frac12Kq_j^2,8Kq_j^2]$, and $f$ varies on it and on its steps by at most the factor $1+CK/q$, $q$ the least value of $\sqrt N$ on the cell. $C$, $K$, $\kappa_0$ are constants.
* **Decoupled units** [TC, Lemmas 5 to 9]. Off an event of probability $o(1)$, a decoupled unit gives a knot that all best histograms share. The probability that $u$ consecutive counted cells have no decoupled unit is at most $Ce^{-cu^{1/16}}$. If the guards are only checked up to a distance of $\sqrt u$ cells, this bound holds with data in the $u$ cells only.
* **Few bins outside the counted cells** [TC, Proposition 2, items 1 to 5]: outside the flat intervals, $o(\sqrt n)$ in $L^2$, for all best histograms.
* The deviation bound [TC, (b), (c)].

A special end is *critical* if it is infinite or a pole, and $t|f'|/f\to1$ there.

**Windows.** [TC] treats the arms between the special points and the windows, with a knot at the window ends. In the whole problem there is none. So extend each arm by a fixed small length $2\rho$ into the window, and count only the cells that start before the first $\rho$ of this. By Theorem 6 every best histogram has a knot in the second $\rho$, with probability $\to1$. So no bin that meets a counted cell goes beyond the end of the extended arm. This is what [TC, Lemma 5] needs there. What is left of the window is still a compact interval in the piece, and it is covered by Theorem 6.

**Poisson samples and fixed $n$.** [TC] has Poisson samples in most places. The guards of a cell are inequalities for $W=N-nP$ on intervals next to the cell. Let $W$ on some of them be too large for the guard, where the interval contains a fixed part of a window, so $nP\ge cn$. By definition of the left guard then $|W|\ge nP/\sqrt N\ge cn/\sqrt{\sup N}$, and this is more than $\sqrt n$ by a factor that tends to $\infty$, since $\sup N=o(n)$. The probability of this for some interval tends to 0, for Poisson samples and for fixed $n$. (The right guards refer to the arm only.) So all other events and envelopes depend on the data outside of fixed parts of the windows. For fixed $n$ the law of these data has a density of at most $C_f$ with respect to the Poisson one [TC, section 11]. So bounds for probabilities and means carry over, with a factor $C_f$.

### 8.2 Integrable $\sqrt{|f'|}$

Call a counted cell $R_j$ *good* for the sample if there are knots $p,q$ in the same piece that all best histograms share, with $p$ to the left and $q$ to the right of $R_j$, such that all best histograms agree between $p$ and $q$. Then all best histograms have the same bins with first observation in $R_j$: such a bin contains a point of $R_j$, and no bin contains $p$ or $q$ in its interior, so it lies between $p$ and $q$.

> **Theorem 12.** Let $f$ be in the class, and let $\sqrt{|f'|}$ be integrable at a critical end $e$. Then (1) holds at $e$, if the statements in 8.1 are correct.

*Proof.* We show that the sum of $M_j$ over the counted cells of the arm that are not good is $o(\sqrt n)$ in mean, up to an event of probability $o(1)$. The bins of two best histograms with first observation in a good cell are the same, and there are $o(\sqrt n)$ bins outside of the counted cells. So this gives (1).

With a large window, $0.9\le\theta\le1.1$ on the arm, where $\theta=t|f'|/f$ and $t$ is the distance to the pole, or $|x|$. Put $\lambda=ntf$. Then $\lambda=\theta N^{3/2}$, $\ell/t=1/(\theta\sqrt N)$, and $\bigl|\frac{d\log\lambda}{d\log t}\bigr|\le0.1$. Let $M$ be a large constant.

*(i) Cells with $q_j<M$, and Low cells.* On them $N\le C_M$, so $nf=N^{3/4}\sqrt{n|f'|}\le C_M\sqrt{n|f'|}$. The number of their bins is at most the number of their observations. This has the mean
$$\int nf\le C_M\sqrt n\int_{\{N\le C_M\}}\sqrt{|f'|}=o(\sqrt n)\qquad(M\text{ fixed},\ n\to\infty),$$
since $\sqrt{|f'|}$ is integrable on the arm, and each point of the arm leaves the set $\{N\le C_M\}$ as $n\to\infty$.

*(ii) Cells with $q_j\ge M$.* Let $u=\lceil q_j^{1/4}\rceil$, and take the next $u$ cells on each side. As long as $t$ has changed by at most the factor 2, $\lambda$ has too, so $q_i\ge c q_j$, the cells are tame, there are no steps, and each cell changes $\log t$ by at most $CK/q_j$. The sum of these changes is at most $CKq_j^{-3/4}$, which is small for large $M$. So this holds for all $2u$ cells, and $f$ varies on them by at most a factor $1+CKq_j^{-3/4}$, less than the factor in Theorem 5.

*Do these cells exist?* Towards the window, yes, because of the extended arm. Towards an infinite end the row stops where $nP(\text{beyond})=1$. If this were among the $u$ cells, then $\lambda\ge cq_j^3$ there, and up to twice the distance, so $nP(\text{beyond})\ge cq_j^3>1$, a contradiction. Towards a pole the row stops at a point with $\lambda\le C\log^2n$. If this is among the $u$ cells, then $q_j\le C\log n$. There are at most $C\log n$ such cells, and the sum of their $M_j$ has a mean of at most $C\log^2n$.

$R_j$ is good if there is a decoupled unit among the $u$ cells on each side, and $|W(p,q)|\le\frac14nP[p,q]$ for all $p,q$ in the middle halves of two different cells of the run. For the second condition $nP[p,q]\ge cKq_j^2$, and [TC, (b)] for the pairs of cells bounds the probability that it fails by $Cu^2e^{-cq_j^2}$. So
$$\Pr(R_j\text{ is not good})\le Ce^{-cq_j^{1/64}},\qquad\mathbb E\bigl(M_j1(R_j\text{ is not good})\bigr)\le\|M_j\|_3\Pr(\cdot)^{2/3}\le C'q_j^{-1/2}\le\frac{C'}Mq_j^{1/2}.$$
On the other hand $\ell\sqrt{n|f'|}=N^{1/4}$, so $\sqrt n\int_{R_j}\sqrt{|f'|}\ge cKq_j^{1/2}$. The sum over all these cells is at most $\frac{C}M\sqrt n\int\sqrt{|f'|}$.

Let first $n\to\infty$ and then $M\to\infty$ in (i) and (ii). The sum over the arm is $o(\sqrt n)$ in mean. $\square$

### 8.3 Critical ends without integrable $\sqrt{|f'|}$

In (i) the number of observations in Low cells is then more than $\sqrt n$. The bins there have a bounded number of observations, and rigidity does not apply. Under the second part of `GapEnds`, [count-gap-heavy-tails.md](../reviews/count-gap-heavy-tails.md), section 4, has a different proof of agreement for infinite ends: almost surely two best histograms with common knots at two observations agree between them if the bins between are occupied. For poles this is in [unbounded-densities-referee.md](../reviews/unbounded-densities-referee.md) (Lemma M\*). The knots of the decoupled units in [TC] are at observations, so this can replace Theorem 5 on the whole critical arm. I did not check these proofs, and I did not check how empty bins are treated there.

## 9. What is open

**In Lean:** `GapCritical`, and `Zone.ArmCritical` for the normal limit at the same ends. Both together give `GapLaw` (`gapLaw_of_critical`). Nothing else is left. In detail, for `GapCritical`:

| Case | Uses |
| --- | --- |
| $\sqrt{\lvert f'\rvert}$ integrable at the end (first part of `GapEnds`) | the zones of section 6, or section 8 |
| only the second part of `GapEnds` | section 8.3: Lemma M, analytic functions of two variables, null sets |

**A way for the first case, not written out.** At a critical end a dyadic shell of probability $p$ with $\lambda=np$ large is a union of a bounded number of zones with about $\lambda^{1/3}$ units, and $\sqrt p$ is of the order of $\int\sqrt{|f'|}$ over the shell. Theorem 8 gives an error of size $\lambda^{1/2}K^{-3/8}\sqrt L$ in each zone, which is small against $\sqrt\lambda=\sqrt{np}$ if $K$ is large against $L^{4/3}$. Shells with $\lambda\le C$ have $\sum\lambda\le\sqrt C\sum\sqrt\lambda$ observations in all, which is $o(\sqrt n)$ since $\sum\sqrt p<\infty$. Between these two cases the logarithm $L$ is in the way, since it contains $\log\frac1p$ and not $\log\lambda$. It comes only from `Long.noLongBin`. `Long.noLongBin_mono` has no logarithm, for bins with both ends in the monotone piece. So one needs in addition that no bin of a best histogram that meets the shell leaves the arm.

**What is not known:** the case of non-analytic densities at critical ends where $\sqrt{|f'|}$ is not integrable. This is excluded by `GapEnds`.
