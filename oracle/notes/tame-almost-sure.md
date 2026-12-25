# The count and the contents of the bins, almost surely

*By an AI agent. Status: for index in $[1,3/2)$ the theorem is proved here and in Lean, for all densities of the class that are not piecewise constant (`sure_total`, `sure_contents`, `sure_ae`, `tame_sure_ae`; no `sorry`, only the usual three axioms). For index above $3/2$, and for $3/2$, section 8 gives a plan only, with the open steps named. The table in section 9 connects the lemmas with the Lean files. Nobody has refereed this note.*

Notation as in [one-formula.md](one-formula.md). $f$ satisfies `Shape` and `LogShape`, $D$ is its domain, $\rho_k$ is the profile, $\theta=d|f'|/f$, and
$$N_k(n)=n\int f\,\rho_k(n\,d f)\,\theta^{1/3}\,dx .$$
$P$ is the law with density $f$, $X=(X_1,\dots,X_n)$ is a sample. *Near fits* are the fits whose loss exceeds the least loss by at most $\tau$. All statements about near fits mean: there is $\tau>0$, which may depend on the sample, such that the statement holds for all near fits. Best histograms are limits of near fits, so this covers all best histograms at once. For a set $S$ let $m(S)$ be the largest number of bins that meet $S$, over the near fits. $a_n\ll b_n$ means $a_n/b_n\to0$.

## 1. The theorem

> **Theorem.** Let the index $p$ of $f$ be in $[1,3/2)$, and let $f'\ne0$ somewhere. Then for each $\varepsilon>0$
> $$\sum_n \Pr\Big(\text{for some best histogram } \Big|\frac{m}{N_0(n)}-1\Big|+\frac1{N_0(n)}\sum_{k\ge1}|m_k-N_k(n)|>\varepsilon\Big)<\infty .$$
> The same holds for the event that there is no best histogram.

By Borel and Cantelli the distance tends to 0 almost surely, whatever the dependence between the samples of different sizes. In particular this holds for one infinite sequence of independent observations. The count is then $m\sim N_0(n)$, and the shares of the bins tend to $\pi_p$ in total variation.

**What this covers.** The contents law for $1\le p<\frac32$ (for $p=1$ this is the sparse law), and in this range the count in the form $m\sim N_0(n)$. The count law with $\int(f|f'|)^{1/3}<\infty$ and the scale $n^{2/3}$ is **not** covered, because that integral is infinite when $p<\frac32$. The contents law for $p\ge\frac32$ is not covered either, except for the densities in $H^1[0,1]$ of [almost-sure-lean.md](almost-sure-lean.md).

**The centre costs nothing.** The formula holds in probability for all densities of the class (`Total.total_law`). Suppose that for each $\varepsilon$ there are numbers $T_n>0$ such that $|m/T_n-\gamma|\le\varepsilon$ and $\sum_k|\text{share}_k-q_k|\le\varepsilon$ hold with summable failure probabilities, with fixed $\gamma>0$ and a probability $q$. For large $n$ there is a sample for which this and the formula in probability both hold. So the numbers $\gamma T_n/N_0(n)$ and $N_k(n)/N_0(n)$ are within $O(\varepsilon)$ of $1$ and $q_k$, and the theorem follows (`sure_holds_of`). So any scale $T_n$ will do, and it may depend on $\varepsilon$.

Call a sequence of events *rare* if its probabilities are at most $Cn^{-2}$ for large $n$, with $C$ not depending on $n$. Finite unions of rare sequences are rare. In the proof a union of at most $n$ events with probability at most $n^{-3}$ each is rare too.

## 2. Two tools

**Lemma 1 (from probability one quarter to almost one).** Let $A\subset\mathbb R^n$ have $\Pr(X\in A)>\frac14$. For $t\ge0$ the probability that $X$ differs from each point of $A$ in at least $t$ coordinates is at most $4e^{-t^2/n}$. So if a function $S$ changes by at most $b$ when one observation changes, and $\Pr(S>a)<\frac34$, then $\Pr(S>a+tb)\le 4e^{-t^2/n}$.

*Proof.* For compact $K\subset A$ let $\delta(X)$ be the number of coordinates in which $X$ must be changed to reach $K$. It changes by at most 1 with one observation. By the bounded difference inequality $E e^{s(\delta-E\delta)}\le e^{ns^2/8}$ for all real $s$. As $\delta=0$ on $K$, this with $-s$ gives $\Pr(K)e^{sE\delta}\le e^{ns^2/8}$. Multiply by the bound for $+s$: $E e^{s\delta}\,\Pr(K)\le e^{ns^2/4}$. Markov with $s=2t/n$ gives $\Pr(\delta\ge t)\le e^{-t^2/n}/\Pr(K)$. Let $\Pr(K)\uparrow\Pr(A)$. For the second part take $A=\{S\le a\}$. $\square$

With $t=\sqrt n\log n$ the bound is $4e^{-\log^2 n}$, so it is rare. The price is $b\sqrt n\log n$. All numbers of bins below are of order $n^{1/p-o(1)}\gg n^{2/3}$, so a statistic with $b\le n^{1/8}$ loses nothing. No measurability, no independence between the terms of $S$, and no moments are needed.

**Lemma 2 (independent windows).** Let $J_1,\dots,J_K$ be disjoint intervals, let $N_i$ be the number of observations in $J_i$, and let $T_i\in[0,b]$ be a function of the observations in $J_i$ (their number and values). Suppose $E(T_i\mid N_i=k)\le \mu_i(k)$ for each $k$. Then for $t\ge0$
$$\Pr\Big(\sum_i T_i\ge\sum_i\mu_i(N_i)+t\Big)\le e^{-2t^2/(Kb^2)} .$$

*Proof.* Condition on which observations lie in which window. Then the parts of the sample in the windows are independent, and the part in $J_i$ consists of $N_i$ independent observations from the conditional law. Apply Hoeffding's inequality and integrate. $\square$

## 3. The windows with $\varepsilon\le n\,d f\le M$

Here the law of large numbers in probability (`Lln.core`) is made almost sure. Let the window hold $\Lambda\ge n^{5/8}$ expected observations. (In the case $1<p<3/2$ it holds $A_n\cdot$const, and $A_n\ge n^{1/p'}$ for each $p'>p$ and large $n$.) Use the coordinate in which the points have density one, and cut it into stretches of a fixed length $L$. In probability the proof has two events, `Inside` and `Outside`. They say:

1. the sum over the stretches of (number of points)$^2$ is at most a constant times the number of stretches,
2. the number of *bad* stretches is at most $\theta$ times the number of stretches; bad is a property of the points in the stretch,
3. the sum over the stretches of $Z_j$ (bins with $k$ points in the best list in stretch $j$, a function of the points in $j$) is close to its mean,
4. few stretches fail to have *guards*: at each site $b$ and for all $m\ge s$ there are at most $\frac32m+20$ points in $(b-m-1,b]$, and similarly on the right,
5. some fixed sets of small length hold few points.

Statement 5 already has an exponential bound. The other four concern sums $S=\sum_j g_j$. Let $R=\lceil 40\log n\rceil$ and let *Quiet* be the event that the guard condition holds at all integer sites for all $m\ge R$. Its complement has probability at most $n\,(9/10)^R\le n^{-3}$. On *Quiet* each stretch has at most $c=\frac32R+20$ points. So on *Quiet* nothing changes if in 1 and 3 the terms are cut off at $c^2$ and $c$, and if in 4 only $m<R$ is asked. After this change

- the terms are between 0 and $c^2$,
- each term depends on the points within distance $R+O(1)$ of the stretch, so a point is seen by at most $O(R)$ terms.

So one observation changes $S$ by $O(\log^2n)$ at most. The proof in probability, with half the constants, shows that each statement holds with probability at least $\frac14$ for large $n$. By Lemma 1 it holds off a rare event, with an extra error $O(\sqrt n\log^3 n)\ll n^{5/8}$. The rest of the proof (`one_sample`) is about one sample. This gives:

**Proposition 3.** For each $k\ge0$ and $\eta>0$, off a rare event the number of bins with $k$ observations in the window is within $\eta\Lambda$ of its formula, for all near fits.

The step from the law with an error (functions $e_k$ close to $\rho_k$) to $\rho_k$ needs no probability. The laws for $e_k$ and for $\rho_k$ hold together for at least one sample, so the integrals of $e_k$ and $\rho_k$ differ by at most $2\eta\Lambda$.

## 4. A flat piece with many observations

A *flat piece* is an interval $J$ where $f$ is positive, $C^1$, monotone, with values in a ratio of at most 2. Put $\nu=nP(J)$. The bound in the mean, `flat_piece`, is $C\nu^{2/3}$ with a universal $C$. Its proof gives more: the majorant is a function $U_J$ of the observations in $J$ only, and
$$E(U_J\mid N_J=k)\le C\Big(k^{2/3}+1+\frac{(k-\nu)^2}{\nu^{2/3}}\Big)\qquad(\nu\ge1).\tag{1}$$

**Proposition 4.** For each $\kappa>\frac23$ there are $C,c>0$ such that $\Pr(m(J)>C\nu^{\kappa})\le Ce^{-\nu^{c}}$ for all flat pieces $J$ with $\nu\ge1$, all densities, and all $n$.

*Proof.* Let $\mathcal K$ be the set of the exponents $\kappa$ for which this is true. If $\kappa\in\mathcal K$ then $[\kappa,\infty)\subset\mathcal K$. And $1\in\mathcal K$, since $m(J)\le N_J$ and $\Pr(N_J>4\nu)\le e^{-\nu}$.

*Step.* Let $\kappa\in\mathcal K$, $\kappa>\frac23$, and $0<a<1/(2\kappa-\frac13)$. We show $\kappa'=1-\frac a3\in\mathcal K$. Note $a<1$. Cut $J$ into $K=\lceil\nu^{1-a}\rceil$ intervals $J_i$ of equal length. They are flat pieces, and $\nu_i=nP(J_i)$ is between $\frac14\nu^a$ and $2\nu^a$. By $\kappa\in\mathcal K$, off an event with probability $KCe^{-(\nu^a/4)^c}$ we have $m(J_i)\le b:=C(2\nu^a)^\kappa$ for all $i$. So then $m(J_i)\le T_i:=\min(U_{J_i},b)$. By Chernoff, $|N_i-\nu_i|\le\nu_i^{2/3}$ for all $i$, off an event with probability $2Ke^{-c\nu^{a/3}}$. Then by (1) the conditional means of the $T_i$ are at most $C'\nu^{2a/3}$ each. Lemma 2 with $t=K\nu^{2a/3}$ gives
$$m(J)\le\sum_i m(J_i)\le(C'+1)K\nu^{2a/3}\le C''\nu^{1-a+2a/3}=C''\nu^{\kappa'}$$
off an event with probability $\exp(-2K\nu^{4a/3}/b^2)=\exp(-c'K\nu^{a(4/3-2\kappa)})$. The exponent of $\nu$ is $1-a(2\kappa-\frac13)>0$. This proves the step.

*End.* Let $\kappa^*=\inf\mathcal K$ and suppose $\kappa^*>\frac23$. For $\kappa\downarrow\kappa^*$ and $a\uparrow1/(2\kappa-\frac13)$ the exponent $\kappa'$ tends to $1-\frac1{6\kappa^*-1}$. This is less than $\kappa^*$, because $(1-\kappa^*)(6\kappa^*-1)<1$ is the same as $(3\kappa^*-2)(2\kappa^*-1)>0$. This contradicts the choice of $\kappa^*$. $\square$

So the bound in the mean improves itself, by independence and subadditivity alone. The first exponents, for $a$ at the limit, are $1,\ 0.8,\ 0.737,\ 0.708,\dots$

## 5. All other places

Fix $\kappa\in(\frac23,1]$ with $\kappa(\frac p2+\frac34)<1$. This is possible for $p<\frac32$, and then also $\kappa p<1$. Let $T$ be a measurable set and $M\ge0$. A set $S$ has the **price** $c$, with support $T$ and weight $M$, if there is a function $U\ge0$ of the sample such that

1. $EU\le c$,
2. $m(S)\le U$ off an event with probability at most $n^{-2}M\,P(T)$,
3. if one observation moves from $x$ to $y$, then $U$ grows by at most $n^{1/8}M(1_T(x)+1_T(y))$.

All three bounds add. For disjoint supports the weight does not grow, whatever the number of the sets. This is the reason to measure the failure by the mass. For arbitrary supports the weights add, so this may be done only a fixed number of times.

- *A set $S$ with $nP(S)=\nu$* has the price $\nu$, with weight 1: $U$ is the number of observations in $S$, and nothing fails.
- *A flat piece with $\nu\le n^{1/8}$* has the price $C\nu^{\kappa}$. Let $V$ be the majorant of (1), $N$ the number of observations in the piece, and $U=\min(V^+,2n^{1/8})+(N-2n^{1/8})^+$. If $V$ is cut off then $m\le N\le U$. So nothing fails. The mean of the first part is at most $C\nu^{2/3}$ for $\nu\ge1$, and that of the second is small. For $\nu<1$ use the number of observations.
- *A flat piece with $\nu>n^{1/8}$* has the price $C\nu^{\kappa}$: take a constant $U$. By Proposition 4 the failure is at most $Ce^{-\nu^c}\le n^{-3}\le n^{-2}P(S)$ for large $n$.

So each flat piece has the price $C\nu^\kappa$, with itself as support and the weight 3 (`flat_price`).

**Lemma 5.** If $S_n$ has the price $c_n$ with a fixed weight, then $m(S_n)\le4c_n+n^{16/25}$ off a rare event.

*Proof.* By Markov $U\le4c_n+1$ with probability at least $\frac12$. Lemma 1 with $b=2Mn^{1/8}$ and $t=\sqrt n\log n$ gives the extra term $2Mn^{5/8}\log n+1\le n^{16/25}$. The failure in 2 is at most $Mn^{-2}$. $\square$

*A short interval.* If $f$ is positive, $C^1$, monotone and at most $B$ on an interval of length $\ell$, cut it at the levels $B2^{-j}$. The level $j$ is a flat piece with $\nu_j\le2^{-j}Q$, $Q=n\ell B$. So the price of the interval is $CQ^{\kappa}$, by a geometric sum (`few_price`).

*The arms.* In the coordinate $u=\pm\log|x-z|$ of an end, with $\psi(u)=|x-z|f$, the shell $[u,u+\log2]$ is such a short interval with $Q\le C n\psi(u)$. So the part $a<u\le V$ of the arm has the price
$$C\sum_{k:\,a+k\log2\le V}(n\psi(a+k\log 2))^{\kappa}\tag{2}$$
(`part_price`). At a leading end $\psi$ is regularly varying with exponent $-p$, and $n\psi(A_n)=1$. By the choice of $\kappa$ the sum with $V=2vA_n$ is at most $C(2v)^{\beta}A_n$, $\beta=1-\kappa(\frac p2+\frac34)>0$. The part $u\ge A_n/v$ has mass $nP\le Cv^{(p-1)/2}A_n$, and this is its price (`lead_price`). At the other ends $\psi\le Cu^{-q}$ with $q>p$, where we may take $\kappa q<1$. The same sum with $V=n^{1/q}$ and the mass beyond $V$ give $Cn^{1/q}\ll A_n$ (`other_price`).

*The rest* is a bounded part of the line, without the arms. By compactness it is a finite union of short intervals and of sets with no mass. Its price is $Cn^{\kappa}\ll A_n$ (`cheap_rest`), because $n^{1/p'}\le A_n$ for each $p'>p$ and large $n$.

**Proposition 6.** There is $d(v)\to0$ $(v\to0)$ such that for each $v$, off a rare event, at most $d(v)\sum_iA_{i,n}$ bins meet the complement of the windows $2vA_{i,n}<u<A_{i,n}/v$ of the leading ends $i$, for all near fits.

*Proof.* Add the prices of finitely many sets and use Lemma 5. Note $n^{16/25}\ll A_n$. $\square$

## 6. End of the proof for $1<p<\frac32$

This is the argument of `law_of_window` and `low_count`. Given $\varepsilon$, choose $v$ so small that $d(v)$ and the difference between $\int_{2v}^{1/v}\rho_k(w^{-p})w^{-p}dw$ and its limit are small, for $k\le K$ with $K$ large. On the windows use Proposition 3 for $k\le K$. Outside use Proposition 6. All failures are rare, and there are finitely many. On the good event the deterministic lemma `good` gives the distance at most $\varepsilon$ for all best histograms. Fits have the links to best histograms almost surely (`Finite.ae_links`), and a best histogram exists then. $\square$

## 7. Index 1

Here the notation is that of [sparse-lean.md](sparse-lean.md). The deterministic part of that proof is used as it is. Fix $e\le\frac1{50}$. For small $\delta$ take at each end of index 1 the *far region* $u>v_n$, where $n\psi(v_n)=\delta$. Let $Y_n$ be its expected number of observations. Then $Y_n\ge n^{\beta}$ for each $\beta<1$ and large $n$, $Y_n/n\to0$, and $v_n/Y_n\to0$. In the coordinate $V$ the observations in the region are points in $(0,Y)$ with density one.

**Proposition 7.** For each $\varepsilon>0$ there is a $\delta$ such that, off a rare event, for all near fits
$$\sum_{k\ge1}\Big|\#\{\text{bins with $k$ observations that end in the region}\}-\tfrac{\sqrt e}2\,\text{sparse}_k\,Y_n\Big|\le\varepsilon Y_n .$$

*Proof.* By Lemma D8 there the bins of a near fit agree with the greedy bins, except for at most twice the number of points in blocks that are not calm. That lemma needs two things of the sample: there are no ties, and $|n\hat P(a,b]-nP(a,b]|\le4n^{2/3}$ for all $a<b$. The second fails with probability at most $4n^{1/3}e^{-2n^{1/3}}$. So two bounds remain. In both of them $e$ is a small multiple of $\varepsilon$, and with them the error is at most $22eY$.

(a) *The loose points* (`loose_rare`). In probability there are at most $4eY$ points in blocks that are not calm. The probability of failure is at most $e+o(1)\le\frac12$. A block $j$ is calm if conditions on the blocks $j$, $j+1$, $j+2$ hold. The conditions with long range are bounds $\frac32a+B$ to the left and $K+2a$ to the right for the number of points within distance $a$. Ask them only for $a\le R=\lceil40\log n\rceil$, and cut the number of points of each block off at $\frac32R+20$. This statistic is at most the former one. One observation is seen by $O(R)$ blocks, so the statistic changes by $O(R^2)$, and by Lemma 1 it is at most $4eY+O(\sqrt n\log^3n)$ off a rare event. This is at most $\frac92eY$, as $Y\ge n^{9/10}$. On *Quiet* (section 3) it differs from the number of loose points by at most $\frac32R+20$: the conditions for $a>R$ hold anyway if $B\ge20$ and $R\ge43$, no block has more than $\frac32R+20$ points, and only the first block is not counted in the statistic.

(b) *The greedy bins* (`typical_rare`, `greedy_rare`). For exponential gaps the lengths and the sizes of the greedy bins are independent and identically distributed, with an exponential moment. By Chernoff the sum of the first $N$ lengths and the number of bins with $k$ observations among the first $N$ are within $\eta N$ of their means, off an event with probability $2q^N$, $q<1$. Use this for $N=\lfloor(m^{-1}-\eta)T\rfloor$ and $N=\lfloor(m^{-1}+\eta)T\rfloor+1$, where $m=2e^{-1/2}$ is the mean length and $T=(1-e)Y$. As the counts are monotone in $N$, the counts up to $T$ are within $O(\eta)T$ of their values, off an event with probability $Ce^{-cT}$. A probability for the sample in $(0,T]$ is at most a constant times that for exponential gaps (`sample_le`). So the failure has probability at most $Ce^{-cn^{9/10}}$. $\square$

*The other places.* They have the price $o(\sum Y_i)$. For the ends of index above 1 and for the bounded part this is in section 5, with $\kappa=\frac34$: the prices are powers of $n$ with an exponent less than 1. The part $a<u\le v_n$ of an end of index 1 has the price (2). There $u^{5/4}\psi(u)$ increases, so $n\psi(u)\le\delta(v_n/u)^{5/4}$. As $\frac54\cdot\frac34<1$, the sum is at most $32\,\delta^{3/4}v_n$, and $v_n\ll Y_n$ (`far_regions`). Now Lemma 5 applies.

So off a rare event the number of bins is within $O(\varepsilon)$ of $\frac{\sqrt e}2\sum Y_i$, relatively, and the shares are within $O(\varepsilon)$ of $\text{sparse}_k$ in total variation (`one_sure`). With $T_n=\sum_iY_{i,n}$, which depends on $\delta$ and so on $\varepsilon$, the remark on the centre in section 1 gives the theorem for $p=1$ (`one_holds`). $\square$

## 8. The other densities: plan

These parts are not proved here.

**Finite integral $\int(f|f'|)^{1/3}<\infty$ (count and contents, scale $n^{2/3}$).** There are three steps.

1. *The pieces with $\nu\le n^{1-c}$.* No sharp bound is needed for one piece. By Proposition 4 cut the $U_J$ off at $\nu^{\kappa}$. Lemma 2 gives for the sum over disjoint pieces the mean $C\sum\nu_i^{2/3}$ plus $(\sum\nu_i^{2\kappa})^{1/2}\log n\le(n^{(1-c)(2\kappa-2/3)}\sum\nu_i^{2/3})^{1/2}\log n\ll n^{2/3}$, if $\kappa$ is close to $\frac23$.
2. *The pieces with $n^{1-c}<\nu\le\delta n$.* Here one needs
   > (S) $\Pr(m(J)>C\nu^{2/3})\le C_r\nu^{-r}$ for all $r$, with a universal $C$, for flat pieces.

   Proposition 4 loses a power $\nu^{\kappa-2/3}$, because each cut costs a constant and $\nu^{2/3}$ is not linear in $\nu$. What exists in Lean: all moments of the majorant $V$ of the thin bins have the right size, $EV^r\le C_r\nu^{2r/3}$ (`thin_majorant_moments`, `thin_majorant_tail`). This is not (S), because Markov at the level $C\nu^{2/3}$ only gives a constant probability. What is missing is that $V$ is concentrated. The route I would try: with the scale $T=\nu^{1/3}$ of the *whole* piece, write a bound for $V$ as a sum of local block sums, about $T$ of them up to logarithms, each at most $T\nu^{\epsilon}$ off a rare event. Hoeffding gives the deviation $T^{3/2+\epsilon}\ll T^2$. One must check the cost to combine the runs of different blocks, and a tail bound for the loss of the fit that is compared. I have not checked this, and this is the doubtful step.
3. *Finitely many macroscopic windows.* The theorem for $H^1$ densities on $[0,1]$ (`AlmostSure/Upgrade.lean`) must be applied to the conditional density of a window, with a random number of observations, and with a comparison at both ends of the window. It is stated as "almost surely for all large $n$". Its proof seems to have summable failure probabilities inside, so a complete version should be possible, but I have not extracted it.

Lemma 1 for the count itself, or for a least loss with a price per bin, does not give this case: one observation can change $n$ times the least loss by a constant, so the error is $\sqrt n$, and the whole of this quantity is only of order $n^{1/3}$.

**Index 3/2 with an infinite integral.** The scale is $n^{2/3}$ times a slowly varying factor that tends to infinity. The cells with $n\,d f\ge\Lambda$ have few observations compared with $n$, but the proof in probability compares whole near fits on a cell. To use Lemma 1 or 2 one needs that "the cell is good" is a property of the observations in a neighbourhood of the cell. I do not have a proof of this.

## 9. Lemmas, Lean, and estimates

All files are in `oracle/lean/TameBins`, 22 files with 5300 lines. The names are in `TameBins.Sure`.

| Statement | Lean | Status |
|---|---|---|
| Summable failure, transfer, Borel and Cantelli for every coupling | `AllBut`, `Surely`, `AllBut.ae`, `ae_tendsto` in `SureInterface` | proved |
| Lemma 1 | `lift` in `SureBlow` | proved |
| Lemma 2 | `window_hoeffding` in `SureSplit` | proved |
| Rates | `SureRates` | proved |
| Proposition 3 | `SureLlnStat`, `SureLlnRows`, `core` in `SureLln`, `window_sure` in `SureLow` | proved |
| The bound (1) | `flat_local` in `SureFlat` | proved |
| Numbers of observations in blocks | `tally_dev` in `SureCount` | proved |
| Proposition 4 | `SureWeak`, `weak_all` in `SureWeakStep` | proved |
| Prices and Lemma 5 | `Price`, `Price.allBut` in `SurePrice` | proved |
| Price of flat pieces and short intervals | `flat_price` in `SureFew`, `few_price` in `SureFewMain` | proved |
| Prices of arms and of the rest | `part_price`, `lead_price`, `other_price`, `cheap_rest` in `SureTails` | proved |
| Proposition 6 | `rest_price` in `SureLow` | proved |
| The centre (section 1) | `sure_holds_of` in `SureMain`, `surely_center` in `SureFinal` | proved |
| Theorem for $1<p<\frac32$ | `low_sure`, `sure_holds` in `SureMain` | proved |
| Loose points, part (a) | `loose_rare` in `SureLoose` | proved |
| Greedy bins, part (b) | `typical_rare` in `SureGreedy`, `greedy_rare` in `SureSparse` | proved |
| Proposition 7 | `sure_frame` in `SureSparse` | proved |
| The other places for $p=1$ | `far_regions` in `SureOne` | proved |
| Theorem for $p=1$ | `one_sure`, `one_holds` in `SureOne` | proved |
| Theorem for $1\le p<\frac32$ | `sure_total`, `sure_contents`, `sure_ae`, `tame_sure_ae` in `SureOne` | proved |
| Finite integral, step 1 | none; from `weak_all` and `window_hoeffding` | about 150 lines |
| Finite integral, step 2, (S) | none | about 400 lines, if the route works |
| Finite integral, step 3 and the end | none | about 500 lines |
| Index $\frac32$ with infinite integral | none | no proof |

`tame_sure_ae` is for densities that are definable in an o-minimal structure with the exponential function. The other theorems are for `Shape` and `LogShape`.
