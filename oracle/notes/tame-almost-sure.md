# The count and the contents of the bins, almost surely

*By an AI agent. Status: proved here and in Lean for all densities of the class that are not piecewise constant and have an index other than $3/2$, and for index $3/2$ if $\int(f|f'|)^{1/3}<\infty$ (`sure_count_law`, `sure_total_all`, `sure_contents_all`, `sure_all_ae`, `tame_all_ae`; no `sorry`, only the usual three axioms). Index $3/2$ with an infinite integral is open, see section 8.7. The table in section 9 connects the lemmas with the Lean files. Nobody has refereed this note.*

Notation as in [one-formula.md](one-formula.md). $f$ satisfies `Shape` and `LogShape`, $D$ is its domain, $\rho_k$ is the profile, $\theta=d|f'|/f$, and
$$N_k(n)=n\int f\,\rho_k(n\,d f)\,\theta^{1/3}\,dx .$$
$P$ is the law with density $f$, $X=(X_1,\dots,X_n)$ is a sample. *Near fits* are the fits whose loss exceeds the least loss by at most $\tau$. All statements about near fits mean: there is $\tau>0$, which may depend on the sample, such that the statement holds for all near fits. Best histograms are limits of near fits, so this covers all best histograms at once. For a set $S$ let $m(S)$ be the largest number of bins that meet $S$, over the near fits. $a_n\ll b_n$ means $a_n/b_n\to0$.

## 1. The theorem

> **Theorem.** Let $f'\ne0$ somewhere, and let the index $p$ of $f$ be different from $3/2$, or let $\int(f|f'|)^{1/3}<\infty$. Then for each $\varepsilon>0$
> $$\sum_n \Pr\Big(\text{for some best histogram } \Big|\frac{m}{N_0(n)}-1\Big|+\frac1{N_0(n)}\sum_{k\ge1}|m_k-N_k(n)|>\varepsilon\Big)<\infty .$$
> The same holds for the event that there is no best histogram.

By Borel and Cantelli the distance tends to 0 almost surely, whatever the dependence between the samples of different sizes. In particular this holds for one infinite sequence of independent observations. The count is then $m\sim N_0(n)$, and the shares of the bins tend to $\pi_p$ in total variation.

**What this covers.** The contents law for each index $p\ne\frac32$: the sparse law for $p=1$, the laws $\pi_p$ for $1<p<\frac32$, and the Borel law for $p>\frac32$. The count in the form $m\sim N_0(n)$ in the same cases. The count law with the scale $n^{2/3}$, that is $m\sim\kappa n^{2/3}\int(f|f'|)^{1/3}$, whenever this integral is finite. For these densities `LogShape` is not needed, and $p=\frac32$ is allowed. Not covered is only $p=\frac32$ with an infinite integral. Sections 3 to 7 are the proof for $1\le p<\frac32$, and section 8 is the proof for a finite integral.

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

## 8. Finite integral

In this section $I=\int(f|f'|)^{1/3}<\infty$ and $f'\ne0$ somewhere. The scale is $T=n^{2/3}$. In probability the number of bins divided by $T$ tends to $\kappa I$, and the shares tend to the Borel law $\beta$ (`Finite.likely`). `Shape` is enough here, `LogShape` is not used.

> **Theorem 2.** For each $\varepsilon>0$, off a rare event there is a best histogram, and all best histograms have $|m/T-\kappa I|\le\varepsilon$ and $\sum_k|m_k/m-\beta_k|\le\varepsilon$.

The idea: a compact window splits into many blocks. What a best histogram does in a block is, up to few bins, a best solution of a problem on the block, which depends only on the observations in the block. So the greatest possible number of bins in the window is close to a sum of independent variables, and this sum is close to a number. The same holds for the greatest possible value of each sum over the bins. The number is known from the law in probability. The rest of the line has few bins.

One argument gives the number and the contents. For a weight $g$ on the sizes $1,2,\dots$ with $|g|\le1$ and a list $c$ of contents let $g(c)=\sum_{m\in c}g(m)$. The weights $\pm1$ give the number of bins, and $\pm1_{\{k\}}$ gives the number of bins with $k$ observations.

### 8.1 Sums of local numbers

**Lemma 8.** Let $J_1,\dots,J_M$ be disjoint intervals. Let $W_i\ge0$ be a function of the observations in $J_i$, and let $EW_i^k\le A_ks_i^k$ in the Poisson model with $n$ expected observations. Let $\lambda>0$, $V\ge\lambda^2\sum s_i^2$ and $c=\sum_iE\min(W_i,\lambda s_i)$. For $n$ observations and $t\ge0$
$$\Pr\Big(\Big|\sum_iW_i-c\Big|\ge t\Big)\le C\sqrt n\Big(MA_k\lambda^{-k}+2e^{-t^2/(2V)}\Big),$$
where $C$ depends on $f$ only. Also $c\le(1+A_2)\sum_is_i$.

*Proof.* In the Poisson model the $W_i$ are independent. By Markov all $W_i$ are at most $\lambda s_i$, except with probability $MA_k\lambda^{-k}$. Hoeffding's inequality for $\min(W_i,\lambda s_i)$ gives the second term. An event has for $n$ observations at most $C\sqrt n$ times its probability in the Poisson model (`outer_transfer`). The last claim follows from $w\le s+w^2/s$. $\square$

**Corollary.** Let $\rho,A,\theta>0$. If $M\le n$, $s_i\le n^{-\rho}T'$ and $\sum s_i\le AT'$ for some $T'>0$, then the deviation is at least $\theta T'$ with probability at most $n^{-3}$, for $n\ge n_0(f,\rho,A,\theta,(A_k))$. (Take $\lambda=n^{\rho/4}$, $V=An^{-\rho/2}T'^2$ and $k\ge20/\rho$.) Here $n_0$ does not depend on the intervals and on $T'$.

### 8.2 The envelope

Let $\varphi/4\le f\le\varphi$ on $[a,b]$, with slope at most $S$ and $S(b-a)\le8\varphi$. Put $\nu=n\varphi(b-a)$, $\delta=S(b-a)/\varphi$, and let $K=(\nu\delta^2)^{1/3}$ be the number of local units. `Envelope.zonePoisson` gives a function $Z$ of the observations in $[a,b)$ with $EZ^k\le A_ks^k$, $s=\sqrt{(1+K)\nu}$, if $(1+K)\nu\ge1$ and $k\ge2$. The $A_k$ are absolute. For almost every sample $Z$ bounds the number of occupied bins between any two knots in $[a,b]$ of each best histogram, for each domain that contains $[a,b]$. It also bounds this number for the best partitions of $[a,b)$ itself.

**Lemma 9.** Almost surely at most $Z+2$ bins of a near fit meet $[a,b)$.

*Proof.* A sample has only finitely many lists of contents. So for small $\tau$ each near fit has the contents of a best histogram, and the bins that meet a set are determined by the contents and the ranks of the observations. The contents of a best histogram are attained by a list $s$ of knots with the least loss, where a knot at an observation may count it to the left or to the right (`Gap.exists_core`). At most two of the bins of $s$ that meet $[a,b)$ are not between two knots in $[a,b]$, and at most $Z$ are. $\square$

### 8.3 Flat pieces, with the exact exponent

**Proposition 10.** There is an absolute $C$ with the following property. Let $f$ be flat on $J=[u,u+w)$ as in section 4, and also convex or concave there. Let $0<\theta\le1$ and $|f(u+w)-f(u)|\le\theta^3f(u)$, and let $\nu=nP(J)\ge n^{1/8}$ and $n\ge n_0(f,\theta)$. Then
$$\Pr\big(m(J)>C\theta\nu^{2/3}\big)\le 3n^{-3}.$$

For $\theta=1$ the condition on $f(u+w)$ holds for every flat piece.

*Proof.* Let $\varphi=2f(u)$ and $\mu=n\varphi w$, so $\nu\le\mu\le4\nu$. Cut $J$ into $M=\lceil\mu^{1/5}\rceil+2$ blocks of the same length $\ell$. For the first and the last block use Proposition 4 with $\kappa=\frac7{10}$: each has at most $C(4\mu^{4/5})^{7/10}\le\theta\mu^{2/3}$ bins, off an event of probability $n^{-3}$. Let $\Delta_i$ be the change of $f$ over block $i$. Since $f$ is convex or concave, the slopes of all chords in an inner block $i$ lie between $\Delta_{i-1}/\ell$ and $\Delta_{i+1}/\ell$. So the block has slope at most
$$S_i=\frac1\ell\Big(|\Delta_{i-1}|+|\Delta_{i+1}|+\varphi\frac{\theta^3}M\Big).$$
Put $\delta_i=S_i\ell/\varphi$. Since $f$ is monotone, $\sum_i|\Delta_i|\le\theta^3f(u)$, so $\sum_i\delta_i\le2\theta^3$. Also $\delta_i\ge\theta^3/M$, so $\delta_i^{1/3}\le\delta_i\,(M/\theta^3)^{2/3}$. With $\nu_i=\mu/M$ observations in each block
$$s_i\le\sqrt{\nu_i}+\nu_i^{2/3}\delta_i^{1/3},\qquad\sum_is_i\le\sqrt{M\mu}+\mu^{2/3}\theta^{-2}\sum_i\delta_i\le\sqrt{M\mu}+2\theta\mu^{2/3}\le3\theta\mu^{2/3}.$$
Also $s_i\le3\nu_i^{2/3}\le3\mu^{8/15}\le n^{-1/120}\mu^{2/3}$. Now use Lemma 9 and the corollary of Lemma 8 with $T'=\mu^{2/3}$. The $2M$ extra bins are at most $\theta\mu^{2/3}$. $\square$

In the first version of this note the exact exponent was the doubtful step. It holds for convex and concave pieces. In the class `Shape` all pieces are of this kind, up to finitely many points.

**Corollary.** (a) An interval on which $f$ is constant and positive meets at most $\theta T$ bins, off a rare event, for each $\theta>0$. (b) An interval of length $l$ on which $f$ is smooth, positive, monotone and at most $M$ has a price $C_f(nlM)^{2/3}$ in the sense of section 5.

*Proof.* (b) For a flat convex or concave piece with $\nu\ge n^{1/8}$ the price is a constant, by Proposition 10 with $\theta=1$. For $\nu\le n^{1/8}$ it is the one of section 5. The proof of section 5 with dyadic levels gives intervals on which $f$ is convex or concave. In general cut the interval at the points where $f$ may stop to be convex or concave. Their number depends on $f$ only. (a) Use Proposition 10 with small $\theta$ in the middle, and (b) for two short pieces at the ends. $\square$

### 8.4 The rest of the line

`exhaust_goal` gives for each $\eta>0$: finitely many disjoint compact windows near which $f$ is $C^1$ with $f>0$ and $f'\ne0$, finitely many flat intervals, and a sequence of intervals $S_k$ as in (b) with $f\le M_k$ on $S_k$ and $\sum_k(|S_k|M_k)^{2/3}\le\eta$. They cover almost all of the density.

**Proposition 11.** There is a $C_f$ such that, off a rare event, at most $C_f\eta T$ bins meet $R=\bigcup S_k$.

*Proof.* Each $S_k$ has the price $C(n|S_k|M_k)^{2/3}$ with a weight on $S_k$. For given $n$ take finitely many $S_k$ such that the others have at most one expected observation outside of these. Take a smallest part of this finite set with the same union. Then each point lies in at most two of the intervals: if three intervals have a common point, the one that begins first and the one that ends last cover the third. So the weights add up to at most twice one weight, and $R$ has the price $C\eta T+1$ with a bounded weight. Use Lemma 5. $\square$

### 8.5 Blocks

A *block* for $n$ and $\rho>0$ is an interval $[a,b]$ with $P([a,b])\le\frac12$ on which $\varphi/4\le f\le\varphi$, $f$ is monotone with slopes between $s$ and $8s$, and such that there are $K\ge n^\rho$ local units, the logarithmic factor in `side` is at most $n$, and $\sigma=\sqrt{(1+4K)\,n\varphi(b-a)}\le n^{-\rho}T$.

For a block and a weight $g$ let $W$ be the greatest value of $g(c)$ over the contents $c$ of the best partitions of $[a,b)$. This is a measurable function of the observations in the block, and $|W|\le Z$ with the envelope $Z$ of the block. (In Lean `top` is defined through partitions with nearly least loss. These sets of contents are measurable, and they are constant for small excess.)

**Lemma 12.** Let $n$ be large, and let finitely many blocks with disjoint interiors and a sample be given. Let $h$ be $K^{1/8}$ local units. Suppose that in both end parts of each block, of length $3h$ each, there is a cut in the middle third, and each best histogram has a knot in both outer thirds. Let $Y,Y'$ be the envelopes of the two end parts. Let $E=\sum(4(Y+Y')+3)$, summed over the blocks, and let $y$ be a bound for the number of bins of the best histograms that meet the complement of the blocks. Then
$$g(c)\le\sum W+E+y\ \text{ for all best } c,\qquad g(c)\ge\sum W-E-y\ \text{ for some best } c.$$

*Proof.* Consider one block, and a best histogram $s$. A best partition of the block and $s$ can both be changed inside the end parts, without a change of the loss, so that they have the same two cuts as knots (this is the meaning of a cut, `Gap.Cuts`). Between the two cuts the parts are now solutions of the same problem and may be exchanged. The bins in the end parts number at most $Y+Y'$ for each of the lists. This gives two facts. First, the part of $s$ in the block has $g\le W+4(Y+Y')+1$, since otherwise the exchange gives a partition of the block that is better than the greatest one. Second, $s$ can be changed inside of the block, without a change of the loss, so that the part in the block has $g\ge W-4(Y+Y')-1$. The second step leaves the knots outside of the block as they are, so it can be done in all blocks one after the other. The bins of $s$ that do not lie in a block meet the complement of the blocks or contain an end of a block. There are at most $y$ plus two for each block. $\square$

**Proposition 13.** Let $\rho,A,\theta>0$, and let $n\ge n_0(f,g,\rho,A,\theta)$. For each finite set of blocks with disjoint interiors and $\sum\sigma\le AT$ there is a number $c$ such that, with probability at least $1-n^{-2}$, Lemma 12 holds with $c$ in place of $\sum W$ and $\theta T$ in place of $E$.

*Proof.* By `side` (it uses `Long.noLongBin` and `Zone.zoneCuts`) the assumption of Lemma 12 on the end parts fails in a block with probability at most $Cn\,e^{-c\sqrt{K^{1/8}}}\le Cn\,e^{-cn^{\rho/16}}\le n^{-4}$. Since $\sigma\ge K\ge n^\rho$, the number of blocks is at most $An^{-\rho}T\le n$, and it is $\ll T$. An end part has $3K^{1/8}$ units, so its envelope has the size $\le4K^{-7/8}\sigma$. The corollary of Lemma 8 gives $\sum(Y+Y')\le\theta'T$ off an event of probability $2n^{-3}$. The corollary for $W+Z\in[0,2Z]$ and for $Z$ gives $|\sum W-c|\le2\theta'T$ for a number $c$, off an event of probability $2n^{-3}$. $\square$

**Blocks in a window.** Cut each window into $M=\lceil n^{1/12}\rceil$ parts of the same length. By uniform continuity of $f$ and $f'$ these are blocks with $\rho=\frac1{24}$ for large $n$: the number of units is of the order $n^{1/3}/M$, and $\sigma\le(A/M)T$. So $\sum\sigma\le AT$. $\square$

### 8.6 End of the proof

Let $|g|\le1$, and suppose that $g(c)/T\to t$ in probability, for all best histograms. By 8.4, the corollary (a) and Proposition 13 there are numbers $c_n$ such that, off a rare event, $g(c)\le c_n+\theta T$ for all best $c$, and $g(c)\ge c_n-\theta T$ for some best $c$. For large $n$ there is a sample with this property and with $|g(c)/T-t|\le\theta$ for all best $c$. So $c_n\le(t+2\theta)T$, and hence $g(c)\le(t+3\theta)T$ for all best histograms off a rare event. The same for $-g$ gives $|g(c)/T-t|\le3\theta$ off a rare event.

With $g=1$ and $t=\kappa I$ this is the count. With $g=1_{\{k\}}$ and $t=\kappa I\beta_k$ it gives the numbers $m_k$. Finitely many $k$ and the count give the distance in total variation, since $\beta$ is a probability. $\square$

With `sure_holds_of` this gives $m\sim N_0$ and $\sum_k|m_k-N_k|\ll N_0$ almost surely for all densities with $I<\infty$, and so for each index above $\frac32$.

### 8.7 Index 3/2 with an infinite integral

This case is open. The scale is $T=n^{2/3}L(n)$ with $L$ slowly varying and unbounded. Lemma 8, Lemma 12 and the proof of 8.6 do not use the scale. Two things are missing.

1. *Blocks with a bounded number of units.* A dyadic shell of the arm at distance $d$ has about $(nd f)^{1/3}$ units and $(nd f)^{2/3}$ bins. Proposition 13 needs a power of $n$, or at least a power of $\log n$, for the number of units, since the bad events are summed over the blocks. The shells with $M\le nd f\le(\log n)^{C}$ can have a share of the bins that does not tend to zero. An example is a tail for which the shells up to $\log d=v$ have about $n^{2/3}\exp(\log v/\log\log v)$ bins. This is allowed by `Shape` and `LogShape`, and it is definable with the exponential function. If the greatest $v$ is divided by $(\log v)^C$, the number is multiplied by about $e^{-C}$. So for these shells one has to use that a bad block costs at most its envelope, and that few blocks are bad. For this the bad event has to be replaced by one that depends on the observations in the block only. `Zone.zoneCuts_poisson` should give it.
2. *The rest.* The shells with $nd f\le M$ have to have few bins, off a rare event. The prices of section 5 with $\kappa$ near $\frac23$ and Lemma 8 should give this, as in Proposition 6. The bounded part of the line and the arms of other orders are as in 8.4.

I have not written this out.

## 9. Lemmas, Lean, and estimates

All files are in `oracle/lean/TameBins`, 37 files `Sure*.lean` with about 9300 lines. The names are in `TameBins.Sure`.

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
| Lemma 8 and its corollary | `poisson_dev`, `centre_le` in `SureSum`, `sum_dev` in `SureEnv` | proved |
| The envelope with its moments | `env` in `SureEnv` | proved |
| Near fits have best contents, bins that meet a set | `best_of_near`, `atMost_of_best`, `hit_core` in `SureHit` | proved |
| Lemma 9 | `atMost_env` in `SureSharp` | proved |
| Slopes from chords, sizes of the blocks | `chord`, `Cutting.sizes_sum` in `SureChord` | proved |
| Proposition 10 | `sharp_tail`, `sharp_flats` in `SureSharp` | proved |
| Corollary, (a) and (b) | `flat_few` in `SureCentre`, `mono_price` in `SureRest` | proved |
| Proposition 11 | `thin_cover`, `Price.overlap`, `rest_few` in `SureRest` | proved |
| Greatest value in a block | `parts_measurable` in `SureParts`, `top`, `top_measurable`, `block_top` in `SureTop` | proved |
| Lemma 12 | `block_swap` in `SureSwap`, `glue` in `SureGlue` | proved |
| Proposition 13 | `Blk.ends` in `SureBlocks`, `blocks` in `SureBlocksMain` | proved |
| Blocks in a window | `window_blocks` in `SureWindow` | proved |
| Section 8.6 | `central_all`, `surely_tot` in `SureCentre` | proved |
| Theorem 2 | `finite_sure`, `sure_count_law`, `finite_ae` in `SureFinite` | proved |
| The theorem of section 1 | `sure_total_all`, `sure_contents_all`, `sure_all_ae`, `tame_all_ae` in `SureFinite` | proved |
| Index $\frac32$ with infinite integral | none | open, about 1200 to 2000 lines if the route of 8.7 works |

`tame_sure_ae` and `tame_all_ae` are for densities that are definable in an o-minimal structure with the exponential function. `finite_sure`, `sure_count_law`, `finite_holds` and `finite_ae` are for `Shape`. The other theorems are for `Shape` and `LogShape`.
