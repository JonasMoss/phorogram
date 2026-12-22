# How much optimization error do the count and Borel limits tolerate?

New argument for review. This note combines [the general limit proof](limit-theorem.md), denoted by L, and [the tolerance proof](tolerance.md). It uses their mathematical results as inputs. It has not been independently reviewed or formalized. All counts refer to occupied bins with unrestricted interval endpoints. The tolerance below is **excess integrated squared loss**, not error in the bin count.

## 1. Proposed strengthening

Assume (T) of L. For the true density define
$$
 Q(t)=P\{f(X)\le t\}=\int_{\{0<f\le t\}}f,\qquad t>0.
$$
Suppose $Q(t)=O(t^\beta)$ as $t\downarrow0$, for some $0<\beta<1$. Put
$$
 b_\beta=\max\{7/3,(1+1/\beta)/3\}.
$$
Then the conclusions of Theorems A and B of L hold uniformly over **all** fits of excess loss less than $\tau_n=o(n^{-b_\beta})$. In particular, writing $I=\int(f|f'|)^{1/3}$ and $p_k=e^{-k}k^{k-1}/k!$,
$$
 \sup_H |n^{-2/3}m(H)-\kappa I|\to0
 \quad\text{a.s. and in every finite }L^p,
$$
and, for $I>0$,
$$
 \sup_H\sum_{k\ge1}|D_k(H)/m(H)-p_k|\to0\quad\text{a.s.}
$$
Each fixed consecutive pattern has the corresponding product limit. Here $D_k$ counts bins with exactly $k$ observations. The lower bound for the count needs only (T) and $\tau_n=o(n^{-7/3})$. The low-density condition enters the upper bound.

* On bounded support $Q(t)\le t\,|\mathrm{support}|$. Thus the general result takes the **linear** tolerance $o(n^{-7/3})$ in place of the $o(n^{-3})$ in L. This is sharp across the class by Theorem 2 of the tolerance note.
* The same holds whenever $Q(t)=O(t^{1/6})$. Under (T) this includes the normal and Cauchy. It also follows if $\Pr(|X|>R)=O(R^{-1/5})$ by splitting $Q(t)\le 2Rt+\Pr(|X|>R)$ at $R=t^{-5/6}$.
* For a density with tails comparable to $|x|^{-1-\alpha}$ at both ends, $Q(t)=O(t^{\alpha/(1+\alpha)})$ by the same calculation. The exponent is $\max\{7/3,(2+1/\alpha)/3\}$. At $\alpha<1/5$ the second term is decisive and sharp, as shown in §5. Assume (T) throughout, for example eventual monotonicity suffices for these tails.

## 2. Add the gains from missing crossings

Use the good set $G$ and collar $V$ in L. Its local empirical limit, energies and crossing estimates need only $n\tau_n\to0$ (L §§2–4). In particular $S_G/n^{2/3}\to\kappa I_G$ uniformly a.s. and the nonrobust crossings cost $O_G(\xi n^{2/3})$ in limsup at fixed margin $\xi>0$. Bins above the height cutoff of L §6 meeting $G$ contain $O_G(n^{1/3})$ observations in total.

Take an ordinary-height bin containing $r\ge2$ robust crossings **at points of $G$**. Put a free knot between each successive pair at a meeting of the fitted and empirical CDFs, then keep just the even-numbered inserted knots. These cuts do not change the function. Each of the $\lfloor r/2\rfloor$ paired subbins still contains a point of $G$. Thus inequality (6.1) of L holds for every cut of each such subbin, using its own width and a point of $G$ in it. The robust split argument gives an improvement of at least $c_G\xi^3 n^{-3}$ on each. Signs may be chosen separately. These improvements are disjoint and can all be made at once. Therefore
$$
 \sum_{\rm ordinary\ bins}(r-1)_+\le C_G\xi^{-3}n^3\tau_n=o(n^{2/3}).
$$
This replaces the individual exclusion of two crossings in L §6. Send $n$ to infinity first, then $\xi$ to zero and exhaust $I$ by good sets. This proves the stated lower bound.

## 3. The upper envelope with a shared loss budget

The main issue is that (1.1) of L originally tests the **entire** tolerance on each terminal cell. Instead allocate the actual local improvements.

For a deterministic interval $S$ in the subdivision argument of L, let $J$ range over the terminal cells of §1 of [the compact note](compact-h1-counts.md). Write $a=P(J)/|J|$ and $\lambda=nP(J)$. If $\lambda\le4$ retain the observation bound. Otherwise $\inf_J f\ge a/2$, $\sup_J f\le2a$ and $n|J|\operatorname{Var}_J(f)^2\le a$. Given a fit, let $d_J$ be the positive part of the improvement in true loss from replacing the span between the first and last knots in $J$ by a single bin, zero if unavailable. Because the spans are disjoint,
$$
 \sum_J d_J\le\tau_n .
$$
In the proof of (1.1) the energy on a span of probability-time length $b$ is now at most
$$
 C\left(1+(\Delta W)^2/b+nd_J/a\right),
$$
where $W$ is the centered Poisson count in time $nF$. Hence the count in $J$ is at most
$$
 Y_J+n\,K_J\sqrt{|J|d_J}, \tag{1}
$$
with the same moment orders for $Y_J$ as in L and $\|K_J\|_p\le C_p$ for every fixed $p$. Both variables depend only on the increments in $J$.

Here is the envelope detail for (1). On a deterministic window $U$ of length comparable to $s$, Lemma 1 of [the general-density note](general-densities.md) charges at most $C\Xi_U\sqrt{s(1+E)}$ observations for energy $E$, allowing the curve to be taken constant off the span and at most two boundary bins. The variable $\Xi_U$ has every fixed moment: in the proof replace the fourth-power average at each depth by the $p$th-power average for $p\ge4$. Its mean is bounded, its variance is $O(2^{-j})$ by independence at depth $j$ (here the implied constant depends only on the moment order). The same summation controls the supremum, since $1/p<1/2$. Use the compact note's windows $s=\lambda 2^{-j}$, with $O(2^j)$ choices covering all spans in $(s/2,s]$. In the term from $nd_J/a$, take $K_J=C\sum_j2^{-j/2}\max_U\Xi_U$. The $p$th norm of the maximum is $O(2^{j/p})$, summable after weighting for $p>2$. The remaining terms give $Y_J$ by the original proof. Spans shorter than one use the compact note's maximal observation count.

**Cut off by density.** Fix $0<d<1$ and put $t=d n^{-1/(3\beta)}$, $R=n^{(1-\beta)/(3\beta)}$. Omit terminals with $\lambda>4$ and $a<t$. All their observations lie in $\{f\le2t\}$, with expected count at most $C d^\beta n^{2/3}$ and summably small upper deviations of any fixed multiple of $n^{2/3}$. The combined width of the remaining large terminals is at most $C_d R$. Indeed they lie in $\{f\ge t/2\}$, whose length is at most $C t^{\beta-1}$ by summing the bands $[2^j t/2,2^{j+1}t/2)$ in density, using $Q$ and $\beta<1$.

For concentration split any retained terminal wider than $Rn^{-1/6}$ into equal pieces of length at most $Rn^{-1/6}$. Only $O_d(n^{1/6})$ resulting pieces are from split terminals. They inherit comparability and the small-variation estimate with an absolute factor, which suffices for (1). If their new $\lambda\le4$ use the observation bound. Their total extra expected baseline charge is at most $C_d\sqrt{n\,n^{1/6}}=o(n^{2/3})$ by Cauchy–Schwarz. This splitting is deterministic.

The baseline $Y_J$ sums have the same concentration as Lemma 7 in L. For the other terms in (1), use
$$
 \sum_J n K_J\sqrt{|J|d_J}
 \le n\sqrt{\tau_n}\left(\sum_J |J|K_J^2\right)^{1/2}.
$$
Before conditioning, the mean of the sum inside parentheses is at most $C_d R$. The centered $p$th moment, $p$ even, is at most $C_{d,p}(R^2 n^{-1/6})^{p/2}$ by independence, the moment bounds and $\sum |J|^2\le C_d R^2 n^{-1/6}$. After conditioning, failure above a sufficiently large multiple of $R$ costs at most $C_{d,p}n^{1/2-p/12}$. Thus the extra charge is eventually at most $C_d n\sqrt{R\tau_n}=o(n^{2/3})$ a.s. with arbitrarily high polynomial tail control.

Apply this to the fixed lists in L Lemma 7, using the same observation bounds where $nw_k<1$. Let $d\downarrow0$ along a countable sequence after taking the normalized limsup. This recovers Lemma 7 and its high moment consequence for the enlarged tolerance. The upper half of Theorem A then follows exactly as in L.

## 4. A simpler route from the count to bin contents

In L §7 take $m^V$ to count occupied bins entirely within a component of $V=V_h$. The failures in Lemma 8 are distinct interior contacts. Parts (b) and (c) of that proof give, **without requiring local optimality at each contact**,
$$
 \#\mathrm{failures}\le S_V-m^V .
$$
Indeed each completely contained occupied bin with $q$ such contacts requires at least $q+1$ distinct crossing jumps. This works even in the presence of ties. Hence $S_V-m^V$ can replace $S_E$ in the error bound. Its normalized limsup is at most
$$
 \kappa I_G+C_G\Omega(\delta_h/P(G))-\kappa I+C_*I_{\mathbb R\setminus G},
$$
by the crossing limit on $G$, the exceptional-set bound on $V\setminus G$, the count limit and $m-m^V\le m_{\mathbb R\setminus V}+O_h(1)$. The bound tends to zero on taking $h\downarrow0$ and then $I_G\uparrow I$. The rest of the block proof and the argument for fixed consecutive patterns are unchanged. In particular the count identity at leading order makes a separate $n^{-3}$ exclusion of each failed contact unnecessary.


## 5. Why the extra tail restriction is real

Suppose (T) holds and $f$ is everywhere positive and continuous with eventually nonincreasing right tail and eventually nondecreasing left tail. At $t\downarrow0$, $\{f\le t\}$ lies in the two tails. Consider a right tail $[x_0,\infty)$ of mass $p\to0$ with $f\le t$ there, where $x_0\to\infty$ and $np\asymp n^{2/3}$. The construction below adds at least $c np$ occupied bins at cost $Ctp$ with probability tending to one. Both constants are absolute. We start from an arbitrarily accurate fit of count $(\kappa I+o(1))n^{2/3}$. By L Lemma 7 the number of its occupied bins meeting the escaping tail is $o(n^{2/3})$ a.s.: first bound by one plus the count on a fixed exterior interval and then send that interval to infinity. Take the starting tolerance as small as necessary for these bounds. In particular it can be $o(tp)$.

Let $x_1,x_2$ be the quarter and half mass points of this tail, measured from $x_0$. If an occupied bin straddles $x_0$ and reaches beyond $x_2$, split it at $x_1$. This costs at most $o(tp)$ with high probability. To see this write $A,B$ for the widths of the two portions and $\mu,\nu$ for their true average densities. Both widths are at least $p/(4t)$, and $\nu\le t$. The split saves squared bias $AB(\mu-\nu)^2/(A+B)$. Its noise cost is bounded by the sum of the new noise costs, which by the simultaneous interval inequality in [Proposition 4's proof](general-densities.md) is at most
$$
 C(\mu+t)\log n/n + C t\log^2 n/(n^2 p).
$$
For $\mu\le2t$ this is $o(tp)$. Otherwise the saved bias is at least $c p\mu^2/t$, which dominates the cost since $np\gg\log n$. If the straddling bin ends before $x_2$, leave it alone. An empty straddling bin needs no work. Thus all observations beyond $x_2$ are in bins contained in the low-density region. A bin ending exactly at $x_2$ can be left alone too.

Use the deterministic grid of width $h=1/(nt)$ starting at $x_0$. Refine each occupied bin entirely in the tail of length at least $2h$ by inserting grid points at distance at least $h$ from both ends. The new pieces have lengths between $h$ and $3h$ and meet at most four grid cells up to endpoints. Shorter bins can be kept. If $N_i$ denotes the count in grid cell $i$, the additional loss on all refined bins is at most
$$
 \int_{\rm refined} H_{\rm new}^2+\int_{x_0}^\infty f^2
 \le \frac{C}{n^2h}\sum_i N_i^2+tp .
$$
For the inequality each new piece uses counts from at most four cells and each cell meets a bounded number of refined pieces of length at least $h$. In the Poisson model the means $\lambda_i$ are at most one and sum to $np$. Thus $\sum N_i^2\le Cnp$ with high probability, also after conditioning. For instance each fixed centered moment of $N_i^2$ of order at least two is bounded by $C_r\lambda_i$, so a centered fourth-moment bound costs $O((np)^{-2})$ before conditioning. The full cells beyond $x_2$ contain at least $c np$ nonempty cells with high probability by independence, $1-e^{-\lambda_i}\ge(1-e^{-1})\lambda_i$ and Chernoff. Each final occupied bin there covers observations of at most four cells. This proves the claimed increase, since the old exterior count was negligible.

**Consequence 1.** In this tail class under (T), for any $b\ge7/3$ a necessary and sufficient condition for the count limit to hold uniformly at **every** tolerance $o(n^{-b})$ is
$$
 Q(t)=O\big(t^{1/(3b-1)}\big).
$$
Sufficiency is §§1–3. For necessity, along any sequence of failure choose a side with mass $p\ge Q(t)/2$, passing to a subsequence with $p/t^{1/(3b-1)}\to\infty$. Use $n=\lfloor p^{-3}\rfloor$ and pass to strictly increasing $n$. Then $np\sim n^{2/3}$ and $tp=o(n^{-b})$. The construction contradicts uniformity for a deterministic tolerance equal to a sufficiently large constant times $tp$ on this subsequence and $n^{-b-1}$ elsewhere. If needed, take the decreasing upper envelope of the factors multiplying $n^{-b}$. This is a statement about worst-case near minimizers, not the exact limiting counts.

**Consequence 2.** If $f(x)\asymp x^{-1-\alpha}$ in the right tail, take $p=\delta n^{-1/3}$ and $t=C_f p^{1+1/\alpha}$ by the tail quantile comparison. The cost is at most $C_f'\delta^{2+1/\alpha}n^{-(2+1/\alpha)/3}$ and the excess count at least $c\delta n^{2/3}$ with high probability. For any fixed allowed positive multiple of this loss scale choose $\delta>0$ sufficiently small. For $0<\alpha\le1/5$ and comparable or lighter tails on the other side, this matches the sufficient scale, with failure at every fixed positive multiple. The upper count can fail by adding distant bins even though the lower count still has its usual limit for $o(n^{-7/3})$ tolerance.

## Checks to prioritize

The key interfaces for a separate review are the simultaneous loss allocation in (1), the passage from $S_V-m^V$ to the contact error in §4, and the boundary split in §5. The conclusion concerns squared-loss tolerance, not a generic accuracy guarantee for a numerical solver, grid restriction, or KDE pilot.
