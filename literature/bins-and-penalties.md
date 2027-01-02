# Choosing the number of bins, and paying for the search: what was known

**Short answer.** The first-order facts are largely known: AIC and cross-validation match hindsight for equal bins, and
a search over all partitions needs a price of order $\log n$. The identity behind the factor four is in print for one cut.
I did not find the exact constants: the factor 3 at the critical price, the shares $-\frac12$ and $-(1+3r)^{-1/2}$,
or perfect AIC over fitted partitions. That the loss explodes below half the critical price is known for regression (Sorba 2017). For equal bins, the factor two between the best and the least price is known.
For kernels, Hall, Marron and Johnstone asked our second-order question and answered it. The answers for histograms are different.
I found no contradiction.

*Literature check of 31 December 2026 by an AI agent, for thread F9. No human has read this.*

**Marks.** [O] opened: I read the passage cited, not the whole paper. [A] abstract, or another paper's account, only. [N] not opened.
Pages of arXiv papers are those of the arXiv file.

## Our statements and the closest earlier results

### Equal bins

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| The loss at the AIC count over the least loss tends to one ([ranking note, 13](../oracle/notes/regular-ranking.md#13-classical-aic-and-forward-kl)) | Saumard and Navarro [O], [arXiv:1803.02078](https://arxiv.org/abs/1803.02078), Theorem 3.2, p. 14: AIC with a slightly raised penalty has KL loss at most $1+O((\log n)^{-1/2})$ times the least, with high probability. Hall (1990) [O], [doi](https://doi.org/10.1007/BF01203164), Theorems 2.1, 2.2 and 3.1, pp. 454–457: for $f\in C^1$ on $[0,1]$, positive inside and like a power at the ends, AIC and the KL loss both equal bias plus $m/(2n)$, up to smaller terms, uniformly for $n^\varepsilon\le m\le n^{1-\varepsilon}$. The loss needs an observation in every bin. Taylor (1987) [O], [doi](https://doi.org/10.1093/biomet/74.3.636), p. 637, has the AIC width by a heuristic expansion. Marron (1985) [O], [doi](https://doi.org/10.1214/aos/1176349653), Theorem 1, p. 1015: for kernels, a likelihood cross-validation matches the least $\int(\hat f-f)^2/f$ on an interval where $f$ is bounded away from zero, almost surely. Remark 4.2 expects the same for histograms | Known on that range of $m$, for $f$ bounded away from zero. Two points differ in ours: all $m$, and expected loss |
| The same for LSCV and squared error | Rudemo (1982) [O], Scand. J. Statist. 9, 65–78, has the criterion, (2.8) and (3.4), pp. 68–69, but no optimality theorem. Stone (1984) [O], [report 34](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf), Theorem 1, p. 2: nearly the same criterion, for bounded densities in any dimension. The realized loss over the least loss tends to one almost surely, over a finite menu of widths and origins that may grow like a power of $n$. Celisse [O], [arXiv:0811.0802](https://arxiv.org/abs/0811.0802), Theorem 3.1. Arlot and Lerasle [O], [arXiv:1210.5830](https://arxiv.org/abs/1210.5830), Theorem 5, p. 10, for $V$-fold penalties. **Burman (1985)** [O], [doi](https://doi.org/10.1007/BF00532670), Theorem 2.3, p. 613, with section 3a, p. 615: for bounded $f$ on $[0,1]$ and $m\le n^{2-\delta}$, nearly the same criterion, loss over least loss tends to one in probability. The text asks only that $f$ is bounded, but (A3), p. 610, also excludes $f$ that are histograms with equal bins. Hall (1987) [O], [doi](https://doi.org/10.1016/0047-259X%2887%2990001-7), (3.3) and (3.4), p. 196: the same for the number of terms of a cosine series, almost surely | Known. Burman covers all our densities, in probability. Ours adds expected loss and all $m$ |
| Hindsight over $m$ gains nothing to first order | Burman (1985) [O], Lemma 2.1 and its Corollary, p. 612: $L_m/\mathbb EL_m\to1$ uniformly in $m\le n^{2-\delta}$, in probability, so the least loss over the least expected loss tends to one. Freedman and Diaconis (1981) [O], p. 454, say without proof that the loss varies by a smaller order than its mean | Known in probability |
| The usual correction and the perfect one cost the same to second order ([section 15](../oracle/notes/regular-ranking.md#15-the-second-order-cost-of-correcting-expected-optimism)) | Arlot and Lerasle [O], Theorem 6 and pp. 16–17: the variance of differences of the criterion is the same, up to smaller terms, for leave-one-out and for the exact expected penalty. They link variance to loss by a heuristic (p. 13) | Partly known, for least squares. The step to the loss was not found |
| The shares: AIC $-\frac12$, LSCV $-(1+3r)^{-1/2}$, which is $-\sqrt{13}/7$ for $\frac12+x$ | The question is known for kernels, with other answers. Hall and Marron (1987) [O], [doi](https://doi.org/10.1007/BF00363516), Theorems 2.1 and 2.2, pp. 570–571: limit laws for the loss of cross-validation and of the best fixed bandwidth, each minus the least loss. Both are of order $\frac1n$, and for positive kernels cross-validation has the larger one (p. 573). Grund, Hall and Marron (1994) [O], Theorem (b), p. 118, have the same in the mean. See [below](#the-same-question-for-kernels). Maillard [O], [arXiv:2106.09962](https://arxiv.org/abs/2106.09962), Theorem 1, p. 13: near the best model, hold-out for trigonometric series is a convex function plus a time-changed Brownian motion | The question is known. The constants for histograms were not found |
| Some rules gain as much as hindsight, to second order (share 1) | Mammen (1990) [O], [doi](https://doi.org/10.1016/0167-7152%2890%2990090-t), Proposition, p. 24, for kernels: a rule with smaller loss, in the limit law, than the best fixed bandwidth. It steps away from cross-validation, which leans the wrong way. By the paper's ratio of 0.86 for the normal density, its share is 0.14. Hall and Johnstone (1992) [O], [doi](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x), pp. 482–486 and 490–493: the same idea for kernels. Smooth the score, and nearly all that hindsight knows can be computed from the sample. What remains costs order $\frac1n$, which is the order of the whole gain for kernels, but less than the gain for histograms. Bellec (2018) [O], Theorem 2.1, pp. 35–36: in Gaussian regression a weighted *mean* of estimators is within $60\sigma^2\log M$ of hindsight, for projections. A choice cannot do this for every signal (p. 38) | The idea is known for kernels. Share 1 for histograms was not found |
| Every rule in our table of shares is as good as the best fixed number to first order | **Hall and Hannan (1988)** [O], [doi](https://doi.org/10.1093/biomet/75.4.705), Theorem 2.1, p. 708: the shortest code picks a width that is larger by a factor of order $(\log n)^{1/3}$. Yu and Speed (1992) [O], [doi](https://doi.org/10.1007/bf01194921), Theorem 2.4, p. 201, have the same width | No conflict, code length is not in the table. [See below](#the-shortest-code-picks-too-few-equal-bins) |
| A rule from the sample against the best number of equal bins, in $L^1$ | Devroye and Lugosi (2004) [O], [doi](https://doi.org/10.1007/bf02603004), Theorem 4.2, p. 138: a hold-out rule has mean $L^1$ error within a factor just above 3 of the best fixed width, for every density on $[-1,1]$ and large $n$. [See below](#devroye-and-lugosi-a-hold-out-rule-in-l1) | Another loss and a constant factor. It changes none of our "not found" |

### The shortest code picks too few equal bins

*Hall and Hannan (1988), read whole, pp. 705–714. The proofs are called an outline there (p. 711).*

Put a uniform prior on the probabilities of $m$ equal bins with counts $N_i$. The code length, or *stochastic complexity*, is $-\log l$ with
$$
l=\frac{m^n\,(m-1)!\,\prod_iN_i!}{(m+n-1)!}\qquad\text{((2.3), p. 707).}
$$
The rule takes the largest $l$. Two versions of *description length* are $\lambda_1=\sum(N_i-\frac12)\log(N_i-\frac12)-(n-\frac m2)\log(n-\frac m2)+n\log m-\frac m2\log n$ and $\lambda_2=\sum(N_i-\frac12)\log N_i+n\log m$, both to be maximized ((2.5) and (2.7), p. 708).

**Their Theorem 2.1** (p. 708), in one dimension. Let $f$ be bounded away from zero on $(0,1)$, with a bounded and uniformly continuous derivative. Among widths between $n^{-1+\varepsilon}$ and $n^{-\varepsilon}$, all three rules pick
$$
\hat h=(1+o_p(1))\Bigl(\frac{4\log n}{n\int f'^2/f}\Bigr)^{1/3}.
$$
They allow $\varepsilon<\frac23$. That must be a slip, since for $\varepsilon>\frac13$ the range does not contain $\hat h$. Uniform $f$ has to be left out. In $k$ dimensions the order is $(\log n/n)^{1/(k+2)}$.
Yu and Speed have the same number of bins, $(3c_fn/\log n)^{1/3}$ with $c_f=\frac1{12}\int f'^2/f$.

* **The price.** The expansion on p. 713 charges $\frac12\log(n/m)$ per bin on the scale of the log likelihood. In our units, twice the log likelihood, that is the logarithm of the mean count, about $\frac23\log n$. AIC charges 2 and BIC $\log n$.
* **Which norm.** The order of $\hat h$ is right for the sup norm, but not the constant (Remark 2.2, pp. 708–709). It is too wide for every $L^r$ with $r<\infty$ (Remark 2.1, p. 708). They give no loss ratio.
* **The loss ratio** (**Paper**, our short step, not refereed). Let $f$ be as in the theorem and not uniform. The best width for squared error is $h_0=(6/(n\int f'^2))^{1/3}$, so $\hat h/h_0=c_n(1+o_p(1))$ with
  $$
  c_n^3=\tfrac23\log n\cdot\frac{\int f'^2}{\int f'^2/f}.
  $$
  The loss at $\hat h$ over the least mean loss is then $\frac{c_n^3+2}{3c_n}(1+o_p(1))$. This is Scott's factor for a wrong width, and it tends to infinity like $\frac13c_n^2$.
  *Proof.* The mean loss $\frac1{nh}+\frac{h^2}{12}\int f'^2$ holds with relative error $o(1)$, uniformly for $h\to0$ with $nh\to\infty$, since $f'$ is uniformly continuous. By Burman's Lemma 2.1 the loss over its mean tends to one uniformly in $m$, in probability. $\square$
  For $\frac12+x$ the leading term is $1.43$ at $n=10^4$ and $1.57$ at $n=10^5$.
* **For our texts.** So this rule has no share in the sense of [equal bins](../oracle/entries/regular.md#one-number-describes-a-rule): it loses at first order. It also says nothing on [free partitions](../oracle/entries/width-and-price.md), where a price that grows is needed. For equal bins such a price does harm, for free ones a fixed price does.

### Devroye and Lugosi: a hold-out rule in L1

*Devroye and Lugosi (2004), read whole, pp. 129–145.*

The last $m$ of $n$ observations are held out. For each pair of histograms from the rest, look at the set where the first is higher. The rule takes a histogram that gives all these sets nearly the same mass as the held-out points do.

* **Any family** (Theorem 2.1, p. 133). For $m\le\frac n2$ and every density $f$, with $f_{n,\theta}$ the histograms of the family and $S$ the number of ways in which the sets can divide the held-out points,
  $$
  \mathbb E\int|\psi_n-f|\le3\Bigl(1+\frac{2m}{n-m}+8\sqrt{\tfrac mn}\Bigr)\inf_\theta\mathbb E\int|f_{n,\theta}-f|+8\sqrt{\frac{\mathbb E\log(2S)}m}+\frac3n .
  $$
* **Equal bins, all widths** (Theorem 4.2, p. 138). Let $f$ live on $[-1,1]^d$ and $m=\lfloor\varepsilon n\rfloor$ with $\varepsilon\le\frac12$. Offer all widths $h_i\ge n^{-2}$, one for each coordinate. For $n$ large, depending on $f$, the factor is $3+\frac{6\varepsilon}{1-\varepsilon}+24\sqrt\varepsilon+o(1)$ and the additive term $C\sqrt{\log n/(\varepsilon n)}$, against the best of *all* widths.
  Theorem 4.3, p. 139, needs only a finite moment of some order $p>0$. For heavier tails they leave it open (p. 138). The grid starts at the origin, which is not chosen.
* **Unequal bins** (section 6, pp. 140–142). On $[0,\infty)$ the bin number $\rho$ has width $\sum_{\ell\le k}a_\ell\phi_\ell(\rho)$, with $k$ fixed functions $\phi_\ell\ge1$ and parameters $a_\ell>a$. The same factor holds, with additive term $8\bigl[\frac1m\bigl(\log(2m+2)+2k\log\frac1{ka}+2k\,\mathbb E\log(\max_iX_i+ka)\bigr)\bigr]^{1/2}+\frac3n$ (p. 142, in one dimension).
  These are families with a few parameters. Free partitions are not covered.
* **Against ours.** The yardstick is the best *mean* error, without hindsight. Our [hold-out theorem](../oracle/entries/bin-number.md#without-a-smooth-estimate) is for squared error, fitted cuts and factor one, and is not in the paper.

### The same question for kernels

Let the *share* of a rule be its gain over the best fixed choice, divided by the gain of hindsight.

| | Gain of hindsight | Share of cross-validation | Best share |
|---|---|---|---|
| Kernel, normal density | order $\frac1n$ | $-1.29$ | $0.28$ |
| Kernel, signal in white noise | order $\frac1n$ | $-0.98$ | $0.21$ |
| Equal bins | order $n^{-5/6}\sqrt{\log n}$ | $-(1+3r)^{-1/2}\ge-1$ | $1$ |

The kernel is Gaussian. I computed its shares from the formulas of the two papers ([code](../oracle/sim/regular/aic/kernel.py)). For the normal density they are ratios of means of limit laws. For densities, Grund, Hall and Marron (1994) [O], [doi](https://doi.org/10.1080/10485259408832605), Theorem (b), p. 118, prove the expansion in the mean. The expected loss of a rule is the least mean loss plus $\frac{c_3}{2n}(\sigma^2-\sigma_*^2)+o(\frac1n)$, where $\sigma^2$ and $\sigma_*^2$ are the limit variances of $n^{3/10}$ times the distance to the bandwidth of hindsight, for the rule and for the best fixed bandwidth. So hindsight gains $\frac{c_3\sigma_*^2}{2n}$, and the share is $1-\sigma^2/\sigma_*^2$. They need a smooth kernel with compact support, which the Gaussian is not. Their printed $\sigma_0^2$ (p. 114) seems to lack the factor $\int f^2\,(\int f''^2)^{-3/5}$. With it their formulas give the numbers in the table.
In white noise Hall and Johnstone say that expectations can be taken, but leave out the proof
(p. 492). The best share is that of their efficient rule. They prove its bound for the error of the bandwidth in white noise (Theorem 3, p. 492), and refer to an information bound for densities (p. 484).
The row for equal bins is [ours](../oracle/notes/regular-results.md).

**Why kernels and bins differ.** For a kernel the loss is a smooth function of the bandwidth. Chance moves its minimum a little, and that is worth only order $\frac1n$. Other local minima near the best bandwidth become rare, for the score and by the same argument for the loss (Hall and Marron 1991 [O], [doi](https://doi.org/10.1111/j.2517-6161.1991.tb01822.x), pp. 247–249, partly heuristic).
Hall and Marron ([1987](https://doi.org/10.1214/aos/1176350259) [O], Theorem 2.1, p. 165, and [1991](https://doi.org/10.1007/BF01192160) [O], Theorem 2.2, pp. 154–155) show that no rule
gets closer to the least loss than that order, even in a parametric model. For equal bins the losses at different counts have nearly independent noise, and hindsight
picks the best of many. That is worth more than order $\frac1n$, so a cost of that order does no harm.
Biased cross-validation shows the difference. For kernels it does worse than the best fixed bandwidth, by the account of Jones (1991) [O], [doi](https://doi.org/10.1016/0167-7152%2891%2990163-l), p. 54. For equal bins it has share $3/\sqrt{10}$.

### Later papers on equal bins

*Search of 1 January 2027 by an AI agent, in OpenAlex and Semantic Scholar.* It read the titles of the 908 papers that cite Hall and Marron (1987, both papers), Hall and Johnstone (1992), Hall (1990), Burman (1985), Arlot and Lerasle, Celisse, Saumard and Navarro, Maillard, Hall and Hannan (1988) or Birgé and Rozenholc (2006), and about 25 abstracts.
Freedman and Diaconis (1981) and Scott (1979) have 3,200 more citing papers. These went through a filter of key words, which left 288 titles. A theory paper with a plain title would have been missed there.

Not found: the shares, a rule with share 1, and the gain with its constant. Close, and all for regression with normal errors:

* **Bellec (2018)** [O], [doi](https://doi.org/10.1214/17-AOS1540): see the table above. This is the closest.
* **Hurvich and Tsai (1995)** [O], [doi](https://doi.org/10.1093/biomet/82.2.418), Theorem, p. 421: let $L(j)$ be $n$ times the mean loss of model $j$, all dimensions $o(n^a)$, and $\sum_j\delta^{L(j)/n^{2b}}\to0$ for every $0<\delta<1$, with $0\le b<\frac12$. Then the mean loss at the model that AIC picks exceeds the least by a relative $o_p(n^{-c})$ with $c=\min\{\frac{1-a}2,b\}$. If $L$ is at least of order $n^{1/3}$ and $a$ is near $\frac13$, any $c<\frac16$ will do (our step). Our relative gain has order $n^{-1/6}\sqrt{\log n}$.
* **Tibshirani and Rosset (2019)** [O], [arXiv:1612.09415](https://arxiv.org/abs/1612.09415), (45), p. 13: a bound on the excess degrees of freedom of Mallows' choice over any list. With the best constant in it, this gives $n^{-5/6}\sqrt{\log n}$ against the best fixed model (our step).
* **Kneip (1994)** [O], [doi](https://doi.org/10.1214/aos/1176325498), pp. 835–846: errors with $E e^{\beta\epsilon^2}<\infty$. For a union of $m$ ordered families the excess of Mallows' choice over hindsight has order $n^{-1/2}\sqrt{R^*}(\log m+1)^2$, plus a smaller term, where $R^*$ is the least mean loss (Theorem 2, p. 845). One projection is an ordered family, so this covers equal bins. It is the earliest bound of this kind that we found. For one ordered family there is no logarithm (p. 844).
* **Girard (1998)** [O], [doi](https://doi.org/10.1214/aos/1030563988), Theorem 2.1, pp. 321–322: for kernels in regression, $n$ times the excess of generalized cross-validation over hindsight tends to a multiple of $\chi^2_1$. So the order is $\frac1n$, as for [densities](#the-same-question-for-kernels).
* **Kou (2003)** [O], [doi](https://doi.org/10.1007/s00440-003-0277-z), the abstract: ratios of efficiency for three rules for splines, in models where the curve is random. Another question.

### Hindsight over the width and the origin

*A second search, 31 December 2026, for the entry [Equal bins](../oracle/entries/regular.md).*

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| Hindsight over the number of bins gains about $\gamma_n$, of order $n^{-5/6}\sqrt{\log n}$ | Hall and Marron (1987) [O], for kernels: order $\frac1n$, see [above](#the-same-question-for-kernels). Maillard [O], [arXiv:2106.09962](https://arxiv.org/abs/2106.09962), Theorem 1, p. 13: noise near the best model is a time-changed Brownian motion for nested models. Equal bins are not nested, and their noises are nearly independent. Bellec (2018) [O], [arXiv:1410.0346](https://arxiv.org/abs/1410.0346), Proposition 3.1, p. 38: in Gaussian regression Mallows' choice has excess over hindsight at most of this order, by a short step of ours | The order is known as an upper bound for a choice, in regression. The gain and its constant: not found |
| The gain is that of the best of $N$ nearly independent noises | The bound $\sigma\sqrt{2\log N}$ is classical | Not found as a formula for the gain |
| A free origin adds nothing to first order in $\gamma_n$ | Stone (1984) [O], Theorem 1, p. 2: a rule matches the least loss over a finite menu of widths and origins, to first order in the loss itself. This says nothing about the size of the gain. Simonoff and Udina (1997) [O], [doi](https://doi.org/10.1016/S0167-9473(96)00040-0), p. 2 of the working paper: the origin has a lower-order effect on the mean loss, quoted as known. They study how the picture changes | Not found |
| A rule finds exactly the grid that hindsight picks | For kernels no rule comes closer to the least loss than order $\frac1n$ (Hall and Marron 1991 [O], Theorem 2.2) | Not found |

Mammen (1990), Jones (1991) and Grund, Hall and Marron (1994) [O] compare loss and risk for kernels only, see [above](#the-same-question-for-kernels). The papers that OpenAlex lists as citing the first and third were screened by title. None names the second-order loss of histograms.

### All partitions, with a price per bin

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| A search over all partitions needs a price of order $\log n$ | Castellan (2000) [O], [doi](https://doi.org/10.1016/S0764-4442(00)00250-0), Theorem 2.1 and p. 732, and (2003) [O], [doi](https://doi.org/10.1109/TIT.2003.814485), p. 2055: for partitions on a grid of $N$ cells a price of order $\log(N/D)$ suffices for Hellinger risk, and the logarithm is needed in the minimax sense. Barron, Birgé and Massart (1999) [O], [doi](https://doi.org/10.1007/s004400050210), Theorem 2, pp. 326–327, and (3.16) and (3.17), p. 328: the same order with equal bins and all grids $\{j/N\}$, $N\ge3$, in one list, for every density and every $n$. The price is a numerical constant, not given, times $1+\log\frac ND$. The minimax remark is on pp. 328–329. Massart (2007) [O], [doi](https://doi.org/10.1007/978-3-540-48503-2), pp. 232–237, gives the same bound. Birgé and Massart (2007) [O], [doi](https://doi.org/10.1007/s00440-006-0011-8), (44), p. 54, for change points in Gaussian noise. Sorba (2017) [O], [thesis](https://theses.hal.science/tel-01515957), Proposition 9.14, pp. 132–134: for uniform $f$ and likelihood, a price $\alpha\log N$ with $\alpha<1$ gives a KL loss, estimate first, of at least $N^{1-\alpha}/(3n)$ | Known in order |
| With the right price the loss has order $(L/n)^{2/3}$ | Boysen et al. [O], [arXiv:0902.4838](https://arxiv.org/abs/0902.4838), Theorem 2 and Example 1, p. 8: regression, bounded variation, a price per jump, $\lVert\hat f-f\rVert=O((\log n/n)^{1/3})$. A price $C\sigma^2\log n/n$ with any $C>2$ gives the rate in probability (p. 11, a remark). Birgé and Massart (2007) [O], (44), p. 54: an oracle inequality with $\lvert m\rvert(1+\log\frac{n-1}{\lvert m\rvert})$, up to a constant, from which the rate follows (our step). Barron, Birgé and Massart (1999) [O], (4.35), p. 355: for densities, squared Hellinger risk of order $(\log n/n)^{2/3}$ if $\sqrt f$ has bounded variation ($\alpha=1$ there) | Upper bound known in close settings |
| No fixed price removes the logarithm | Sorba (2017) [O], Proposition 8.7, p. 54: Gaussian noise on a grid of $N$ cells, *any* signal. A price below $\rho\cdot2\log\frac Nl$, $\rho<\frac12$, gives a loss of at least $c(\rho)\frac ln\log\frac Nl$ with high probability. This rules out every constant price. Gao, Han and Zhang [O], [arXiv:1705.06386](https://arxiv.org/abs/1705.06386), Theorem 4.1, p. 10: for signals with $k\ge3$ pieces the minimax loss is of order $\sigma^2k\log(en/k)$, a worst case | Known for constant prices, in regression. Not found for all sequences of prices, or with the constant $C_\gamma$ |
| At half of $L$ and lower the loss is of larger order | Sorba (2017) [O], Proposition 8.7 with $C_{\rm ext}=2$, pp. 50 and 54: the same threshold and the same reason, two new cuts for a noise bin. It needs a ratio strictly below $\frac12$. For no signal the number of pieces is large too (Proposition 8.8, p. 56). The count of two cuts is older: by Lemma 5 of Yao (1988) [O], [doi](https://doi.org/10.1016/0167-7152%2888%2990118-6), p. 187, one cut too many gains at most $\nu\log n$ for any $\nu>0$, and each further one about $2\log n$. That is an upper bound, for step functions | Known in regression on a grid. Not found for densities other than the uniform one, or at the ratio $\frac12$ |
| The critical price is $L=2\log(n^{-1/3}/w)$ to first order | Birgé and Massart (2007) [O], Proposition 2 and (34), pp. 45–47: for choosing among all subsets of $N$ orthogonal variables, $D(1+2\log\frac ND)$ is the borderline penalty when $D\approx N^\alpha$. With $N=1/w$ and $D=n^{1/3}$ this is $L$. For partitions their Theorem 1 gives it as sufficient only. Birgé and Massart (2001) [O], [doi](https://doi.org/10.1007/s100970100031), p. 261, and Massart (2007) [O], p. 98: with no signal, the loss is a power of $N$ if the multiplier of $2\log N$ is below one, and of order $\log N$ above. Verzelen et al. [O], [arXiv:2010.11470](https://arxiv.org/abs/2010.11470), Propositions 9 and 10, p. 23: with a price that depends on segment lengths, a multiplier below one gives false change points, and one above it gives control. By simulation: $2\log\frac nD+5$, Lebarbier [O], [report](https://inria.hal.science/inria-00071847), p. 9, and $c_1=2$ in Comte and Rozenholc (2004) [O], [preprint](https://hal.science/hal-00748959), pp. 14–15. Zheng, Eckley and Fearnhead (2022) [O], [arXiv:1911.01716](https://arxiv.org/abs/1911.01716), Theorem 3.1, p. 11: a price $(2+\epsilon)\log T$ finds the number of steps of a step function, if the jumps are large enough | The formula is known for variable selection, and as sufficient for partitions. Not found as the place of a jump for partitions |
| The least constant is $C_\gamma$ just above $L$, and $3C_\gamma$ just below ([Theorem 2](../oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price)) | Wu and Zhou (2013) [O], [doi](https://doi.org/10.1007/s00440-012-0424-5), Theorems 1–3, pp. 171–172, see [below](#the-same-jump-for-variable-selection): choosing among all subsets, in the worst case over sparse signals. Arlot's survey [O], p. 70, says that for variable selection the optimal excess risk is not known to first order. Abramovich et al. [O], [arXiv:math/0505374](https://arxiv.org/abs/math/0505374), Theorem 1.1, p. 8, have a different sharp change, at false discovery rate $\frac12$. Castellan (2000, 2003), Massart (2007) and Birgé and Massart (2007), pp. 43–46 and 51 [O], have upper bounds whose constant blows up at the least price, and no exact constant on either side. Birgé and Massart (2001), p. 257, leave the case at the least price open. Sorba (2017) [O], pp. 54–55, leaves the prices between $\frac12L$ and $L$ open | Above the critical price the same law is known for variable selection. The factor 3, and exact constants for partitions, were not found |
| The critical price is twice the price where the loss diverges | *Few models:* a theorem in Gaussian noise, Birgé and Massart (2007) [O], Proposition 1, p. 44, and Corollary 1, p. 40, and Arlot's survey [O], Theorem 1, p. 10. For equal bins and likelihood it is nearly one: with penalty $cD/n$, any $c<\frac12$ fails when $f$ is uniform (Massart 2007 [O], Theorem 7.10, p. 238), any $c>\frac12$ gives an oracle inequality for Hellinger risk if $f$ is bounded away from zero (Theorem 7.9, p. 232), and $c=1$, which is AIC, optimises that bound (p. 236). *Many models:* Birgé and Massart (2007), pp. 51–52, get the factor two by optimising an upper bound, and their least penalty for partitions would be $L$, not $\frac12L$. Lebarbier [O], pp. 9–12, takes $\log\frac nD+2.5$ as least and $2\log\frac nD+5$ as best price, by heuristic and simulation. Sorba (2017) [O] proves failure below the first, and sufficiency above $2\log\frac nD$. For change points Arlot conjectures a ratio in $(1,2]$, and calls the jump in dimension and a sharp oracle inequality open (p. 70) | The rule is known, and so are few models and the lower half for partitions. Not found as a theorem for all partitions |

Our result does not settle Arlot's conjecture. He allows general signals and has no least width. His lower price is where the
*dimension* jumps, ours is where the *loss* diverges, and our [note](../oracle/notes/price-per-bin.md) reports no visible
jump in the number of bins there. There is such a jump at $L$ itself: the number of bins [halves](../oracle/entries/width-and-price.md#3-inside-the-window). Measured from that jump, the best price has ratio one to first order. Sorba has both below the same price $\frac12L$, the dimension only when there is no signal.

**In practice** the price is often taken from the largest jump in the number of pieces. Lebarbier (2019) [O], [paper](https://www.numdam.org/item/JSFS_2019__160_3_140_0.pdf), Table 1, p. 143, did this for step signals with $n=200$ and penalty $\alpha\frac Kn(2\log\frac nK+5)$. The $\alpha$ found was between $0.6\sigma^2$ and $1.2\sigma^2$, except in the easiest case. So that jump is nearer the full price than half of it.

**How Sorba's result gives our lower price.** This step is ours (**Paper**, not refereed). Take $N=1/w$ cells, noise variance $\frac1n$ in an orthonormal basis, and price $qL$ with $q<\frac12$ fixed. In his Proposition 8.7 put $l=\lceil n^{1/3}\rceil$.
Then $2\log\frac Nl=L+o(1)$, his condition holds for large $L$, and the loss is at least $c(q)\,n^{-2/3}L$ with high probability. Divided by $(L/n)^{2/3}$ this tends to infinity.

<a id="the-same-jump-for-variable-selection"></a>
**The same jump for variable selection.** Wu and Zhou observe $n$ normal variables with sparse means and choose among all subsets. Their penalty for $k$ variables is about $ck\log\frac nk$. The signals lie in an $\ell_p$ ball with $0\le p<2$.

* At $c=2$ the worst risk is the minimax risk, with its constant (Theorem 2). This proves a conjecture of Abramovich et al.
* For $c>2$ it is $(c/2)^{1-p/2}$ times that (Theorem 1). With $p=\frac23$ and $q=\frac c2$ this is $q^{2/3}$, which is our [law for high prices](../oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price). The exponent $\frac23$ is the one that one derivative gives for step functions.
* For $c<2$ the risk is of larger order (Theorem 3). For partitions this happens only at half the critical price. In between the order stays, and the loss is $s^2+2/s$ times the least, $s=(2q-1)^{1/3}$. That is 3 just below $q=1$ and grows without bound as $q\to\frac12$. The range is there since a noise bin needs two cuts.

Cavalier and Reiß (2014) [O], [doi](https://doi.org/10.1214/14-EJS889), pp. 433–434, have an explicit penalty for subsets when the noise variance differs between variables. By their own words it is minimax up to a factor 2, so it has no exact constant.

Wu and Zhou's result is for the worst signal, ours for one density. Partitions are not subsets of orthogonal variables, so neither implies the other.

**A formula that misleads for partitions.** Birgé and Massart (2007), (12) and pp. 51–52, define the least penalty by a formula and advise about twice that. For all partitions the formula gives $L$, so twice it is $2L$. But the loss
diverges only at $\frac12L$. They also say that below the formula the selected dimension is close to the largest (p. 51). For partitions and prices between $\frac12L$ and $L$ that is not so, by our Theorem 2. None of their propositions covers this case.

### Later papers on the critical price

*Search of 1 January 2027 by an AI agent, in OpenAlex and Semantic Scholar.* It went through 1779 papers that cite Birgé and Massart (2001, 2007), Castellan (2000, 2003), Boysen et al., Gao, Han and Zhang, Abramovich et al., Lebarbier (2005), Ninomiya (2005), Janson, Groeneboom (2011) or Arlot's survey, and the 16 that cite Wu and Zhou.
Of these 1206 were read by title, and the rest only went through a filter of key words. No paper from Sorba's thesis was found. There were also 39 free searches.

Not found: the factor 3, $C_\gamma$ or another exact constant over all partitions, a theorem for prices between $\frac12L$ and $L$, and the factor four as a correction of AIC. What came close is in the tables. Arlot's rejoinder (2019) [O], [arXiv:1909.13499](https://arxiv.org/abs/1909.13499), pp. 9–10, still has the jump in dimension for change points as an open problem.

Massart and Rivoirard (2025) [O], [arXiv:2504.17559](https://arxiv.org/abs/2504.17559), introduction only, have a sudden drop of the dimension at the least penalty, for nested models with random signs as noise. That is another case, since there is no search over partitions.

### Optimism of selected cuts

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| Training error is too small by more than the parameter count when the model is searched | Ye (1998) [O], [doi](https://doi.org/10.1080/01621459.1998.10474094), pp. 120–130: for any procedure and Gaussian noise of variance $\sigma^2$, the gap is $2\sigma^2D$ with $D=\sigma^{-2}\sum_i\operatorname{cov}(\hat\mu_i,y_i)$, the *generalized degrees of freedom* (Definition 1, p. 122, and Theorem 1, p. 123). He estimates $D$ by perturbing the data. In three simulated models with 100 observations, regression trees with 19 leaves used 65 to 79 of them (Table 1, p. 125). Efron (2004) [O], [doi](https://doi.org/10.1198/016214504000000692), (2.8) and (2.12)–(2.16), pp. 620–621: the same covariance, estimated by a parametric bootstrap. Tibshirani [O], [arXiv:1402.1920](https://arxiv.org/abs/1402.1920), Theorem 2 and (10), p. 6: an exact formula for the extra *search degrees of freedom* of best subsets with orthogonal predictors | Known |
| For fixed $k$ the correction is of order $n^{-2/3}$ | Hjort (2007) and Moss (2015), see [fixed-bin histograms](../oracle/note/fixed-bin/README.md#the-fixed-bin-precedent). Moss [O], Proposition 4.9.2, p. 131, gives the correction $\sum_j\sigma_jE\,W_j(Z_j)$, for KL and squared error | Known, in the thesis behind this project |
| The correction is **four** times the excess loss | Janson [O], [arXiv:1209.3867](https://arxiv.org/abs/1209.3867), (1.7)–(1.8), p. 2, credited to Groeneboom (2011) [N], [doi](https://doi.org/10.1214/EJP.v16-959): if $M=\max_t(W(t)-\gamma t^2)$ is attained at $V$, then $E\,W(V)=\frac43E M$ and $E\,\gamma V^2=\frac13E M$. The ratio is four | The identity is known for one cut. Its use as optimism, and the version for several cuts, were not found. Ye, Efron and Ninomiya (2005) do not have it either, [see below](#ye-efron-and-ninomiya) |
| The factor is not universal | Ninomiya (2005) [O], [doi](https://doi.org/10.1016/j.spl.2004.10.037), Theorem 1, pp. 241–242, and p. 243: Gaussian sequences with jumps of fixed size. With Brownian motion in place of the random walk, a jump costs 6. Ninomiya (2015) [O], [doi](https://doi.org/10.1007/s10463-014-0481-x), Theorem 2, p. 947, for independent data from an exponential family, and Nakajima and Ninomiya [O], [arXiv:2506.08760](https://arxiv.org/abs/2506.08760), Theorem 5, p. 15: a jump costs 6 in AIC, and other parameters 2, if the jumps tend to zero slowly as $n$ grows (Assumption 2). For jumps of fixed size the cost depends on the law of the data (Theorem 4). Grønneberg, Hermansen and Hjort (2026, dated 2014) [O], [arXiv:2602.21663](https://arxiv.org/abs/2602.21663), (6.1), p. 23: an AIC for regression with jumps of fixed size. Each jump costs the sum of its training gain and its extra loss, found by simulation. No slopes. Lunde et al. [O], [arXiv:2008.05926](https://arxiv.org/abs/2008.05926), (22)–(24), pp. 11–12: one split on pure noise | Known for jumps and for no signal |
| Perfect AIC over fitted partitions attains hindsight exactly when $n^2w\to\infty$ (Theorem 3) | Theorem 3.1 of Celisse and Theorem 5 of Arlot and Lerasle cover families that are not too rich | Not found |
| One sample suffices to estimate the correction | Subsampling the correction for fixed $k$: Moss (2015) [O], pp. 132–133. Lunde et al. simulate it | Partly known, for fixed $k$ |
| Below width $n^{-1/3}$, hindsight over the count loses to equal bins | Gao et al. explain why a logarithm appears. Simulations comparing the two kinds: Davies et al. (2009) [A], [doi](https://doi.org/10.1051/ps:2008005), Rozenholc et al. (2010) [O], [doi](https://doi.org/10.1016/j.csda.2010.04.021), where equal bins sometimes win and plain AIC does very badly over all partitions, and Simensen et al. [O], [arXiv:2505.22034](https://arxiv.org/abs/2505.22034), §5 | Not found as a theorem |
| Cuts at observations, chosen from the data | Kanazawa (1988) [O], [doi](https://doi.org/10.1080/03610928808829688), pp. 1404–1405: for a *fixed* number of bins, cuts that maximise a Hellinger criterion tend to the best cuts for $f$. No rate. Kanazawa (1992) [O], [doi](https://doi.org/10.1214/aos/1176348523), Theorem 1, p. 296: rate $n^{-2/3}$ and a constant for mean Hellinger distance, but for cuts at order statistics of *fixed* rank. Kanazawa (1993) [O], [doi](https://doi.org/10.1016/0167-7152(93)90205-W), Theorem 1: for equal bins the Hellinger width equals the AIC width. Jones (1995) [O], [doi](https://doi.org/10.1016/0167-7152%2894%2900183-9), p. 270, gives the short reason: both losses are multiples of $\int(\hat f-f)^2/f$ to first order | Known for blind cuts. No constant for data-chosen cuts |

**Why four and six agree.** Let $C=E\max(W-Q)$. If $Q$ is quadratic, scaling gives $E\max(W-aQ)=a^{-1/3}C$. So the excess
loss is $\frac C3$, the optimism is $\frac{4C}3$, and the ratio is 4. If $Q(u)=|u|/2$, the power is $a^{-1}$, the excess loss is $C$,
the optimism is $2C$, and the ratio is 2. With $C=\frac32$ the optimism is 3, and twice that is Ninomiya's 6. This needs jumps that shrink as $n$ grows. At a jump of fixed size the noise is not Brownian, and the ratio was below 2 in a [simulation](../oracle/reviews/fixed-count-cic-referee.md#findings). There the error of the cut, counted in observations, has a limit law, the place of the maximum of a two-sided random walk (Hinkley 1970 [O], [doi](https://doi.org/10.1093/biomet/57.1.1), pp. 2–3).
(**Paper**, [AI-refereed](../oracle/reviews/fixed-count-cic-referee.md).)

**Four without cuts** (2 January 2027). Watanabe (2010) [O, sections 2 to 5], [arXiv:1001.2957](https://arxiv.org/abs/1001.2957), (34)–(39), pp. 8–9: a smooth model with one parameter, whose loss is flat to fourth order. The mean loss exceeds its least value by $\frac Q2n^{-2/3}$, and the mean training loss is below it by $\frac{3Q}2n^{-2/3}$. So the gap is four times the excess. He does not state the ratio.
Pimentel [O], [arXiv:1207.4469](https://arxiv.org/abs/1207.4469), Theorem 3, p. 3, proves the identity of Groeneboom and Janson by a derivative in the size of the parabola. The general factor $a/(a-1)$ was not found ([check](../oracle/reviews/novelty-views.md#2-the-factor-four)).

### Ye, Efron and Ninomiya

*Read for one question: is the factor four known as a correction of AIC for fitted cuts on a slope?* We did not find it in these three papers.

* **Ninomiya (2005)** [O, whole paper] is the closest. For $m$ jumps of fixed size in a Gaussian sequence, Theorem 1 splits the gap of a fitted jump into two parts. One is what the misplaced jump costs in loss, the other is what it gains in training score. This is the split behind our factor.
  At jumps the two parts are equal after the random walk is replaced by Brownian motion, $\frac32$ each ((14)–(16), pp. 242–243). That step is an approximation there, not a limit theorem. It gives the penalty $6m$ for the jumps, plus 2 for each other parameter. So the 6 dates from 2005. Ninomiya (2015), Theorem 2, proves it for jumps that shrink.
  Exactly, at a jump of one standard deviation, the parts are 1.42 for the loss and 0.91 for the score (Table 1, p. 243). The gap is then 1.64 times the extra loss. This agrees with our finding of a ratio below 2 at jumps of fixed size. The paper has no slopes, no rate $n^{-2/3}$ and no factor four.
* **Ye (1998)** [O, pp. 120–130] has the general identity and no constant for cuts on a slope. He quotes Owen (1991) for a knot fitted to pure noise, which costs about 3 degrees of freedom, and adds that a knot at a clear change costs little more than a usual parameter (p. 122).
  On a smooth slope it is different. There the best cut is never sharply determined, and by our theorem the gap of order $n^{-2/3}$ is worth order $n^{1/3}$ degrees of freedom per cut.
* **Efron (2004)** [O, pp. 619–621, and a word search of the rest] compares covariance penalties with cross-validation. We found nothing on change points, knots or fitted cuts.

## Is anything contradicted?

I found nothing that is.

* **Hall (1990).** No conflict. His remark that AIC never gives the bin width that is best for $L^2$ (p. 451) is about
  densities on the whole line with power tails. For bounded densities that stay away from zero, both AIC and the KL loss
  want $n^{1/3}$ bins (p. 456). He adds a warning we should repeat: if $f$ vanishes fast at an end, the KL loss is infinite
  at that count, since some bin is empty. Then KL cross-validation stops at a smaller count, and AIC does not.
* **Hall and Johnstone (1992).** No conflict. They bound how well any rule can match hindsight for kernels, and we have rules that equal hindsight to second order for equal bins.
  Their unavoidable cost has order $\frac1n$, and our second-order term is larger ([above](#the-same-question-for-kernels)).

## What to cite and borrow

1. Cite Janson and Groeneboom for the factor four in `width-and-price`, section 4.
2. Cite Ninomiya (2005) beside it, for the split of the gap and the 6: the factor is 2 at a shrinking jump and 4 on a slope. Cite Ye (1998) and Efron (2004) for the gap as a covariance.
3. Cite Hall and Marron (1987), Mammen (1990), Hall and Johnstone (1992) and Grund, Hall and Marron (1994) first for second-order loss, and Arlot and Lerasle, Theorem 6, for equal bins. The last one explains why a perfect correction does not help.
4. Cite Arlot's survey, p. 70, for the open problem, with the caveat above, and Massart (2007), pp. 232–238, for equal bins.
5. Cite Banerjee and McKeague [O], [arXiv:0708.1820](https://arxiv.org/abs/0708.1820), Theorem 2.1, pp. 4–5: a fitted split and
   both heights move together at the cube-root rate. They correct a claim of Bühlmann and Yu that the heights are faster.
6. The essential histogram, Li et al. [O], [arXiv:1612.07216](https://arxiv.org/abs/1612.07216), takes the fewest bins inside a
   confidence set. Its guarantees concern probabilities and modes, not squared error.
7. In [`width-and-price`](../oracle/entries/width-and-price.md#earlier-work), "Earlier work" cites Hjort through the thesis, while the
   fixed-bin note cites his report by page. Use the latter.

## Where I looked

arXiv (search and full text), OpenAlex, Crossref and web search. Terms: AIC, cross-validation, second order,
ISE and MISE, minimal penalty, slope heuristics, irregular histogram, change points, optimism, search degrees of freedom,
cube root, parabolic drift.
Castellan, Kanazawa, Massart, Rozenholc, Rudemo and Taylor were read in the owner's library. The page numbers for Rozenholc's results are left out, since that copy is a preprint.

## Not opened

See [Papers to fetch](to-fetch.md). Of Birgé and Massart (2001) and of Sorba's thesis only the parts on penalties were read, and not all proofs. For Lebarbier and for Comte and Rozenholc the report and the preprint were read, so the journal pages differ.
