# Optimal and data-dependent knots: what is in print

*Quick literature check, 2 January 2027, by an AI agent. Nothing here is checked by a human. "Not found" means a short search, see the last section.*

Marks: **[O]** the cited statement was read in the source. **[A]** abstract only. **[S]** second hand, through the paper named. **[me]** my own step or inference, not in print as far as I saw.
Order $s$ means degree $s-1$. Already covered in the repository and not repeated: Kogure, Huang and Studden, Barron, Birgé and Massart, Castellan, Lebarbier, Ye, Boysen et al., Gao, Han and Zhang.

## 1. The hindsight oracle for splines

**Not found**, neither for splines nor for discontinuous piecewise polynomials of degree at least one: no sharp constant, no knot count, no gain over knots fixed in advance. What is near:

| Source | What it has | Why it is not the same |
|---|---|---|
| Donoho and Johnstone (1994), [doi](https://doi.org/10.1093/biomet/81.3.425), p. 436 **[O]** | An oracle for "variable-knot least-squares splines" is compared with selective wavelet reconstruction, up to constants and logarithms. They know of no proof that existing fits of variable-knot splines come near the ideal | The ideal is an infimum of risks. The knots do not see the noise. Rates only |
| Creutzig, Müller-Gronbach and Ritter (2006), [arXiv:math/0612313](https://arxiv.org/abs/math/0612313), Theorem 2, p. 3 **[O]** | Best piecewise polynomials with $k$ free knots, no continuity asked, for an $m$-fold integrated Wiener process. Knots may depend on the path. Exact constant in the sup norm, through a stopping time. In $L_p$, $p<\infty$, two bounds whose constants differ. They conjecture that the upper one is sharp | The path is the target. In our problem the noise is projected and the target is smooth |
| Chen (1987), [doi](https://doi.org/10.1016/0047-259X(87)90087-X) **[A]** | Regression by piecewise polynomials on $m^d$ equal cubes. FPE picks degree and $m$ with asymptotically minimal squared prediction error | A list of regular grids, so no free knots. This is the nearest spline-like analogue of Stone (1984) |
| Shen, Han and Han (2020/2022), [arXiv:2004.10922](https://arxiv.org/abs/2004.10922), Theorem 2.1, p. 5 **[O]** | Oracle inequality for least squares with $k$ free pieces, factor $1+\delta$ on the approximation error | The comparison is with approximation error plus a price, not with the loss of the best knots for the sample. Constants not given |

## 2. Optimal knot density before the data

### Approximation alone

All results below give the same density of knots, $|f^{(s)}|^{\sigma}$ normalised with $\sigma=(s+\frac12)^{-1}$ in $L^2$. Smoothness of the joins changes only the constant.

* **Discontinuous pieces.** Burchard and Hale (1975), [doi](https://doi.org/10.1016/0021-9045(75)90084-2), Theorem 1.1, pp. 129–130 **[O]**: the exact limit for $L^p$, for instance if $f\in W^{s,1}$. They credit earlier work of Sacks and Ylvisaker, McClure, de Boor, Dodson and others. Burchard (1977), [doi](https://doi.org/10.2307/1997935), record only.
  McClure (1975), [doi](https://doi.org/10.1090/qam/463769) **[S]**, through Barrow and Smith: the limit of the knots.
* **Smoothest splines.** Barrow and Smith (1978), [doi](https://doi.org/10.1090/qam/508773) **[O]**. For $f\in C^s[0,1]$, Theorem 2:
  $$N^s\operatorname{dist}(f,S_N^s)\to\Big(\tfrac{|B_{2s}|}{(2s)!}\Big)^{1/2}\|f^{(s)}\|_{\sigma}.$$
  Theorem 1 is the same for a grid $t(i/N)$ with $t\in C^1$, $t'>0$. Theorem 3 is the limit of the best knots.
  Claeskens et al. (2009), p. 535 **[O]**, say that the grid result also holds for $f\in W^s$.
* **Their class allows knots to merge.** $S_N^s$ has at most $N-1$ knots "counting multiplicities" (p. 293). This matters in section 5.
* **$s=2$ is special.** The constants for continuous and discontinuous linear pieces agree, both $1/\sqrt{720}$ (Table 1, pp. 294). If $f''>0$ the best discontinuous fit with free knots is itself continuous.
* **All joins in between.** Pence (1987), [doi](https://doi.org/10.1016/0021-9045(87)90109-2), Theorems 1 and 2, pp. 7 and 11 **[O]**: knots of multiplicity $r$, $1\le r\le s$, $L^p$, $f\in C^s$. Explicit constants. Going from odd $r$ to $r+1$ gains nothing. So cubic pieces that are only continuous ($s=4,r=3$) approximate as well as discontinuous ones. Pence and Smith (1982), *SIAM J. Math. Anal.* 13, is the case $r=1$ **[S]**.
* De Boor (1973), [doi](https://doi.org/10.1007/978-3-0348-5979-0_3), and (1974), [doi](https://doi.org/10.1007/bfb0069121): records only.

### With noise

* **Agarwal and Studden (1980)**, [doi](https://doi.org/10.1214/aos/1176345203) **[A]**: regression, least squares splines of order $d$, $g$ "sufficiently smooth". The IMSE is minimised over the allocation of observations, the knots and their number. This is the regression analogue of our design result, ten years before Huang and Studden. I could not open it. **Read it before any claim on design.**
* **Cattaneo, Farrell and Feng (2020)**, [arXiv:1804.04916](https://arxiv.org/abs/1804.04916), Theorem 4.2, pp. 13–14 **[O]**: random design, grids generated by a continuous density $g$ bounded away from zero, target differentiable with a Hölder condition. In one dimension and order $s$,
  $$\mathrm{IMSE}\approx \frac{\kappa J}{n}\int\frac{\sigma^2}{p_X}\,g\,w+\kappa^{-2s}\eta\int\frac{(\mu^{(s)})^2}{g^{2s}}\,w .$$
  $J=1$ for splines with simple knots and $J=s$ for discontinuous pieces. They optimise the number of knots $\kappa$. I did not see them optimise $g$.
  **[me]** Pointwise minimisation gives the count per length $(2s\eta\,\mu^{(s)2}p_X n/(J\sigma^2))^{1/(2s+1)}$. The weight $w$ cancels.
* **Density estimation.** The density is Huang and Studden (1990), section 5, as the repository has. No other source found for a sharp infimum over *all* grids when $s\ge2$. For $s=1$ that is Kogure.
* **[me] What smooth joins are worth before the data.** With multiplicity $r$ the leading risk is proportional to $c_{s,r}^{1/(2s+1)}r^{2s/(2s+1)}$, with $c_{s,r}$ the squared constant of Pence. For $s=2$ the constants agree, so discontinuous lines cost $2^{4/5}\approx1.74$ times as much as continuous ones. For $s=4$ the factor is about 2.44.

## 3. Free knots and their price

### Rates

* **Shen, Han and Han** **[O]**, (1.4), p. 2, and Theorem 2.1 with Proposition 2.2, pp. 5–6. Degree $d$, $d_0$ continuous derivatives ($d_0=-1$: jumps allowed), $k$ pieces, knots at design points. The minimax risk is of order
  $$\sigma^2k\log\log(16n/k)\ \text{ for }2\le k\le k_0,\qquad \sigma^2k\log(en/k)\ \text{ for }k>k_0,\qquad k_0=\Big\lfloor\tfrac{d+1}{d-d_0}\Big\rfloor+1 .$$
  For continuous lines $k_0=3$. So with many pieces **smoothness does not remove the logarithm**. Their penalty has an unspecified constant $\tau$ (Remark 2.3).
* **Stone and Huang (2002)**, [doi](https://doi.org/10.1016/S0378-3758(02)00280-X), record only, and Stone (2005), [doi](https://doi.org/10.1016/j.jspi.2003.05.002) **[A]**: rates for free-knot splines, no constants in the abstract.
* **Mammen and van de Geer (1997)**, [doi](https://doi.org/10.1214/aos/1034276635), pp. 387–388 **[O]**: a penalty on the total variation of a derivative gives a spline with knots chosen by the data. Optimal rates over bounded variation classes.
* **Tibshirani (2014)**, trend filtering, [arXiv:1304.2986](https://arxiv.org/abs/1304.2986) **[O for (5), A for the rate]**: the same rate.
* **Yu, Chatterjee and Xu (2022)**, [arXiv:2007.09910](https://arxiv.org/abs/2007.09910), Theorem 1, pp. 9–10 **[O]**: change points in discontinuous piecewise polynomials with a price per piece. If the $l$-th derivative jumps, the location error, as a share of the interval, is of order $(\log n/n)^{1/(2l+1)}$ for fixed sizes.
* Known kinks are easier if continuity is imposed. Feder (1975), [doi](https://doi.org/10.1214/aos/1176342999) **[A]**, and Hansen (2017), [doi](https://doi.org/10.1080/07350015.2015.1073595), p. 228 **[O]**: the estimates are asymptotically normal.

### Is a sharp critical price known?

**Not found for $s\ge2$.** Upper bounds with unspecified constants only.

**[me] A guess to test.** One bin of pure noise needs two cuts, which is why histograms explode at half the critical price. The smallest local bump of smoothest splines of order $s$ needs $s+1$ knots. This also fits $k_0$ above: for continuous lines three inner knots, so four pieces, bring back $\log n$. If the analogy holds, the price at which the fit explodes is spread over $s+1$ knots.

### Degrees of freedom of a free knot

| Situation | Cost of the location | Source |
|---|---|---|
| A true jump | penalty 6, that is 3 degrees of freedom | Nakajima and Ninomiya (2025), [arXiv:2506.08760](https://arxiv.org/abs/2506.08760), (16), p. 15, and p. 4 **[O]** |
| A true kink, fit continuous | penalty 2, that is 1 degree of freedom | The same, abstract and p. 4 **[O]** |
| A knot searched in pure noise | about 3 | Owen (1991) **[S]**, through Ye (1998), [doi](https://doi.org/10.1080/01621459.1998.10474094), p. 122 **[O]** |
| Knots from an $\ell_1$ penalty | 0 on average: $\mathrm{df}=E[\text{knots}]+k+1$ for degree $k$ | Tibshirani (2014), (5) **[O]**. Shrinkage pays for the search |
| A knot on a smooth curve, no true kink | **Not found** | This is our case |

Luo and Wahba (1997), [doi](https://doi.org/10.1080/01621459.1997.10473607) **[A]**, raise the question for adaptive splines and for MARS. The numbers used in Friedman (1991), [doi](https://doi.org/10.1214/aos/1176347963), and in Friedman and Silverman (1989), [doi](https://doi.org/10.1080/00401706.1989.10488470), were not checked.

### Practice

Lindstrom (1999), [doi](https://doi.org/10.1080/10618600.1999.10474817) **[A]**, penalises **coalescing knots**, and reports no increase in loss in simulations. Miyata and Shen (2005), [doi](https://doi.org/10.14490/JJSS.35.303) **[A]**, do the opposite and allow several knots at one place. Mao and Zhao (2003), [doi](https://doi.org/10.1046/j.1369-7412.2003.00422.x) **[A]**, choose the number by GCV. Zhou and Shen (2001), [doi](https://doi.org/10.1198/016214501750332820) **[A]**, move knots to repair stepwise search.

## 4. How many knots suffice

These results are about *penalised* splines with knots fixed in advance. None is about allowed places for free knots.

* **Li and Ruppert (2008)**, [doi](https://doi.org/10.1093/biomet/asn010) **[A]**: if the number of knots grows fast enough, its rate does not affect the limit law. The nearest in form to "only the order matters".
* **Claeskens, Krivobokova and Opsomer (2009)**, [doi](https://doi.org/10.1093/biomet/asp035), Theorem 1, p. 534 **[O]**: few knots, $K\sim n^{1/(2p+3)}$ for degree $p$, behave like regression splines. Many knots, $K\sim n^\nu$ with $\nu\ge1/(2q+1)$ and penalty order $q$, behave like smoothing splines. Fewer knots give the better rate when $f$ is smooth enough (p. 535).
* **Xiao (2019)**, [doi](https://doi.org/10.1214/19-EJS1541) **[A]**: the same two regimes for three kinds of penalised splines.
* **Ruppert (2002)**, [doi](https://doi.org/10.1198/106186002853), p. 737 **[O]**: the common belief is that one can have too few knots but not too many. He found examples where too many hurt.

Not found: how the loss of the best subset of $m$ allowed knots approaches that of free knots, for any $s$.

## 5. Would "another rate for $s\ge2$" be new?

**No such statement found.** But the mechanism is classical, and the claim as worded looks wrong.

**What overlaps.** Smoothness of the join decides how sharply a knot is located. Feder, Hansen, and Yu et al. have this for true change points, Nakajima and Ninomiya for its price, and Shen et al. for logarithms. So the exponent would be seen as a consequence of a known contrast. New would be the hindsight loss on a smooth curve, and constants.

**What decides is the join, not $s$ [me, heuristic].** With $r$ allowed knots per natural length:

1. *Discontinuous pieces of any degree.* Moving a cut by $\delta$ changes the loss like Brownian motion, by $\delta^{1/2}$. So the rate is $r^{-1/2}$, as for histograms.
2. *Simple knots that stay apart.* The derivative of the loss in the knot is like an $(s-2)$-fold integrated Brownian motion. So the excess has order $r^{-3/2}$ for $s=2$ and $r^{-2}$ for $s\ge3$.
3. *Simple knots that may merge.* Then the infimum includes jumps, by merging $s$ knots. If jumps occur in the best fit with positive density, the rate is $r^{-1/2}$ again for every $s$. A list with one knot per place can only imitate a jump by a ramp of width about $1/r$.

*Why jumps should occur.* Let $V_0$ be the lines on a fixed partition, with jumps. Take noise that is huge and orthogonal to $V_0$. Every space not inside $V_0$ then picks up noise, so the best space is near $V_0$. Nearby noise has positive probability. This is a sketch, since compactness and the rough part of the noise are not treated.

*Small check.* Continuous lines, $f=Ax^2$ on a grid of $N$ cells, white noise, exactly 3 inner knots, full search, 400 samples. Share of samples where the best knots include two neighbours:

| | $N=20$ | $N=40$ | $N=80$ |
|---|---|---|---|
| $A=40$ | 0.28 | 0.19 | 0.18 |
| $A=120$ | 0.04 | 0.02 | 0.02 |

It falls and then levels off, which fits point 3 but does not prove it. The error for $A=40$ is about 0.02, for $A=120$ about 0.01. With 3 knots fixed this is not the full oracle. Script: `coalesce.py` in this folder.

**So** state the claim for a class of joins, and say whether knots may merge or must keep a distance. With a least distance, points 1 and 2 would give the contrast.

## Limits of the search

* Short: a few minutes of tool time, about 35 queries in Semantic Scholar, OpenAlex and arXiv through Paperpile or directly, plus the owner's library. Crossref was not queried separately. Two citation lists were opened: the 50 most cited of 147 papers citing Agarwal and Studden (titles only), and the 15 citing Stone and Huang.
* **Blocked.** Direct downloads from Project Euclid returned web pages, not papers. A second batch, which included web archive copies of them, was refused by the permission check, and I did not pursue those papers further. So Agarwal and Studden, Friedman (1991), Xiao, and Hansen and Kooperberg (2002), [doi](https://doi.org/10.1214/ss/1023798997), were not read. A chapter on free knots at research.fredhutch.org was outside the network allowance.
* Not opened, no copy at hand: Stone and Huang, Li and Ruppert, Chen, Lindstrom, Feder.
* Formulas from scans were read as extracted text. Check constants against the page before quoting them.
* Not searched: theses, books other than through hits, signal processing, and computer graphics.

## Read first

1. Agarwal and Studden (1980). It decides what is left to claim on design.
2. Shen, Han and Han (2020). The price of free knots by smoothness.
3. Pence (1987), with Barrow and Smith (1978). Constants for every kind of join, and merging knots.
