# The taut string and monotone densities: what was known

**Short answer.** The constant $G$ is known for monotone problems, and so is the number of bins, $2G$ per unit. Both are in Meyer and Woodroofe (2000) for regression, and the first is in Durot (2007) for densities.
For one unknown mode and $L^1$ loss, Birgé (1997) has a close relative of the string with the same constant as for a known mode. No paper here has a risk constant for the string itself, several unknown modes with a sharp constant, or the limit of the mean *squared* error for densities. That does not show that these are new. One paper whose abstract seemed to contradict us [does not](#the-weighted-bound-of-shashiashvili): its theorem is about a weighted loss.

*Literature check of 31 December 2026 by an AI agent, for thread F9. No human has read this.*

**Marks.** [O] opened: I read the passage cited, not the whole paper. [A] abstract, or another paper's account, only. Pages of arXiv papers are those of the arXiv file. $Z=\arg\max_t(W(t)-t^2)$ and $G=4^{2/3}\operatorname{Var}Z\approx0.664$.

## Our statements and the closest earlier results

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| The string has the risk $G\,n^{-2/3}\int(f\lvert f'\rvert)^{2/3}$ ([Theorem 1](../oracle/entries/taut-string.md#1-the-constant)) | Durot (2007) [O], [arXiv:0708.2219](https://arxiv.org/abs/0708.2219), Theorems 2 and 6, pp. 4-8: the same limit in probability for Grenander, $f$ monotone, $f$ and $\lvert f'\rvert$ bounded away from zero, $f'$ Hölder. Meyer and Woodroofe (2000) [O], [doi](https://doi.org/10.1214/aos/1015956708), Theorem 2, p. 1090: in mean for isotonic regression with normal errors. The [$L^1$ analogue](#the-older-results-in-l1) is Groeneboom's (1985) [O] | Constant known for monotone $f$. That the string is locally a monotone fit is [known in regression](#the-string-is-locally-a-monotone-fit). Not found: the risk of the string, unknown modes, the limit in mean for densities, $f\in H^1$ |
| $0.6635<G<0.6645$ | Groeneboom (2011) [O], [arXiv:1011.0028](https://arxiv.org/abs/1011.0028), (2.10), p. 6, and Groeneboom and Wellner (2001) [O], [doi](https://doi.org/10.1198/10618600152627997), Table 4, p. 399: $\operatorname{Var}Z\approx0.26355964$. Meyer and Woodroofe [O], p. 1092: simulated $(0.644,0.655)$, which is too low | Value known. Certified bounds not found |
| The string has about $2G\,n^{1/3}\int(f'^2/f)^{1/3}$ bins ([note](../oracle/notes/string-budget.md#2-the-number-of-bins-of-the-string)) | Meyer and Woodroofe [O], Corollary 4, p. 1090: proved in mean for isotonic regression. Groeneboom (2011) [O], Lemma 3.1, p. 19: for Grenander, sketch of proof. Lemmas 2.3 and 2.4, pp. 8-9: the constant | Known for monotone fits. Not found for the string |
| The count is twice the risk, in the local model | Meyer and Woodroofe [O], pp. 1084 and 1092: ratio $0.504$ by simulation, and Stein's identity. Exact by Groeneboom (2011) [O], Remarks 2.6 and 2.7, pp. 10-11, who does not state it | Known in substance |
| One third of the loss is bias, two thirds noise | None in the papers below | Not found |
| The string beats every partition fixed before the data | Birgé (1989) [O], [doi](https://doi.org/10.1214/aos/1176347380), Theorem 1, p. 1537: in $L^1$, Grenander is within a constant factor of a bound for the best fixed partition. Pp. 1546-1547: remarks on the sharp constant | Known up to constants, for decreasing $f$. The strict gain was not found |
| No rule has the constant $C$ uniformly near $f$ ([Theorem 6](../oracle/entries/taut-string.md#4-the-string-as-a-pilot)) | Birgé (1987) [O], [doi](https://doi.org/10.1214/aos/1176350488), Theorem 1, p. 1000, and Remark 4, p. 1004: minimax bounds in $L^1$ over all decreasing or unimodal densities with $HL$ bounded, and no uniform rate without that bound. Cator (2011) [O], [arXiv:0805.1855](https://arxiv.org/abs/0805.1855), Theorem 1.4, p. 4, and Theorem 6.2, p. 31: optimal rate at a point near a given $f$ | Rates known. Constants for squared error not found |
| Natural length $(f/(nf'^2))^{1/3}$ | Birgé (1989) [O], p. 1535 and (3.8), p. 1545: $4^{1/3}$ times this, for $L^1$ | Known |

## Why their constants are ours

* **Durot.** Her limit at $p=2$ is $\mathbb EZ^2\int|4ff'|^{2/3}=G\int(f|f'|)^{2/3}$.
* **Meyer and Woodroofe.** Their constants are $b=\mathbb E\,\widetilde W'(0)^2$ for the risk and $a+b$ for the number of levels, with $a=-\mathbb E\,\widetilde W(0)$ and $\widetilde W$ the convex minorant of $W(t)+\frac12t^2$. By Remarks 2.6 and 2.7 of Groeneboom (2011) both $a$ and $b$ are the second moment
  of the place where $W(t)-\frac12t^2$ is largest. That is $2^{4/3}\operatorname{Var}Z=G$. So the risk is exactly half the number of levels, times the noise variance. They have 0.504 for this factor, by simulation. Their Corollary 4 lacks a factor $n^{1/3}$ in print. It is in the proof.
* **Their simulated range for $b$, $(0.644,0.655)$, misses $G$.** Ours is right: $0.6635<G<0.6645$ in Lean. Groeneboom also finds their numbers too low (Remark 2.6).

## Birgé's worst case

Birgé (1987, 1989) uses $L^1$ loss and all decreasing densities at most $H$ on an interval of length $L$. Put $S=\log(1+HL)$. He finds that the largest risk is $(S/n)^{1/3}$, up to constants, and that the *logarithm* comes from letting the bins grow.

| | Bound for the largest risk, times $(n/S)^{1/3}$ | Where |
|:--|:--|:--|
| Any estimator, decreasing densities | at least 0.195 | 1989, (1.4), p. 1533, $n\ge39S$ |
| A histogram with unequal bins, chosen from $H$ and $L$ | at most 1.95 | [1987b](https://doi.org/10.1214/aos/1176350489) [O], Theorem 1, p. 1015 |
| The Grenander estimator, decreasing densities | at most 4.74 | 1989, (4.3), p. 1547, $n\ge40S$ |
| Any estimator, unimodal densities, unknown mode | at least 0.25. Some estimator has at most 10.9, but it cannot be computed in practice | 1987, Remarks 1 and 3, pp. 1003–1004 |

![Equal bins against bins that grow by a fixed factor](../oracle/notes/birge-bins.png)

*A simulated sample of 1000 from $f(x)=H/(1+60x)$, with $H\approx14.6$. Code: [birge.py](../oracle/sim/tautstring/birge.py).*

**The hardest density is a hyperbola,** $f(x)=H/(1+tx)$. Groeneboom told him that it maximises $\int|ff'|^{1/3}$ over the class (1987, Remark 6). In our words: $1/f$ is linear, so each natural length $(f/(nf'^2))^{1/3}$ is a fixed share of the distance to the pole of $f$ and holds
the same expected number of observations. So the best bins grow by a fixed factor and have equal counts. There are about $S^{2/3}n^{1/3}$ of them (**Paper**, this argument).

**His histogram** (1987b, section 2) has $p=\lceil t\rceil$ bins with $t=(2S)^{2/3}n^{1/3}+\frac23S$, each longer than the last by the factor $e^{S/t}$. The proof is half a page: the growth makes the bias at most $e^{S/t}-1$, whatever the decreasing density, and the noise is at most $(p/n)^{1/2}$.
If $H$ and $L$ are unknown, he estimates them from the first few and the last observations and loses little (Theorem 2, p. 1017).

**The lower bound** (1987, section 2). Go down the hyperbola in $p$ steps, each longer than the last by a fixed factor. At every step toss a coin: one flat step, or the same step with a jump in the middle. All $2^p$ densities are decreasing. The steps are just too small for the sample to tell which way the coin fell, so any estimator
gets a fixed share of them wrong. This is the same kind of staircase as in the worst case of the string.

**The bound for the Grenander estimator** (1989, Theorem 1). Take any partition. Compute the estimator inside each bin, then glue the pieces and restore the order. Restoring the order never increases the $L^1$ error, and the result is the Grenander estimator of the whole sample. So it is as good, up to a factor 2 and a constant in the noise,
as the best partition fixed before the data, for *every* $n$ and every decreasing $f$. This does not carry over to squared error, where one bin alone can have infinite risk ([note](../oracle/notes/taut-string-limit.md), Remark 3).

**The conjectured constant is right, as far as we can compute.** The bounds 4.74 and (4.2) assume $\mathbb E\sup(F_n-F)\le\sqrt{\pi/(8n)}$ for all $n$, which he takes from a conjecture of Birnbaum and McCarty (p. 1537). The mean is $Q(n)/(2n)$ for $n\le25$, where $Q(n)=1+\frac{n-1}n+\frac{(n-1)(n-2)}{n^2}+\dots$ (exact arithmetic).
If the formula holds for all $n$, the bound holds at all 3039 values we tried, up to $n=198{,}000$ and with every $n$ below 3000. (**Simulation** in our list of marks: numbers, no proof. Code: `birge.py`.)

**What the bins are worth** (**Simulation**, same code). Mean $L^1$ error for $n=1000$. The bins in the first two columns have the best number for that density.

| Density | Equal bins | Bins that grow by a fixed factor | Grenander |
|:--|--:|--:|--:|
| Hyperbola with $HL=145$ | 0.365 | 0.158 | 0.127 |
| $2(1-x)$, growing bins still made for $HL=145$ | 0.084 | 0.130 | 0.080 |

So growing bins guard against the worst case and lose elsewhere. The Grenander estimator needs neither $H$ nor $L$ and wins both times.

**Compared with us.** These numbers cannot be compared with the worst case of the string in the [entry](../oracle/entries/taut-string.md), since the loss and the class differ. The message is the same: the limit at a fixed $f$ is not uniform in $f$.
Birgé (1989) also says that the Grenander estimator "automatically adapts to the shape of $f$ in order to pick an approximately optimal subdivision" without a smoothing parameter (p. 1535). That is what we say about the string.

## One unknown mode: Birgé's estimator and the string

[Birgé (1997)](https://doi.org/10.1214/aos/1069362733) [O] fits unimodal densities when the mode is unknown. For every possible mode $t$, take the convex envelope of $F_n$ to the left of $t$ and the concave envelope to the right. Keep the $t$ for which the result is closest to $F_n$ in the largest distance. The slope is the estimator.

* **An unknown mode costs almost nothing in $L^1$.** For every unimodal density and every $n\ge5$ the risk is at most $6n^{-1/2}$ above that of the Grenander estimator with the true mode (Corollary 1, p. 975). The main error is of order $n^{-1/3}$. So the constant is the same: $0.82\int|ff'/2|^{1/3}$ (Remark, p. 976, for smooth $f$).
* **The reason is short** (Lemma 1, p. 976). Two such fits with different modes cross only once. So their $L^1$ distance is twice the largest distance between their distribution functions, and that is of order $n^{-1/2}$.
* **It is nearly the taut string** (**Paper**, this argument, for a tube so wide that the string has one mode). Left of its mode the string is convex and touches only the upper wall. So it is the convex envelope of $F_n+\varepsilon$ there. Right of the mode it is the concave envelope of $F_n-\varepsilon$. Both have the slopes of Birgé's envelopes.
  The two differ in how the sides are joined: he picks a point, and the string lays one straight piece between the walls. The string can have any number of modes, which his estimator cannot.
* **In numbers** (**Simulation**, $n=1000$, normal density, 100 samples, the narrowest tube with one mode). The two slopes are equal in 71 percent of the gaps between neighbouring observations. Their $L^1$ distance is 0.029. Their errors are 0.110 for the string and 0.106 for Birgé. Code: [birge1997.R](../oracle/sim/tautstring/birge1997.R).

So for one unknown mode and $L^1$ loss the counterpart of our Theorem 1 has been known since 1997, for a close relative of the string. For squared error the argument does not work, since a short high bin at the mode matters there.

[Baraud, Halconruy and Maillard](https://arxiv.org/abs/2205.10524) [O], Theorem 3, p. 15, have an $L^1$ bound for densities with several monotone pieces at unknown places, for another estimator. It holds for all $n$, with the leading term $41.3\,(R/n)^{1/3}$, where $R$ plays the part of $S$. It gives no sharp constant.

## The string of a Brownian path

Lifshits and Setterqvist ([2014](https://arxiv.org/abs/1405.1651) [O], Theorems 1.1 and 1.2) study the taut string in a tube of radius $r$ around a Brownian path without drift. Its mean squared slope is $\mathcal C^2/r^2$, and they simulate $\mathcal C\approx0.63$. [Schertzer](https://arxiv.org/abs/1509.07343) [O] has a formula for the constant and a central limit theorem. $\mathcal C$ is not our $C$.

This is the string where $f$ is **flat**, while $G$ belongs to slopes. On a stretch of length $\ell$ where $f$ is constant, it says that the slope of the string has the squared error
$$\mathcal C^2\,\frac{f^2\ell}{(n\varepsilon)^2},\qquad \mathcal C^2\approx0.40$$
(**Paper**, a sketch by scaling, for $1/n\ll\varepsilon\ll n^{-1/2}$). For a uniform sample with $n=3\cdot10^5$ and $\sqrt n\,\varepsilon=0.05$ we get 0.40. With heights from the counts the factor is about 2.3 in place of 0.40 (**Simulation**, same code).
It explains the lower limit on the tube in our Theorem 1: the flat stretches are negligible against $n^{-2/3}$ exactly if $n^{2/3}\varepsilon\to\infty$.

## The weighted bound of Shashiashvili

We say that the Grenander estimator $\hat f$ has infinite squared error risk if $f(0)>0$. The abstract of [Shashiashvili (2020)](https://doi.org/10.1017/prm.2020.27) [O, whole paper] announces the bound $2n^{-1/2}$ for the quadratic risk of this estimator. **There is no contradiction. The theorem has a weight $x$ in the loss, which the abstract does not mention.**

* **Theorem 1.2.** For every nonincreasing density on $[0,1]$ and every $n$, with probability one and in mean,
$$\int_0^1(\hat f-f)^2\,x\,dx\le2\sup_x|F_n(x)-F(x)|,\qquad \mathbb E\int_0^1(\hat f-f)^2\,x\,dx\le\frac2{\sqrt n}.$$
* **Theorem 1.3.** If $f$ is constant on the intervals $[a_i,b_i)$, then $\mathbb E\sum_i\int_{a_i}^{b_i}(\hat f-f)^2(x-a_i)(b_i-x)\,dx\le\frac4n$.

We followed both proofs, which use integration by parts and Marshall's inequality, and found no gap.

*A check with $n=1$ and $f=1$.* The estimator is $1/X$ on $[0,X]$. Its weighted loss is exactly $1-X$, below the bound $2\max(X,1-X)$. Its loss without the weight is $\frac1X-1$, which has infinite mean. So the weight is what makes the bound possible. It removes the trouble at the left end, where the first bin can be very short and very high.
For $n=100$ the mean weighted loss is 0.023, and the bound is 0.2. The loss without the weight has median 0.05, but one of 10,000 samples gives 646 (**Simulation**, [grenander-weight.R](../oracle/sim/tautstring/grenander-weight.R)).

*Compared with us.* For one fixed smooth $f$ the order $n^{-1/2}$ is larger than our $n^{-2/3}$. The strength of his bound is that it holds for every $n$ and every nonincreasing $f$. He asks whether $n^{-2/3}$ is possible in this generality (1.14). So his paper says nothing against $G$.

*One line to read with care.* For uniform $f$ the paper quotes, in (1.15), a mean loss without weight of order $\frac{\log n}n$ from earlier work. That mean is infinite for every $n$, since $\int\hat f^2\ge1/(n^2X_{(1)})$ with $X_{(1)}$ the smallest observation. Groeneboom's report (p. 8) has this order for a limit in law, and that is how we read it. The theorems do not use the line.

## The older results in $L^1$

All of these were read at the pages named. None has a limit for squared error.

| Paper | Result | Conditions |
|:--|:--|:--|
| Groeneboom, *Estimating a monotone density*, read as CWI report MS-R8403 (1984), 14 pages, whole. Printed in 1985 in the Berkeley conference for Neyman and Kiefer, vol. 2, 539–555 | Theorem 3.1, p. 6: $n^{1/3}\lVert\hat f-f\rVert_1$ is asymptotically normal around $2\,\mathbb E\lvert Z\rvert\int\lvert\frac12ff'\rvert^{1/3}$, with fluctuations of order $n^{-1/6}$. $2\,\mathbb E\lvert Z\rvert\approx0.82$ (p. 8). Sketch of proof. He says that nothing seems to be known about the $L^2$ distance (p. 8) | $f$ decreasing on a bounded interval, $f''$ bounded and continuous, $f'\ne0$ |
| Groeneboom, Hooghiemstra and Lopuhaä (1999), [doi](https://doi.org/10.1214/aos/1017938928), pp. 1316–1320 | Theorem 1.1, p. 1317: the same, with full proof | $f$ on $[0,1]$ bounded and bounded away from zero, $\lvert f'\rvert$ too, $f''$ bounded |
| Durot (2002), [doi](https://doi.org/10.1007/s004400100171), pp. 222–227 | Theorem 2, p. 225: the same for isotonic regression. Theorem 3, p. 226: in white noise | $f$ decreasing, $f'\ne0$, $f''$ bounded, errors with more than 12 moments |
| Groeneboom and Wellner (2001), pp. 388–400 | Table 4, p. 399: $\mathbb E\lvert Z\rvert\approx0.41273655$ and $\mathbb EZ^2\approx0.26355964$ | numerical, no certified bounds |

## Davies and Kovac (2001): rates for the string

[Davies and Kovac (2001)](https://doi.org/10.1214/aos/996986501) [O] study the string in regression, $y(t_i)=f(t_i)+\varepsilon_i$ on a grid, in a tube of radius $C/\sqrt n$. Theorem 6, p. 22, assumes that $f$ has finitely many local extremes, $f'$ vanishes only there, $f''$ is bounded and not zero there, and the errors are independent, with one sub-Gaussian law. With probability tending to one, for $n\to\infty$ and then $C\to\infty$:

* Between the extremes, and not too near the ends, $|f-s|\le A\,|f'|^{1/3}(\log n/n)^{1/3}$, uniformly (part d), and a bin is at most $A\,|f'|^{-2/3}(\log n/n)^{1/3}$ long (part c). That is $(\log n)^{1/3}$ natural lengths.
* The bin at an extreme $t$ has length $(24C)^{1/3}|f''(t)|^{-1/3}n^{-1/6}$, up to a factor $1\pm\delta$ (part b). There the error is at most $A\,|f''|^{1/3}C^{2/3}n^{-1/3}$ (part e).

So the scale $(f'^2)^{-1/3}n^{-1/3}$ of its bins is theirs. The logarithm comes from the supremum. They have no limit and no constant for squared error, and say in section 5.3 that they are "not at all" concerned with $L_2$ errors. So our [Theorem 1](../oracle/entries/taut-string.md#1-the-constant) is not in this paper.
They trace the string in statistics to Barlow, Bartholomew, Bremner and Brunk (1972), its use for modes to Hartigan and Hartigan (1985), and for densities to Davies (1995). Mammen and van de Geer (1997) have it as least squares with a price on total variation (pp. 5, 20 and 64).

### The string is locally a monotone fit

[Mammen and van de Geer (1997)](https://doi.org/10.1214/aos/1034276635) [O] study regression with independent sub-Gaussian errors, and least squares with a price $\lambda$ on total variation. Theorem 12, p. 400: let $f'(x_0)\ne0$, let the grid be regular near $x_0$, and let $\lambda n^{-1/3}\to\infty$ and $\lambda n^{-2/3}\to0$. Then the fit at $x_0$ equals the monotone least squares fit to the observations within $d_nn^{-1/3}$ of $x_0$, with probability tending to one, for some $d_n\to\infty$. They add that the limit of that fit is known, and that the jumps near $x_0$ are of order $n^{-1/3}$ apart.
Such a fit is the slope of a string in a tube of radius $\varepsilon=\lambda/(2n)$ around the partial sums over $n$. So their condition is $n^{-2/3}\ll\varepsilon\ll n^{-1/3}$, with the same lower end as in our [Theorem 1](../oracle/entries/taut-string.md#1-the-constant).
This is the idea of our proof, at one point and in regression. They do not go on to the integrated risk, the extremes, or densities.

## Later papers that cite these

*Search of 31 December 2026 in OpenAlex, and in Semantic Scholar for the papers by Davies and Kovac and by Mammen and van de Geer.* We went through the papers that cite Davies and Kovac (2001, 2004), Birgé (1997), Meyer and Woodroofe (2000), and Mammen and van de Geer (1997), by title and abstract, with key words. No risk constant for the string turned up. A result that is only in the body of a paper would be missed.

## Not opened

What is still missing is in [Papers to fetch](to-fetch.md). The proofs of Durot (2002, 2007), of Cator, and of Groeneboom, Hooghiemstra and Lopuhaä were not read.
