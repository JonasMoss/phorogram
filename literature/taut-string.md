# The taut string and monotone densities: what was known

**Short answer.** The constant $G$ is known for monotone problems, and so is the number of bins, $2G$ per unit. Both are in Meyer and Woodroofe (2000) for regression, and the first is in Durot (2007) for densities.
No paper here treats the string, unknown modes or the limit of the mean loss for densities. That does not show that these are new. Nothing contradicts the [entry](../oracle/entries/taut-string.md).

*Literature check of 31 December 2026 by an AI agent, for thread F9. No human has read this.*

**Marks.** [O] opened: I read the passage cited, not the whole paper. [A] abstract, or another paper's account, only. Pages of arXiv papers are those of the arXiv file. $Z=\arg\max_t(W(t)-t^2)$ and $G=4^{2/3}\operatorname{Var}Z\approx0.664$.

## Our statements and the closest earlier results

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| The string has the risk $G\,n^{-2/3}\int(f\lvert f'\rvert)^{2/3}$ ([Theorem 1](../oracle/entries/taut-string.md#1-the-constant)) | Durot (2007) [O], [arXiv:0708.2219](https://arxiv.org/abs/0708.2219), Theorems 2 and 6, pp. 4-8: the same limit in probability for Grenander, $f$ monotone, $f$ and $\lvert f'\rvert$ bounded away from zero, $f'$ Hölder. Meyer and Woodroofe (2000) [O], [doi](https://doi.org/10.1214/aos/1015956708), Theorem 2, p. 1090: in mean for isotonic regression with normal errors. Groeneboom (1985) [A]: the $L^1$ analogue | Constant known for monotone $f$. Not found: the string, unknown modes, the limit in mean for densities, $f\in H^1$ |
| $0.6635<G<0.6645$ | Groeneboom (2011) [O], [arXiv:1011.0028](https://arxiv.org/abs/1011.0028), (2.10), p. 6: $\operatorname{Var}Z\approx0.26355964$. Meyer and Woodroofe [O], p. 1092: simulated $(0.644,0.655)$, which is too low | Value known. Certified bounds not found |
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

Birgé (1987, 1989) uses $L^1$ loss and all decreasing densities at most $H$ on an interval of length $L$. Put $S=\log(1+HL)$.

| | Bound for the largest risk, times $(n/S)^{1/3}$ | Where |
|:--|:--|:--|
| Any estimator, decreasing densities | at least 0.195. Some estimator has at most 1.95 | 1989, (1.4), p. 1533, $n\ge39S$ |
| The Grenander estimator, decreasing densities | at most 4.74 | 1989, (4.3), p. 1547, $n\ge40S$. Assumes that a constant is 1, called a conjecture on p. 1537 |
| Any estimator, unimodal densities, unknown mode | at least 0.25. Some estimator has at most 10.9 | 1987, Remark 3, p. 1004 |

These numbers cannot be compared with the worst case of the string in the [entry](../oracle/entries/taut-string.md), since the loss and the class differ. The message is the same: the limit at a fixed $f$ is not uniform in $f$.
Birgé (1989) also says that the Grenander estimator "automatically adapts to the shape of $f$ in order to pick an approximately optimal subdivision" without a smoothing parameter (p. 1535). That is what we say about the string.

## Not opened

Birgé (1987b), Groeneboom (1985), Groeneboom and Wellner (2001), Groeneboom, Hooghiemstra and Lopuhaä (1999) and Durot (2002), see [Papers to fetch](to-fetch.md). The proofs of Durot and Cator were not read.
