# Choosing the number of bins, and paying for the search: what was known

**Short answer.** The first-order facts are largely known: AIC and cross-validation match hindsight for equal bins, and
a search over all partitions needs a price of order $\log n$. The identity behind the factor four is in print for one cut.
I did not find the exact constants: the factor 3 at the critical price, the shares $-\frac12$ and $-(1+3r)^{-1/2}$,
or perfect AIC over fitted partitions. For equal bins, the factor two between the best and the least price is known.
I found no contradiction. Some close papers are still unread (last section), above all those of Hall, Marron and Johnstone
on second-order terms. For the shares, "not found" is therefore weak evidence.

*Literature check of 31 December 2026 by an AI agent, for thread F9. No human has read this.*

**Marks.** [O] opened: I read the passage cited, not the whole paper. [A] abstract, or another paper's account, only. [N] not opened.
Pages of arXiv papers are those of the arXiv file.

## Our statements and the closest earlier results

### Equal bins

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| The loss at the AIC count over the least loss tends to one ([ranking note, 13](../oracle/notes/regular-ranking.md#13-classical-aic-and-forward-kl)) | Saumard and Navarro [O], [arXiv:1803.02078](https://arxiv.org/abs/1803.02078), Theorem 3.2, p. 14: AIC with a slightly raised penalty has KL loss at most $1+O((\log n)^{-1/2})$ times the least, with high probability. Hall (1990) [O], [doi](https://doi.org/10.1007/BF01203164), Theorems 2.1, 2.2 and 3.1, pp. 454–457: for $f\in C^1$ on $[0,1]$, positive inside and like a power at the ends, AIC and the KL loss both equal bias plus $m/(2n)$, up to smaller terms, uniformly for $n^\varepsilon\le m\le n^{1-\varepsilon}$. The loss needs an observation in every bin. Taylor (1987) [O], [doi](https://doi.org/10.1093/biomet/74.3.636), p. 637, has the AIC width by a heuristic expansion | Known on that range of $m$, for $f$ bounded away from zero. Two points differ in ours: all $m$, and expected loss |
| The same for LSCV and squared error | Rudemo (1982) [O], Scand. J. Statist. 9, 65–78, has the criterion, (2.8) and (3.4), pp. 68–69, but no optimality theorem. Stone (1984) [N], see the [reading list](README.md#supporting-papers). Celisse [O], [arXiv:0811.0802](https://arxiv.org/abs/0811.0802), Theorem 3.1. Arlot and Lerasle [O], [arXiv:1210.5830](https://arxiv.org/abs/1210.5830), Theorem 5, p. 10, for $V$-fold penalties | Known, under various conditions |
| The usual correction and the perfect one cost the same to second order ([section 15](../oracle/notes/regular-ranking.md#15-the-second-order-cost-of-correcting-expected-optimism)) | Arlot and Lerasle [O], Theorem 6 and pp. 16–17: the variance of differences of the criterion is the same, up to smaller terms, for leave-one-out and for the exact expected penalty. They link variance to loss by a heuristic (p. 13) | Partly known, for least squares. The step to the loss was not found |
| The shares: AIC $-\frac12$, LSCV $-(1+3r)^{-1/2}$, which is $-\sqrt{13}/7$ for $\frac12+x$ | For kernels: Hall and Marron (1987) [A], [doi](https://doi.org/10.1007/BF00363516), and Hall and Johnstone (1992) [A], [doi](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x), who give information bounds for estimating the best bandwidth, and rules that attain them. Maillard [O], [arXiv:2106.09962](https://arxiv.org/abs/2106.09962), Theorem 1, p. 13: near the best model, hold-out for trigonometric series is a convex function plus a time-changed Brownian motion | Not found for histograms |
| Some rules gain as much as hindsight, to second order (share 1) | Closest in aim: Hall and Johnstone (1992) [A] | Not found |

### All partitions, with a price per bin

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| A search over all partitions needs a price of order $\log n$ | Castellan (2000) [O], [doi](https://doi.org/10.1016/S0764-4442(00)00250-0), Theorem 2.1 and p. 732, and (2003) [O], [doi](https://doi.org/10.1109/TIT.2003.814485), p. 2055: for partitions on a grid of $N$ cells a price of order $\log(N/D)$ suffices for Hellinger risk, and the logarithm is needed in the minimax sense. Massart (2007) [O], [doi](https://doi.org/10.1007/978-3-540-48503-2), pp. 232–237, gives the same bound. Sorba (2017) [A], as told in Arlot's survey [O], [arXiv:1901.07277](https://arxiv.org/abs/1901.07277), p. 34: for histograms on a grid with KL loss a price proportional to $\log N$ suffices, and for uniform $f$ this order is needed. | Known in order |
| With the right price the loss has order $(L/n)^{2/3}$ | Boysen et al. [O], [arXiv:0902.4838](https://arxiv.org/abs/0902.4838), Theorem 2 and Example 1, p. 8: regression, bounded variation, a price per jump, $\lVert\hat f-f\rVert=O((\log n/n)^{1/3})$. A price $C\sigma^2\log n/n$ with any $C>2$ gives the rate in probability (p. 11, a remark) | Upper bound known in close settings |
| No fixed price removes the logarithm | Gao, Han and Zhang [O], [arXiv:1705.06386](https://arxiv.org/abs/1705.06386), Theorem 4.1, p. 10: for signals with $k\ge3$ pieces the minimax loss is of order $\sigma^2k\log(en/k)$. That is a worst case, ours holds at each smooth $f$ | Partly known |
| The critical price is $L=2\log(n^{-1/3}/w)$ to first order | Verzelen et al. [O], [arXiv:2010.11470](https://arxiv.org/abs/2010.11470), Propositions 9 and 10, p. 23: with a price that depends on segment lengths, a multiplier below one gives false change points, and one above it gives control. Massart (2007) [O], p. 98: for choosing among $N$ orthogonal variables with no signal, the loss is a power of $N$ if the multiplier of $2\log N$ is below one, and of order $\log N$ above | Partly known. The form with a least width was not found |
| The least constant is $C_\gamma$ just above $L$, and $3C_\gamma$ just below ([Theorem 2](../oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price)) | Arlot's survey [O], p. 70, says that for variable selection the optimal excess risk is not known to first order. Abramovich et al. [O], [arXiv:math/0505374](https://arxiv.org/abs/math/0505374), Theorem 1.1, p. 8, have a different sharp change, at false discovery rate $\frac12$. Castellan (2000, 2003) and Massart (2007) [O] have upper bounds whose constant blows up at the least price, and no constant just below or above a critical one | Not found |
| The critical price is twice the price where the loss diverges | The general rule is Birgé and Massart's. Massart (2007) [O], pp. 316–318, states it as a rule of thumb with a heuristic for models of few sizes. For equal bins it is nearly a theorem: with penalty $cD/n$, any $c<\frac12$ fails when $f$ is uniform (Theorem 7.10, p. 238), any $c>\frac12$ gives an oracle inequality for Hellinger risk if $f$ is bounded away from zero (Theorem 7.9, p. 232), and $c=1$, which is AIC, optimises that bound (p. 236). Arlot's survey [O], Theorem 1, p. 10, proves it for small families of models. For change points it conjectures a ratio in $(1,2]$, and calls the jump in dimension and a sharp oracle inequality open (p. 70) | The rule is known, and so is the case of equal bins. Not found as a theorem for all partitions |

Our result does not settle Arlot's conjecture. He allows general signals and has no least width. His lower price is where the
*dimension* jumps, ours is where the *loss* diverges, and our [note](../oracle/notes/price-per-bin.md) reports no visible
jump in the number of bins there.

### Optimism of selected cuts

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| Training error is too small by more than the parameter count when the model is searched | Ye (1998) [N], Efron (2004) [A]. Tibshirani [O], [arXiv:1402.1920](https://arxiv.org/abs/1402.1920), Theorem 2 and (10), p. 6: an exact formula for the extra *search degrees of freedom* of best subsets with orthogonal predictors | Known |
| For fixed $k$ the correction is of order $n^{-2/3}$ | Hjort (2007) and Moss (2015), see [fixed-bin histograms](../oracle/note/fixed-bin/README.md#the-fixed-bin-precedent). Moss [O], Proposition 4.9.2, p. 131, gives the correction $\sum_j\sigma_jE\,W_j(Z_j)$, for KL and squared error | Known, in the thesis behind this project |
| The correction is **four** times the excess loss | Janson [O], [arXiv:1209.3867](https://arxiv.org/abs/1209.3867), (1.7)–(1.8), p. 2, credited to Groeneboom (2011) [N], [doi](https://doi.org/10.1214/EJP.v16-959): if $M=\max_t(W(t)-\gamma t^2)$ is attained at $V$, then $E\,W(V)=\frac43E M$ and $E\,\gamma V^2=\frac13E M$. The ratio is four | The identity is known for one cut. Its use as optimism, and the version for several cuts, were not found |
| The factor is not universal | Ninomiya (2015) [A], [doi](https://doi.org/10.1007/s10463-014-0481-x), and Nakajima and Ninomiya [O], [arXiv:2506.08760](https://arxiv.org/abs/2506.08760), Theorem 5, p. 15: a jump costs 6 in AIC, and other parameters 2, if the jumps tend to zero slowly as $n$ grows (Assumption 2). For jumps of fixed size the cost depends on the law of the data (Theorem 4). Lunde et al. [O], [arXiv:2008.05926](https://arxiv.org/abs/2008.05926), (22)–(24), pp. 11–12: one split on pure noise | Known for jumps and for no signal |
| Perfect AIC over fitted partitions attains hindsight exactly when $n^2w\to\infty$ (Theorem 3) | Theorem 3.1 of Celisse and Theorem 5 of Arlot and Lerasle cover families that are not too rich | Not found |
| One sample suffices to estimate the correction | Subsampling the correction for fixed $k$: Moss (2015) [O], pp. 132–133. Lunde et al. simulate it | Partly known, for fixed $k$ |
| Below width $n^{-1/3}$, hindsight over the count loses to equal bins | Gao et al. explain why a logarithm appears. Simulations comparing the two kinds: Davies et al. (2009) [A], [doi](https://doi.org/10.1051/ps:2008005), Rozenholc et al. (2010) [O], [doi](https://doi.org/10.1016/j.csda.2010.04.021), where equal bins sometimes win and plain AIC does very badly over all partitions, and Simensen et al. [O], [arXiv:2505.22034](https://arxiv.org/abs/2505.22034), §5 | Not found as a theorem |
| Cuts at observations, chosen from the data | Kanazawa (1988) [O], [doi](https://doi.org/10.1080/03610928808829688), pp. 1404–1405: for a *fixed* number of bins, cuts that maximise a Hellinger criterion tend to the best cuts for $f$. No rate. Kanazawa (1992) [O], [doi](https://doi.org/10.1214/aos/1176348523), Theorem 1, p. 296: rate $n^{-2/3}$ and a constant for mean Hellinger distance, but for cuts at order statistics of *fixed* rank. Kanazawa (1993) [O], [doi](https://doi.org/10.1016/0167-7152(93)90205-W), Theorem 1: for equal bins the Hellinger width equals the AIC width | Known for blind cuts. No constant for data-chosen cuts |

**Why four and six agree.** Let $C=E\max(W-Q)$. If $Q$ is quadratic, scaling gives $E\max(W-aQ)=a^{-1/3}C$. So the excess
loss is $\frac C3$, the optimism is $\frac{4C}3$, and the ratio is 4. If $Q(u)=|u|/2$, the power is $a^{-1}$, the excess loss is $C$,
the optimism is $2C$, and the ratio is 2. With $C=\frac32$ the optimism is 3, and twice that is Ninomiya's 6. This needs jumps that shrink as $n$ grows. At a jump of fixed size the noise is not Brownian, and the ratio was below 2 in a [simulation](../oracle/reviews/fixed-count-cic-referee.md#findings).
(**Paper**, [AI-refereed](../oracle/reviews/fixed-count-cic-referee.md).)

## Is anything contradicted?

I found nothing that is. One point still needs papers I could not get.

* **Hall (1990).** No conflict. His remark that AIC never gives the bin width that is best for $L^2$ (p. 451) is about
  densities on the whole line with power tails. For bounded densities that stay away from zero, both AIC and the KL loss
  want $n^{1/3}$ bins (p. 456). He adds a warning we should repeat: if $f$ vanishes fast at an end, the KL loss is infinite
  at that count, since some bin is empty. Then KL cross-validation stops at a smaller count, and AIC does not.
* **Hall and Johnstone (1992).** They bound how well *any* rule can estimate the best bandwidth. We have rules that equal
  hindsight to second order. Both can hold if that error costs less than our second-order term. This is still open: neither
  their paper nor those of Hall and Marron could be found, in the owner's library either.

## What to cite and borrow

1. Cite Janson and Groeneboom for the factor four in `width-and-price`, section 4.
2. Cite Ninomiya beside it: the factor is 2 at a shrinking jump and 4 on a slope.
3. Cite Arlot and Lerasle, Theorem 6, for equal bins. It explains why a perfect correction does not help.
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

## Not opened, for the owner to fetch

Springer, HAL, Numdam, Berkeley, Orsay and AISM are blocked in this session, and Project Euclid refused automated access.
The owner's library does not have these. Most important first:

| Source | Why |
|---|---|
| Hall and Johnstone (1992), JRSS B 54, 475–530, [doi](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x) | Second-order efficiency. Most important for equal bins |
| Hall and Marron (1987), PTRF 74, 567–581, [doi](https://doi.org/10.1007/BF00363516), and Ann. Statist. 15, 163–181, [doi](https://doi.org/10.1214/aos/1176350259). Also (1991), PTRF 90, 149–173, [doi](https://doi.org/10.1007/BF01192160) | Limit of the loss of cross-validation minus the least loss. Do they treat histograms? |
| Birgé and Massart (2007), PTRF 138, 33–73, [doi](https://doi.org/10.1007/s00440-006-0011-8), and (2001), JEMS 3, 203–268, [doi](https://doi.org/10.1007/s100970100031) | Risk below the minimal penalty. Massart's book (2007), which covers much of this, has no factor like 3 |
| Sorba (2017), [thesis](https://tel.archives-ouvertes.fr/tel-01515957v1), chapters 8 and 9 | The closest work on minimal penalties for irregular histograms |
| Stone (1984), [report](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf) | First-order theorem |
| Lebarbier (2005), [doi](https://doi.org/10.1016/j.sigpro.2004.11.012), and Comte and Rozenholc (2004), [doi](https://doi.org/10.1007/BF02530536) | Calibrated price per segment or bin |
| Ninomiya (2005), [doi](https://doi.org/10.1016/j.spl.2004.10.037), and Hinkley (1970), [doi](https://doi.org/10.1093/biomet/57.1.1). Yao and Au (1989), Sankhyā A 51, 370–381 (no DOI found) | Optimism and limit laws at true jumps |
| Ye (1998), [doi](https://doi.org/10.1080/01621459.1998.10474094), Shen and Ye (2002), [doi](https://doi.org/10.1198/016214502753479356), and Efron (2004), [doi](https://doi.org/10.1198/016214504000000692) | Search and degrees of freedom |
| Groeneboom (2011), [doi](https://doi.org/10.1214/EJP.v16-959) | The identity behind the factor four, now cited through Janson. It is Lemma 2.4 in the [preprint](https://arxiv.org/abs/1011.0028) [O]. Pimentel, [arXiv:1207.4469](https://arxiv.org/abs/1207.4469) [O], Theorem 3, has a direct proof |
