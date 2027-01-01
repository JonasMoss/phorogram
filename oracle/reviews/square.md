# Review of the note on unbounded densities

*Written by three AI agents that did not write what they checked: one for sections 1 to 3, one for [section 4](#section-4-the-rule), one for [the class $\mathcal F$](#the-class-f). No human has read this.*

Read: [the note](../explore/square.md), sections 1 to 3, as of commit `766aafca`. All steps were redone by hand, with the steps of [the note on the rule](../explore/rule-for-rough-densities.md) that they use. Nothing here is in Lean. Earlier work was not searched.

## Verdict on sections 1 to 3

Theorems 1 and 2 hold as stated, with the constant 10. Two steps of the proofs were not valid as written. Both are repaired in the note.

| Result | Verdict |
|:--|:--|
| Lemma 1 | Correct. The constant 1 is the best one |
| Theorem 1 | Correct, through the new proof of Lemma 2 |
| Lemma 2, full bins | Correct |
| Lemma 2, cutting | **Gap**, replaced (1) |
| Lemma 2, last bin, count 10 | Correct, adapted to the new cut (2) |
| Slope of $f^2$, and from $f^2$ to $f$ | Correct, two reasons added (3) |
| Lower bound | **Gap** in the limit of the counts, repaired (4) |
| Upper bound, blocks at zeros, order of limits | Correct, one sentence added (5) |
| Bounded $f$, poles, zeros | Correct |
| Simulation | The loss was not exact. Recomputed (6) |
| Open question 2 | Answered: the same size. New Lemma 3 |

## Problems and repairs

1. *Cutting.* The proof went on past limits of cuts and said that the supremum of the points reached with finitely many bins is reached itself. But points near the supremum can belong to different partitions, with different cheap bins. These do not form one sequence of cuts, and the piece that is left can have a large mean. So the step does not follow. The new proof cuts when $b_I^2=\bar f_I/n+\tau$ with a small $\tau>0$. Then there are finitely many bins, since $\sum b_I^2\le\int f^2$. The extra price is small: where $\bar f_I$ is not small, $\tau$ is small against $\bar f_I/n$, and the bins with small $\bar f_I$ cover little of $\int f^2$. There are no cheap bins any more.
2. *Last bin.* The cut in the overlap is right in all three cases. Each part has at most 4 times the mean height, so it costs at most $5b^2$. The other bins with $I$ count 5, and $L'$ counts 5. The case that no bin sticks out was missing.
3. *Slope.* The Lipschitz bound between far points needs $f^2$ bounded on the good set. This follows from (2) in the other note. The inequality $u^2\le|w|$ needs $f\ge0$, which was not said.
4. *Counts.* The note said that $M$ is used only for pieces of length at least $\eta/N$. The proof of tightness uses it for all short pieces, where $p_I\le(f(x)+1)|I|$ can fail. The repair writes the observations as quantiles of uniform ones, so that only the distribution function has to converge.
5. *Order of limits.* $\alpha$ need not be continuous, so $\delta\to0$ needs $\alpha(\beta+\delta)\le\alpha(\beta+\frac1K)$.
6. *Simulation.* The code left out $-p_I^2/(n|I|)$, and its header named another cut than the one used. The entries for $n=10^3$ and $10^5$ were too large, by up to 22%. The best bins on a fine mesh, computed by dynamic programming with the exact loss, agree with the new values up to 5%. For $\beta=0.3$ the growth is $1.59$ per factor 100 where the heuristic gives $1.55$. The note now gives the numbers.

## Open question 2

With $W(f)=\sup\sum(\bar f_Ib_I(f))^{2/3}$ we have $W(f)\le V(f^2)\le10W(f)$. The proof is Lemma 3 in the note. It was written by this reviewer, and nobody else has checked it. What stays open is whether $V(f^2)<\infty$ is necessary for the rate.

## Attempts to break the results

* *Lemma 1.* 20000 random step functions in exact arithmetic. The largest ratio is just below 1. A tall and broad spike over 0 comes close.
* *Theorem 1.* 6000 random step functions with heights and lengths over many scales, and $n$ from $1$ to $10^9$, with the best bins on a mesh. The loss minus $\frac2n$ was at most $1.0\,V(f^2)n^{-2/3}$. So 10 is far from sharp.
* *Lemma 3.* The same functions. The largest $V(f^2)/W(f)$ was $2.03$.
* *Spikes that gather at a point.* With heights $h_k>2^k$ at distance $2^{-k}$ and tiny widths, $b_I^2>\bar f_I/n$ for arbitrarily short bins at this point, and $V(f^2)<\infty$. If they come from the left, the old cut makes infinitely many bins. The new one does not.
* *Zeros on a set of positive length without intervals.* The compact set $Z'$ handles them: bins that meet $Z'$ have bias $o(|I|^3)$, and the rest of their blocks has length going to $0$.

## Section 4: the rule

Read: section 4 as of commit `6d04cbcd`, with step 5 of the [old rule](../notes/bounded-variation.md#5-from-the-first-estimate-to-the-histogram). All steps were redone by hand.

**Verdict.** Theorem 3 and the uniform rate hold. No step was wrong. Some statements were incomplete, and a side result was removed.

| Result | Verdict |
|:--|:--|
| Rule, measurability | Correct almost surely, ties added (1) |
| (2), orthogonality | Correct |
| Lemma 4, few observations | Correct. $N_I=0,1$ added (2) |
| Lemma 4, many observations | Correct. No independence of threshold and step is used (3) |
| Lemma 4, quantifiers | Correct, now stated (4) |
| (F1) to (F4) | Correct |
| Lemma 5 | Correct. $f(x)=0$ added |
| Lemma 6 | Correct |
| Choice by sample B | Correct. $L^{4+\delta}$ is enough (5) |
| From $q$ to the histogram | Correct |
| Uniform rate | Correct. Small $n$ added |
| Bounded $f$ with (D) | Removed, with the old estimate as a candidate (6) |
| Simulation | Repeated with more samples. The slow fall for poles is predicted (7) |

1. *Ties.* "Finitely many $I$ with $N_I\ge2$" fails if two observations are equal. This has probability 0.
2. *No or one observation.* For $K>C_1$ one observation never passes (1). With none the step is $0$. So an unused step always has $\int\widehat D_I^2\le\widehat T_I$, which the clear case needs. In the unclear case at least $k$ observations are needed, and the binomial tail pays for $(1+u)^{-3}$, since $k\ge\frac K{C_1}(1+\log(1+a))$. The factor $N^2$ makes the sum over the short intervals finite: for $z\le1$ the terms of $F$ are at most $z^{8/5}$.
3. *Same sample.* The proof bounds the event $N_I<N/4$ and the event of a large deviation of $\widehat D_I$ one by one. Then Cauchy and Schwarz is used with the fourth moment. So dependence does no harm.
4. *Quantifiers.* $K_0$, $C$ and $\delta_K$ depend on nothing but $C_1$ and the constants in Bernstein's inequality. First $n\to\infty$ for fixed $K$, then $K\to\infty$.
5. *Choice.* The cross term is $4G\sqrt{\mu s/m}$ with $G=m^{1/3}$ and $\mu=O(t^{-3-\delta})$. The exponents of $m$ add up to $-\frac23-\frac\delta6$, which beats all powers of $\log m$. With $L^4$ alone this argument would not be enough. The other term is of order $m^{-2/3}/\log m$.
6. *Simpler rule.* The old estimate served only bounded $f$ with (D), where the old rule already has the limit.
7. *Poles.* The ideal rule, which knows the steps of $f$, has the same error as the simulation up to about 15% for $K=8$. For $\beta=0.2$ it falls steadily only after $n=10^{10}$, and for $\beta=0.1$ it falls by 7% from $10^4$ to $10^6$.

**Attempts to break it.**

* *Densities with $f(x)=0$ on a set of positive length, and intervals whose mean is far from $f(x)$.* (F3) bounds $\bar f_I$ by $\sqrt{6Rw}$ there, for both too large and too small means.
* *Extra noise in one cell.* For a flat $f$, the left side of Lemma 4 was simulated for $N$ from $0.03$ to $300$ and $a$ from $10^{-3}$ to $10^6$, with 40000 samples each. Divided by $\frac N{m^2w}\min(N^2,(1+u)^{-3})$ it is at most $0.01$ for $K=16$ and $0$ for $K=32$. For $K=4$ it can be $96$. So a lower bound on $K$ is needed.

## The class F

Read: the part "The class $\mathcal F$" of section 1, as of commit `31cfb3ed`. All steps were redone by hand. No numbers were computed.

**Verdict.** Lemma 0 holds and its proof is complete. Two rows of the table needed a condition.

| Claim | Verdict |
|:--|:--|
| $p=2$ and $1<p<\infty$, in terms of $f^2$ | Correct |
| The same rows, in terms of $f$ | **Incomplete**, repaired (1) |
| $p=1$, and the bumps of height $\frac1i$ | Correct. The variation is $2\sum\frac1i$ for $f$ and $2\sum\frac1{i^2}$ for $f^2$ |
| $\frac23<p<1$, poles | Correct |
| Weaker as $p$ falls, bounded for $p\ge1$ | Correct |
| Same for $f$ and $f^2$ between two positive bounds | Correct: $m\,b_I(f)\le b_I(f^2)\le2M\,b_I(f)$ |
| Lemma 0, both directions | Correct (2) |

1. *Jumps.* $\int(ff')^2<\infty$ alone does not give $f^2\in H^1$: a step function has $f'=0$ almost everywhere. So $f^2$ must be absolutely continuous. At zeros $f'$ need not exist, so $ff'$ is read as $\frac12(f^2)'$.
2. *Lemma 0, where it could fail.*
    * *Only if.* (F4) uses neither monotone pieces nor a bound. It gives $f^2\in L^s$ for all $s<\frac p{1-p}$, and this is above $2$ exactly for $p>\frac23$. For $p\ge1$ pass to a smaller $p$ first.
    * *$p$ and $s$.* $\frac s{s+1}>\frac23$ means $s>2$, and $\gamma>0$ means $p<\frac s{s+1}$. So the range for $p$ is not empty. $p$ depends on $\delta$.
    * *Pole at the other end, or at both sides of a cut.* A monotone piece has a pole at one end at most. The other end is the mirror image. Two pieces with a pole at the same point are treated one by one.
    * *Intervals across several $I_j$.* Such an interval is counted at its right end. It has length at most $2|I_j|$ there, and it contains the left end of $I_j$ inside, so there is one for each $j$ at most.
    * *Intervals across a cut.* There are at most as many as cuts, and each term is at most $\|g\|_s^p$.
