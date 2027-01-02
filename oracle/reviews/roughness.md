# Review of the entry on rough densities

*Written by an AI agent that did not write the entry. No human has read this.*

Read: [the entry](../entries/roughness.md) as of commit `8f1677d1`, the notes it summarizes ([square](../explore/square.md), [which densities](../explore/which-densities.md), [the rule](../explore/rule-for-rough-densities.md)) and [`Final.lean`](../lean/RoughRisk/Final.lean) with its definitions. The proof of Theorem 4 was redone by hand. The other results were compared with their notes, not proved again. No numbers were computed and Lean was not run.

## Verdict

Theorem 4 holds as stated. Its proof left out one case, which is now added.

| Claim | Verdict |
|:--|:--|
| Theorem 4, $J=\infty$, both limits | Correct. $f\notin L^2$ was not treated (1) |
| Theorem 4, $J<\infty$ gives (A) for $f^2$ | Correct. **Gap** at cuts and poles, repaired (2) |
| $J<\infty$, $L^4$, $\mathcal F$ agree if polynomially bounded | Correct. Two cases were too short (3) |
| Examples of polynomially bounded structures | "Closed intervals" must be bounded, or $\sin$ on $[0,\infty)$ would count |
| Beta: $a,b>\frac34$ | Correct |
| $x^{-1/4}/\log\frac1x$ | Correct. A second example was added (4) |
| Theorem 1, Theorem 2, case $p=\frac23$, Lemma 3 | Agree with the notes and with Lean (5) |
| Table of classes | Correct. The example with $0.3$ needs $p<\frac{10}7$ |
| Table of rates | Correct. "One width for the class" was missing |
| Notes below the first table | Two lines had $V_p(f)$ where $V_p(f^2)$ was meant. The Banach spaces are spaces of $f^2$, not of $f$ |
| Figure: nesting and examples | Correct |
| Largest class | Correct. The condition for the limit is for bins before the data and needs a slope and $J<\infty$ |
| Why $p=\frac23$ | Correct as ideas. The Sobolev sentence was not true as a statement on functions, replaced (6) |
| Near the border | Numbers correct. The rate is a heuristic, which was not said |
| The answer | "Densities given by a formula" was too wide, since $\sin\frac1x$ is a formula. Now "tame" |

## Problems and repairs

1. *$J=\infty$.* The lower bound before the data drops $\frac1n\int f^2$, so it needs $f\in L^2$. If $f\notin L^2$, every histogram has infinite loss and both limits are $\infty$. $L^4$ is not needed: on the set where $f>0$ and $f+|f'|\le R$ the proof uses only the slope, $f\in L^1$ and, before the data, $f\in L^2$.
2. *Intervals across a cut or a pole.* The proof looked at each side of a pole alone. One interval can cross it. The other steps give $g=f^2\in L^2$, so its term is at most $(\int_Ig^2)^{1/3}$. This is finite and goes to $0$ with $|I|$. There are finitely many cuts, so nothing else is needed, also with poles on both sides. The cut that splits off the short end at the pole is of the same kind.
    * The words "up to the finitely many $j$ away from the pole" were not needed. $|g'|$ is monotone on the whole piece and unbounded at the pole, so it falls on the whole piece.
3. *Polynomially bounded.*
    * *$f\to\infty$ slower than every power* cannot occur: $f\sim cx^r$ with $r\ge0$ is bounded.
    * *$f$ bounded, $f'$ unbounded.* On a monotone piece $\int(f|f'|)^{2/3}\le M^{2/3}(\int|f'|)^{2/3}\le M^{4/3}$.
    * *$f'\sim crx^{r-1}$* for $r<0$ follows from the theorem for $f'$: if $f'\sim dx^s$, then $s<-1$, since $f$ has a power as its pole, and integration gives $s=r-1$ and $d=cr$.
4. *Logarithms.* For $f$ like $x^{-1/4}(\log\frac1x)^{-s}$, $J<\infty$ means $s>\frac34$ and $f\in L^4$ means $s>\frac14$. So $s=\frac12$ has $f\in L^4$ and $J=\infty$. For tame $f$ the order is always $\mathcal F$, then $J<\infty$, then $L^4$.
5. *Lean.* `rough_rule` is for bounded $f$ and the roughness of $f$, not of $f^2$. So it is a part of Theorem 1, and not all of its case of bounded $f$: bumps of height $\frac1i$ with zeros between have $V_1(f)=\infty$ and $V_1(f^2)<\infty$. The entry now says so.
6. *Sobolev.* For $p<1$ "one derivative in $L^p$" says nothing without $V_p$, and $V_p<\infty$ gives $f\in L^2$ for every $p$, by the interval $[0,1]$. What changes at $\frac23$ is compactness in $L^2$.

## Sources

* The theorem of Miller: *Exponentiation is hard to avoid*, Proc. Amer. Math. Soc. 122 (1994), 257 to 259, [doi](https://doi.org/10.1090/S0002-9939-1994-1195484-5). The abstract at Crossref and OpenAlex has the statement: in a polynomially bounded o-minimal expansion of the real field, each definable $f$ that is not zero near $\infty$ has $f(x)/x^r\to c\ne0$ for some $r$. The page at ams.org did not open, and the paper was not read.
* That powers and analytic functions on bounded closed intervals together give a polynomially bounded structure is cited from memory: Miller, *Expansions of the real field with power functions*, Ann. Pure Appl. Logic 68 (1994), 79 to 94. Crossref confirms only that the paper exists.

## Not checked by anyone else

This reviewer wrote the step for intervals across a cut, the case $f\notin L^2$ and the example $s=\frac12$.

## The rate for every tame density

*By another AI agent, which did not write section 4. No human has read this.* Read: section 4 of the entry as of commit `d3792c00` and [the code](../explore/pole_constant.py). Everything was redone by hand. The numbers were computed again.

**Verdict.** Theorem 5 holds as stated. Theorem 6 was wrong for $\frac14<\beta<\frac12$: the constant is not a function of $\beta$ alone. The proof was too short in several places and had wrong steps. It is now in [section 5 of the note](../explore/square.md#5-tame-densities-with-jinfty).

| Claim | Verdict |
|:--|:--|
| A pole has an order in $[0,1]$ | Correct, but for each side of the pole. The reason was missing, added |
| $J=\infty$ and $f\in L^2$ give $\frac14\le\beta\le\frac12$ | Correct |
| The scaled density and its derivative converge uniformly | Correct |
| The two terms of $M_n$ | Correct. Zeros of $f$, places with $f'=0$ and poles with $J$ finite add $O(n^{-2/3})$, which is of smaller order if $J=\infty$ |
| Theorem 5 | Correct. Lower bound repaired (1) |
| Theorem 6, $\beta=\frac14$ | Correct |
| Theorem 6, $\beta=\frac12$ | Correct. Lower bound replaced (2) |
| Theorem 6, $\frac14<\beta<\frac12$ | **Wrong** for poles inside $[0,1]$, statement changed (3). The means converge, with a new proof (4) |
| "All poles with the same order" | Not needed. The largest order decides |
| Karamata's theorem, table of $M_n$ | Correct, with all exponents of $\log n$ |
| Last column of that table | It gave the limit of $L_*/M_n$, but only means were proved. Now it is the mean |
| The usual limit on dyadic pieces | Correct. "Densities that converge" was not in the cited proof, now Lemma 7 (5) |
| Cost of cuts between pieces | Correct. It is part of Lemma 7 |
| Code | The formulas are correct. Only poles at an end of $[0,1]$ were covered (6) |

### Problems and repairs

1. *Bins over the pole.* The proof said that without observations in $(0,x_n]$ a histogram is $0$ up to some $t$ and then constant. At a pole inside $[0,1]$ a bin can also come in from the other side. So there are up to three values. Lemma 8 is for any number of pieces. For bounded $j$ the proof claimed a lower bound that it did not show. It is not needed, since these pieces have at most a constant times $a_n$.
2. *$\beta=\frac12$.* The height $h$ was claimed to be $O(f(x_n))$. This used the same wrong picture, and it did not treat a bin that starts just before $\varepsilon x_n$. The new argument needs no bound on $h$ and no event: $L\ge a_n-8(K+2)m_n$ for every sample, where $K$ is the number of observations in $(0,x_n]$. Its mean is $a_n-24m_n$.
3. *The place of the pole.* The limit was taken on $(0,\infty)$, with a cut at the pole. At a pole inside $[0,1]$ no cut is needed there. With the same $f$ on both sides and $\beta=0.4$ the constant is $0.35$ after the data and $0.68$ before the data, and not $0.41$ and $0.74$. If $f$ is of smaller order on the other side, a bin can reach far over the pole. In the simulation this changes little: $0.403$ against $0.411$ for $\beta=0.4$, and nothing before the data. Poles with slow factors can also have different weights, and the weights converge since $f$ is tame.
4. *Convergence of the means.* The sentence on "$b$-parts" meant that the loss outside a window $(0,Ax_n]$ is a geometric series. That gives the upper bound. For the lower bound one must show that the cut at $Ax_n$ costs little, also if a bin of the best histogram ends just beside it. This was missing. It also shows that $\kappa$ is well defined. Inside the window nothing special is needed near $0$: the least losses for $f$ and for its limit differ by at most the distance of the two densities in $L^2$. Independence of the poles is not needed, since means add up.
5. *Sequences of densities.* The proof for one bounded density uses it only through its slope and an upper bound, and both are uniform here. Its lower bound already allows any height in the end bins of a block.
6. *Code.* It now has three cases: a pole at an end, a pole inside with a small $f$ on the other side, and a pole inside with the same $f$ on both sides. It allows three edges between neighbouring points in place of one, and uses 100 and 400 expected observations in place of 60 and 400. The values for 60 were up to $0.01$ too high. As a check before the data, the greedy bins in [the note](../explore/square.md#the-class-mathcal-f) for $\beta=0.4$ and $n=10^{11}$ have loss $0.745M_n$, where the limit of the best bins is $0.744$.

### Checked by the first agent

This reviewer wrote Lemmas 7 and 8, the new statement of Theorem 6, and the proof that a cut at the end of a window costs little. The author of the entry then read all of this step by step and found no gap. Whether $\kappa$ is monotone in $\beta$, or has a formula, is open. The simulation leaves an error of about $0.01$ from the finite window.

## Equal bins, several poles and the Haar estimate

*By a third AI agent, which wrote none of this. No human has read this.* Read: section 4 of the entry as of commit `8e7892ba`, with Theorems 5 and 6 taken as given. For the last part also pp. 1 to 7 and 16 to 26 of the [preprint](https://arxiv.org/abs/0907.1794) of Reynaud-Bouret, Rivoirard and Tuleau-Malot, with the proof of their Theorem 1. Everything was derived again by hand.

**Verdict.** All three parts are correct. The proof of Theorem 7 had one gap, which is repaired. No rate or constant changed.

| Claim | Verdict |
|:--|:--|
| Theorem 7, order of the loss | Correct, also for interior poles and different strengths. $0<\beta<\frac12$ and $f\sim a\lvert x-p\rvert^{-\beta}$ are both needed: a slow factor changes the order |
| Theorem 7, lower bound | Correct for every number of bins $k$. Few bins have a fixed positive bias, since $f$ is unbounded |
| Theorem 7, bias from above | **Gap**, repaired (1) |
| Comparison with the best bins | Correct. "Square of the error" meant the loss, now said |
| Several poles: $K_0$, unseen length, ratio of the parts, $\beta=\frac14$ | Correct |
| What takes the place of $J$: power of $a$, degree of $\Lambda_\beta$, sum over poles of equal order, $C_{0.3}$, $C_{0.4}$ | Correct. It uses the proof of Theorem 6, not only its statement. Before the data $\Lambda_\beta$ is another function, now said |
| Haar estimate, the three rates | Correct, with the one factor $\log n$ more at $\beta=\frac14$ |
| Haar estimate, use of the known theorem | Correct. Some conditions were not said (2) |

1. *Bins near the pole.* The proof took bins from $jh$ to $(j+1)h$, as if the pole were at an edge. A pole inside $[0,1]$ can be anywhere in its bin, and the next bin can start as close to it as one likes. There $h^3\sup f'^2$ is not bounded by the right order. Now all bins that come within $h$ of the pole are bounded by $\int f^2$.
2. *The known theorem.* It holds for $c\ge1$, $\gamma>c$, every $f\in L^2$ and large $n$, and the paper counts the Haar basis as a case. Its bound has the variance $\sigma_{jk}^2$, as used here. The constant of the last term depends on $\int f^2$. The coefficient of $1_{[0,1]}$ has variance $0$ and adds nothing. With $c=2$ the levels left out are finer than $t^{-2/(1-\beta)}$ for every $\beta<\frac12$. The constant is not uniform in $\beta$: the sums over levels are geometric with ratios that tend to $1$ at $\beta=\frac14$ and, for the fine levels, at $\beta=\frac12$.

**Numbers** (short runs, code not kept).

* *Equal bins,* exact loss for $(1-\beta)x^{-\beta}$: between $n=10^6$ and $10^8$ the exponent is right to within $0.001$ for $\beta=0.1,0.2,0.3,0.4$, as the entry says. For a pole at $1/\sqrt3$ with two strengths and a weaker pole at $0$, the bias times $k^{1-2\beta}$ stays between positive bounds. It varies with the place of the pole in its bin, by a factor of up to $5$ for $\beta=0.1$.
* *Several poles:* $K_0$ agrees with the integral at $n=10^{24}$ to within $0.5$ percent for $\beta=0.3,0.4,0.45$. For $\beta=0.4$, a pole at $0$ with $a=0.6$ and one at $\frac12$ with other equal strengths, the best bins before the data have $n^{1/3}$ times the loss $3.69$, $3.73$, $3.74$ at $n=10^5,10^6,10^7$. Extrapolated this is $3.75$. The formula with the table gives $3.76$.
* *Haar sum:* the bound of the theorem divided by the rate stays bounded up to $n=10^{10}$ for $\beta=0.1,0.25,0.3,0.4,0.45$. The estimate itself was not simulated.

**Not checked:** the papers that the proof of the known theorem cites, and the published version of it.

## The worst case over a class

*By a fourth AI agent, which wrote none of this. No human has read this.* Read: section 5 of the entry as of commit `caae88b4`. Also pp. 18 to 23 of Birgé's [2013 version](https://arxiv.org/abs/0808.1416), and Theorem 1 of Reynaud-Bouret, Rivoirard and Tuleau-Malot with the end of its proof. Everything was derived again by hand.

**Verdict.** Theorem 8 is correct with the same exponents. One remark below it was wrong: a pole $x^{-\beta}$ is *not* in the class with $\alpha=1$ and $b=\beta$.

| Claim | Verdict |
|:--|:--|
| Lower bound, first exponent | Correct for every $L>0$ and every $p$. The reason was missing, added |
| Lower bound, second exponent | Correct for all allowed $\alpha,p$, also for steps longer than the block. The constant is now explicit |
| The known theorem holds uniformly over the class | Correct, but it was not said (1) |
| Coefficients, $p\ge1$ and $p<1$, up to $\alpha=1$ | Correct. Existence of $s_i$ was missing, added |
| Masses, with the factor $j$ | Correct |
| Hölder's inequality, $a\le1$, the exponent $e$ | Correct. $a\le1$ is the same as $p\le2$, and $p=2$ gives $a=1$ |
| Ranges of levels, $e=0$, levels beyond $n^2$ | Correct |
| A pole is in the class with $\alpha=1$, $b=\beta$ | **Wrong** by a logarithm, repaired (2) |
| Equal bins have half the exponent | Correct only for $\beta\ge\frac14$, now said |
| Efromovich's classes | $x^{-\beta}$ is in them for $\alpha<\frac12-\beta$, not at equality, now said |
| What Birgé left open | Correct for $\alpha<1$. Two limits were not said (3) |

1. *Uniformity.* In the proof of the known theorem $\int f^2$ enters only as a factor of $\frac{\log n}n$. The other constants and the condition on $n$ do not depend on $f$. The coefficient bound gives $\int f^2\le1+C\sum_j2^{-2j\delta}$ for the whole class.
2. *The pole.* With $x=hy$ the norm to the power $p$ is $h^{1-\beta p}\int_0^{1/h-1}|y^{-\beta}-(y+1)^{-\beta}|^pdy$. For large $y$ the integrand is of order $y^{-(1+\beta)p}$. For $\alpha<1$ and $\frac1p=\alpha+\beta$ this can be integrated. For $\alpha=1$ it is $y^{-1}$. With $\alpha=1$ and $b>\beta$ the norm is of order $h$.
3. *Birgé.* His classes are Besov spaces. For $\alpha=1$ their usual definition has second differences, and then the pole is in the class at equality, as Earlier work says. So his class is larger there, by functions like this pole, and Theorem 8 is for the smaller one. His question also includes $1<\alpha<\frac1p$, which Theorem 8 does not treat. His lower bound is stated for all $\alpha<\frac1p$.

**Numbers** (short run, code not kept). The identities for $a$, $e$ and both ends were checked at $10^5$ random $(\alpha,b)$. For $\beta=0.3$ and $0.1$ with $\alpha=1$, $b=\beta$, the norm over $h$ to the power $p$ grows linearly in $\log\frac1h$ down to $h=10^{-8}$. The bounds for coefficients and masses held with constants at most $1$ for random step functions with blocks on many scales, for seven pairs $(\alpha,b)$. The estimate itself was not simulated.

**Not checked:** the lemmas in the proof of the known theorem, Efromovich's paper, and whether Theorem 8 is in the literature. The definition of Besov spaces is from memory, since Birgé only cites a book for it.

*Numbers in the next five sections.* They review older versions of section 6 of the entry. There Theorems 9 to 12 were about a tree with a [price with a logarithm](../entries/roughness.md#an-older-price), and their written proofs are no longer in the entry. Theorems 13 and 14 are now Theorems 9 and 10, (6) is now (8), and (8) is now (7). (5) and (9) kept their numbers, and the old (7) and (10) are gone. The present Theorem 11 is a new one, see [the crowd floor](#the-crowd-floor). The proof of part 3 of the new Theorem 10 was written later and is covered in the [last section](#part-3-and-the-classes-with-a-floor).

## The histogram from the sample

*By a fifth AI agent, which wrote none of this. No human has read this.* Read: section 6 of the entry as of commit `61c79471`, and the two facts at the end of section 5. Everything was derived again by hand.

**Verdict.** Theorem 9, the rates at a pole and the upper bound of Theorem 8 are correct. No step was wrong. Some conditions were missing, and Theorem 9 now has explicit constants.

| Claim | Verdict |
|:--|:--|
| The rule | Correct. The half-open intervals, the empty tree and the choice between equally good trees were not said (1) |
| The loss (5) | Correct for every sample, also with observations at dyadic points. It needs less than was said (2) |
| Good event, both bounds with $c_0,c_1$ | Correct for every $n\ge2$. The constants were not given (3) |
| Comparison of the trees | Correct |
| The bad event | Correct. $L\le4n^2+2\int f^2$ always holds, so $L$ has a mean |
| The price is fair | Correct. "Usual noise" meant $\sum_Q\frac{P(Q)}{n\lvert Q\rvert}$, now said |
| At a pole | Correct for all $0<\beta<\frac12$. It needs $\lambda\ge\lambda_0$, now said |
| The two facts for the class | Correct. For $p<1$ it was not said why the sum of differences is $f$, added. The norm of the averages is that of $\ell_q$, not $L^q$ |
| The upper bound over the class | Correct for all allowed $\alpha,p$, also for $p=2$ and $e=0$. The constant depends on $\lambda$ too, now said |
| "At a pole with $J=\infty$" in the answer | Too wide. The proof is for $(1-\beta)x^{-\beta}$ only, now said |

1. *Ties.* The bound holds for every best tree. If the choice depends on the counts alone, the loss is a random variable, since the counts take finitely many values.
2. *No basis of $L^2$ needed.* For Theorem 9 it is enough that the Haar functions of a tree are orthonormal and Bessel's inequality holds. Only the two applications use that the Haar functions are complete.
3. *Constants.* With $c_0=288$ and $c_1=49$ the proof works for $\lambda\ge4c_0c_1=56448$. The factors are then $5$ and $98\lambda+864$, both at most $100\lambda$. The intervals used are less than $4n^2$ and not only $6n^2$, which gives $32n^{-4}$ in the last term. So $\lambda_0$ and $A$ are gone from the statement.

**Numbers** (short runs, code not kept). Bernstein's exponent is at least $9\log n$ where $8\log n$ is used. The least possible $c_0$ and $c_1$ on the good event are $216$ and $48.2$. The loss computed directly and by (5) agree to rounding for $n=2,3,50,700$. The bound for the tree of the pole proof, divided by the rate, stays bounded from $n=10^4$ to $10^{64}$ for $\beta=0.1,0.25,0.3,0.4,0.48$. The identities for $a$, $e$ and both ends hold at $10^5$ random $(\alpha,b)$. The simulation was run again and gave the same exponents.

**Not checked by anyone else:** the explicit constants in Theorem 9, and the sentences added here. Theorem 7 was not read again.

## Finite roughness of order $\frac23$

*By a sixth AI agent, which did not write Theorem 10. No human has read this.* Read: Theorem 10 in section 6 of the entry as of commit `a3a2aebe`, with Theorem 9 taken as given. Everything was derived again by hand.

**Verdict.** Theorem 10 and its proof are correct. The statement did not change. One remark gave a wrong reason (1).

| Claim | Verdict |
|:--|:--|
| The two inequalities | Correct for every $f\ge0$, also if $f=0$ on a part of $I$ or on all of it. If $g\notin L^2(I)$, the right sides are infinite |
| The tree | Correct. It is finite, since $\lvert I\rvert\ge n^{-2}$ |
| Price | Correct. The two cases were not needed: both bounds hold for every $I\in T$, now (6) |
| Number of levels | Correct, and at most $5\log n$ for $n\ge2$ |
| Leaves | Correct. If $T$ is not empty, every leaf is a half of some $I\in T$, and $v_Q\le2v_I$. If $T$ is empty, the only leaf is $[0,1]$, which may be cut |
| Short leaves | Correct |
| $\int f^2\le1+V^{3/2}$ | Correct. That $V<\infty$ gives $f\in L^2$ was not said, added |
| All terms fit for $n\ge2$ | Correct, but it was not shown, added |
| $\mathcal F$, and tame densities with $J<\infty$ | Correct. The second is in the proof of Theorem 4 |
| A logarithm is needed | Correct. The table needs $M>1$ and $v>0$ fixed, now said |
| Theorems 8 and 10 | Correct, with another reason (1) |

1. *Bounded variation is in Theorem 8.* The entry gave jumps and bounded variation as what Theorem 10 has and Theorem 8 has not. But $\bigl(\int|f(x+h)-f(x)|^pdx\bigr)^{1/p}\le h\operatorname{TV}(f)$ for $p<1$. So $\alpha=1$ and $\frac45\le p<1$ give the exponent $\frac23$. The difference is at bounded densities with many thin spikes. The entry now has one for which Theorem 8 gives at most $0.553$.
2. *The factor $\log n$ in front.* For $p>\frac23$ it can be removed, with the same tree. The new proof is now a part of [the entry](../entries/roughness.md#proof-of-the-rates), in part 2 of Theorem 10. For $p=\frac23$ and a bound that is uniform in $V$, Theorem 9 is not enough. Take about $(\frac n{\log n})^{1/3}$ spikes of width $\frac{\log n}n$, as in the lower bound of the table. A dyadic tree that finds a spike has about $\log n$ intervals above it, and each has a price of order $\frac{\log n}n$. This is a sketch, and it says nothing about the loss itself.

**Numbers** (short run, code not kept). On a grid of $2^{20}$ cells, for seven densities with poles, jumps, zeros, spikes and wild steps and $n=2,30,1000$: both inequalities, the price of each level, and both steps of the new bound for the first part of the price hold.

The reviewer wrote the section "One logarithm less" and the density with spikes. The author of Theorem 10 then checked both by hand, and found them correct.

## Every density, and the rate for tame ones

*By a seventh AI agent, which did not write Theorems 11 and 12. No human has read this.* Read: Theorems 11 and 12 in section 6 of the entry and open problem 2, as of commit `7523ad99`, with Theorems 5, 9 and 10 taken as given. Everything was derived again by hand.

**Verdict.** Both theorems and their proofs are correct. Neither statement changed. Some small steps were not said (1), and two sentences beside the theorems were wrong or too wide (2).

| Claim | Verdict |
|:--|:--|
| (6) for a function that is not a density | Correct. The two inequalities need only $f_1\ge0$ |
| Price, $v_I\le2u_I+\int_If_2^2$, number of levels | Correct, $1+2\log_2n\le5\log n$ for $n\ge2$ |
| Bias, leaves that may be cut, empty tree | Correct. $[0,1]$ may always be cut |
| Short leaves, two bounds combined | Correct: $S\le a$ and $S\le b$ give $S\le a^{2/3}b^{1/3}$ |
| Every $n\ge2$, constant depends only on $\lambda$ | Correct |
| $V_1=\infty$, or $f_1\notin L^4$ | Nothing to prove, and $f_1=0$ makes the infimum finite. $f_1$ measurable is enough |
| $\int m\le(2\log n)^{2/3}M_n$ and $M_n\ge cn^{-2/3}$ | Correct |
| The crossover | Correct, also with ties. $f>0$ inside a pole piece |
| $\lvert(1/f)'\rvert\to\infty$ at a pole | Correct. This is where $f\in L^2$ is used |
| Lemma from Theorem 4 on the cut pieces | Correct. It does not use values at the ends, so jumps and poles do no harm. $f_1$ is bounded |
| At most $K$ intervals across a cut | Correct. An interval across several cuts counts once |
| $1/f$ is concave up to the pole | Correct. $2x_n$ must be in the piece, now said |
| $\int g_1^2$ | Correct. The pieces $x>x_n$ do not shrink, since $x_n\to0$ |
| The power $\frac53$ | Correct: $1$ from the levels and $\frac23$ from $t^{4/3}$. It can be lowered (3) |

1. *Steps added.* Why $x_n\to0$, what to do with ties, $f_1\le f$, and how the bound for $S$ fits the statement. The theorem holds for every $n\ge2$ if it holds for large $n$. Tameness is used only for the finitely many monotone pieces.
2. *Sentences changed.* With $f_1=f$ Theorem 11 is not Theorem 10 with a worse constant: the power of $1+V$ is $\frac52$ and not $\frac32$. Open problem 2 left out that $f$ is not piecewise constant, where $M_n=0$.
3. *Fewer logarithms.* The maximal function of "One logarithm less" does not help for $J=\infty$. At a pole of order above $\frac14$, cut off at $x_n$, its integral has a factor $\log\frac1{x_n}$. A direct count does help, and gives the power $\frac23$. The new proof was in the entry up to commit `0ecb937d`. Nobody else has checked it.

**Numbers** (short run, code not kept). The price and bias of the tree in the proof were computed for $n=10^3,10^5,10^7,10^9$ and six densities with an odd pole or two sides: $x^{-0.4}$ on both sides, orders $0.4$ and $0.27$, $x^{-1/2}(\log\frac1x)^{-0.8}$ next to a jump, $x^{-1/4}(\log\frac1x)^{-1/2}$ next to a zero piece, $\log\frac1x$ against order $0.45$, and $x^{-1/4}(\log\frac1x)^{1/2}$ against $x^{-1/2}(\log\frac1x)^{-1}$. Divided by $(\log n)^{2/3}M_n$ they stay between $0.15$ and $1.01$ and do not grow with $n$ by more than a few percent. This uses no constant $\lambda$ and no sample.

## Fewer logarithms for tame densities

Checked in January 2027 by an AI agent that did not write the proof. No human has read it. No change was needed.

* *Reduction to $A$:* the constants $2A+10t^{4/3}V_1+D$ and $2A+8t^{4/3}V_1$ follow, as each $I_Q$ has at most two leaves.
* *Far intervals:* the intervals that contain the point at distance $z$ are nested, and the largest has length at most $y_I\le z$. So the bound $2z$ holds.
* *Poles:* $E$ near a pole is the pole and $x_s\le4h$, so a near interval lies within $6h$. The bound $9hf_s(h)$ is $4h+5h$. The count of levels holds also if the two sides have different orders, since $H$ is the sum over the sides.
* *Size of $t^2H$:* $x_sH_s^2\le\int_0^{x_s}f_s^2$, which is a part of $\int m$.

This proof uses tameness once more than Theorem 12: the limit $\beta_s$ must exist. It does not show that the power $\frac23$ is the best possible.

## A constant price and a floor

Checked in January 2027 by an AI agent that did not write Theorems 13 and 14. No human has read this. Read: the subsection "Without logarithms" in section 6 of the entry, as of commit `7a3a5371`. Theorems 4 and 9 and (6) were taken as given. Everything else was derived again by hand.

**Verdict.** Both theorems and their proofs are correct. No constant changed. Part 4 of Theorem 14 now also covers piecewise constant $f$, and some small steps were added.

| Step | Verdict |
|:--|:--|
| Good event, $4n^{-4.25}$, complement | Correct. The exact Chernoff exponent is $0.076K$ per tail, more than $\frac K{16}$ |
| Comparison (8) | Correct. $\hat v_I$ is compared with $w_I$ only on $T$ and on $\mathcal A$. The factor $5$ of the bias could be $4$ |
| Clusters | Correct. $\mathcal A$ and $C(J)$ contain all intervals on the way up to the root. Leaves of $R$ may be new roots or have tiny mass, since only the mass of $I_Q$ is used |
| Exponential moment | Correct. The cut-off of the mixture is done for each leaf before the mean is taken, and the integrand is positive, so $1_\Omega$ can be dropped. $(4/\sqrt3)^{D+1}\le(16/3)^D$ needs $D\ge1$, which holds |
| Sum over trees | Correct. At $\lambda=2500$ it is $0.75$ |
| New roots | Correct. Roots of one generation are disjoint, and there are at most $1+2\log_2n\le5\log n$ generations |
| Small $n$ | If no interval may be cut, both sides have only the empty tree. Nothing breaks |
| Huge peaks | No bound on $f$ is used. A peak with mass below the floor is paid in full in $\int(f-f_T)^2$ |
| Hidden spikes at $p=\frac23$ | No conflict. $(n/\log n)^{1/3}$ spikes of mass about $\frac{\log n}n$ are below the floor and cost $(\frac{\log n}n)^{2/3}$, the minimax rate |
| (9) | Correct in both cases |
| Part 1 | Correct, and its power of $\log n$ agrees with the table of minimax rates |
| Part 2 | Correct. $f\ge m$ is needed: it makes light leaves short |
| Part 3, light leaves | Correct. Zeros such as $e^{-1/x}$ do no harm, since there is at most one steep leaf for each $k$ and the sum over $k$ is geometric |
| Part 3, $h^*\ge2x_n$ | Correct. $(xf)'\ge\frac13f$ needs the limit $\beta\le\frac12$, so tameness and $f\in L^2$ |
| Part 3, near intervals | Correct, also if the two sides of a pole differ |
| Order of $F_n$, and part 4 | Correct, also for order $0$ and for slowly varying factors |

*Changes.*

1. Part 4 assumed that $f$ is not piecewise constant, but the answer at the top of the entry did not. The case is easy and is now included.
2. At powers with $\beta>\frac14$ the theorem shows that *at most* a power of $\log n$ is lost. The text now says so, and why the loss is real at an end of $[0,1]$. Nobody else has checked that sentence.
3. Short leaves that contain $h^*$, light leaves that reach over two pieces, and leaves of $T$ outside $\mathcal A$ were not mentioned.

**Numbers** (short runs, code not kept).

* *The noise.* For $n=2^{18}$ and the uniform density, the mean of the largest $\sum_R(5\xi_I^2-\lambda w_I)$ over trees was divided by $w_{[0,1]}$. With $\lambda=15$ and $18$ levels it is $16383$ without a floor, and $71$ with the floor $nP(I)\ge35$. With $12$ and $16$ levels the floor gives $27$ and $68$, so it stops the growth. Poles of order $0.3$ and $0.45$ give $94$ and $102$. For $\lambda=60$ all are $0$ in 30 samples, far below the bound $320$, which is for $\lambda\ge2500$.
* *The exponential moment* for two and three leaves of very unequal mass is about $1.07$. The bounds are $5.3$ and $28.4$.
* *(9):* the largest ratio of $b_Q(f)^2$ to $P(Q)^{2/3}b_Q(g)^{2/3}$ in $200000$ random step functions is $1.00$. So perhaps the factor $2$ is not needed.
* *Part 3.* Price and bias of the tree in the proof, with $K=100$ and a pole at $0$, were divided by $M_n+F_n$. For $\beta$ from $0.1$ to $0.45$ and $n=10^4,\dots,10^{12}$ this stays between $0.7$ and $2.1$.

## Part 3 and the classes with a floor

*Three written proofs in [section 6](../entries/roughness.md#proof-of-the-rates) are newer than the reports above: the tree for part 3 of Theorem 10, the bound for $F_n$, and the step "the floor" in part 5. The agent who merged them, and did not write them, read them line by line. No human has read this.*

**Verdict: correct, no changes.**

* *The cutoff.* If $\{f>H\}$ had more mass than $\frac\mu2$, it would have a part with mass in $(\frac\mu2,\mu]$, since $f\,dx$ has no atoms. This contradicts $H\int_Af\le F$. So the step is complete.
* *Near intervals.* $\frac{2H}n=\frac{4F}{2Kn\tau}=\frac{2F}{K\log n}$, as stated.
* *Far intervals.* They contain no end of a piece, so $y_I\ge|I|$ holds for the end from which $|g'|$ falls. The factors $2$ (half of $I_Q$), $2$ ($|I_Q|=2|Q|$) and $2$ (the length $2z$) give the $8$.
* *The bound for $F_n$* needs $|f'|\ge\frac{\beta f}{2x}$, which holds near the pole as $\frac{x|f'|}f\to\beta>0$.
* *The classes.* The second bound is $\mu^{2-p}2^{j(2-p-\alpha p)}$ up to a constant. At $2^j=\mu^{-1/(1+\alpha)}$ the exponent of $\mu$ is $\frac{\alpha(2-p)+\alpha p}{1+\alpha}=\frac{2\alpha}{1+\alpha}$. At $2^j=\mu^{-1/(1-b)}$ it is $\frac{p(\alpha+b)-2b}{1-b}=\frac{1-2b}{1-b}$, since $p(\alpha+b)=1$.

## The crowd floor

*Read by a second AI agent, which did not know the opinion of the first: [the proof](../explore/crowd-floor.md) of Theorem 11, as of commit `4b8b7e1f`. No human has read it.*

**Verdict: correct after small repairs, all made.** It derived every step again by hand. It took as known Theorem 5, the identity (5) of the entry, and the bounds for negatively associated counts.

1. The bound on $\xi_I^2$ in (2) lacked a factor $4$. Constants absorb it.
2. $f$ must be locally absolutely continuous away from $E$, or a Cantor staircase gets in. One $\beta'>0$ must serve all weak sides.
3. The intervals near a pole on its weak side were not counted in the crowd. There are at most $C\frac XL$ of them.
4. Powers need constant exponents, and every pole of the largest order needs the condition on its place.
5. Small $n$, the case $L>x_0$ and $N_I=0$ were not mentioned.

*Attacks that failed.* The constants are chosen in the order $K,\lambda,x_0,A,n$, with no circle. The events on counts are all increasing or all decreasing where a product bound is used. Numerical checks of the two tail bounds found no violation.

*Not checked:* whether the rate fails at other places of the pole, and what Sart (2026) says.
