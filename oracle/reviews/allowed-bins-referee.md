# Referee report on smaller families of partitions

*Written by an AI agent acting as referee. No human has read it. Commit reviewed: `2753090c`.*

Reviewed: [allowed-bins.md](../notes/allowed-bins.md), [priced-trees.tex](../note/priced-trees.tex), [priced-fraction.md](../notes/priced-fraction.md), and section 5 of [width-and-price.md](../entries/width-and-price.md).

## Verdict

Propositions 1 and 2 of `allowed-bins.md` and the theorems of `priced-trees.tex` may be cited as stated, with status Paper, refereed by an AI agent. I found only small slips and short omissions in their proofs. Section 5 of the entry may **not** be cited as it stands. Its first bullet is false for least squares under the price that the entry's own Setting defines, and for likelihood it leaves out two hypotheses. Both are cured by changing the wording.

| Statement | Verdict |
|---|---|
| Allowed bins, Proposition 1, least squares, price $\lambda D$ or $\lambda(D+V)$ | correct |
| Allowed bins, Proposition 1, likelihood | correct |
| Allowed bins, Brownian version without a floor | correct after a one-word repair (finding 3) |
| Allowed bins, Proposition 2 | correct |
| Allowed bins, examples (trees, floor only) | correct |
| Priced trees, noise lemma (section 3) and bounds $4.25<t_{\mathrm c}\le4.45$ | correct, the bounds are computer-assisted |
| Priced trees, fine widths, both halves | correct |
| Priced trees, width on the statistical scale, and the zero price formula | correct, one estimate needs a line (finding 4) |
| Priced trees, wide bins | correct |
| Priced trees, sparse widths and no floor | correct |
| Priced trees, finite fit with infinite risk | correct |
| Priced trees, large prices | correct |
| Priced fraction, sample theorem and formulas (1), (2) | correct, and contained in the paper draft |
| Entry, section 5, "Similar neighbours" | **wrong as worded for least squares**, incomplete for likelihood |
| Entry, section 5, "The least width is needed also for trees" | correct, but under the entry's price the cited proof needs one more line (finding 2) |

## Findings

### 1. Serious. The entry changes the price, and the first bullet becomes false

*Place:* [width-and-price.md](../entries/width-and-price.md), section 5, first bullet, read with "Setting".

The Setting defines the least squares price as $\lambda\sum_I\hat f_I(1-N_I/n)$, proportional to the height. Proposition 1 uses $\lambda D$, the same charge for every bin. The bullet says "a large fixed price gives $n^{-2/3}$ for bounded $f\in H^1$" and does not mention the change. Where $f$ is small, the entry's price charges almost nothing for the bins that surround an isolated cluster of points.

*Counterexample.* This is my own argument and nobody has refereed it. Take $f(x)=2x$, any $a>0$ and any fixed $\lambda$. Use dyadic partitions with neighbouring ratios in $[\frac12,2]$ and widths at least $h$, the least dyadic number $\ge a\log n/n$. All conditions in the bullet hold, since equal dyadic bins of width about $n^{-1/3}$ belong to the family.

1. Fix a small dyadic $\varepsilon$ and let $J=[\varepsilon/2,\varepsilon]$, so $\varepsilon\le f\le2\varepsilon$ on $J$. Start from $K\asymp n^{1/2}$ equal blocks. About $M=\varepsilon K/2$ of them lie in $J$.
2. A cell of width $h$ in $J$ has mean count between $a\varepsilon\log n$ and $4a\varepsilon\log n$. Put $c=1/(8\log(1/(a\varepsilon)))$. For small $\varepsilon$, a count of at least $c\log n$ has probability at least $n^{-0.45-o(1)}$, by the Poisson mass formula. Each block has $n^{1/2-o(1)}$ cells. So with probability tending to one every block in $J$ contains such a cell.
3. Isolate one such cell per block by the construction in the proof of Proposition 2. This uses at most $C'M\log n$ bins in $J$, with $C'$ absolute. The noise term satisfies $N_P\ge Mc^2\log n/(8a)$.
4. Up to $o(N_P)$ the entry's price is at most $2\lambda\varepsilon C'M\log n+O(\lambda K)$. The fluctuations of the heights add at most $\lambda(D_JN_P/(nh))^{1/2}=o(N_P)$ by Cauchy–Schwarz, where $D_J$ is the number of bins in $J$.
5. As $\varepsilon\to0$, $c^2$ falls only like $1/\log^2(1/\varepsilon)$. So a small fixed $\varepsilon$, depending on $\lambda$ and $a$, makes the gain exceed the price by a positive multiple of $M\log n$. The bias is $O(1)$ and the cross term is $O_P(\sqrt n)$.
6. The price and the bias are not negative. So the selected fit has $N_{\hat P}\ge c''\sqrt n\log n$, and its loss is at least $c''n^{-1/2}\log n$, much larger than $n^{-2/3}$.

*Also missing for likelihood.* Proposition 1 needs $f\ge m>0$, and $a$ large depending on $m$ and $\max f$. The bullet says only "at least $a\log n/n$" and "bounded $f\in H^1$". The loss is squared error. The note explicitly makes no claim for Kullback–Leibler loss, which the Setting also allows.

*Repair.* Replace the first bullet by:

> **Similar neighbours** (Paper, refereed by an AI agent). Here every bin costs the same: minimise $-n\int\hat f^2+\lambda|D|$, not the price in the Setting. Suppose every allowed partition has widths at least $a\log n/n$, and the sum of $|\log(|I_{i+1}|/|I_i|)|$ over neighbouring bins is at most a constant times its number of bins. Suppose also that some allowed partition has $O(n^{1/3})$ bins, all of width $O(n^{-1/3})$. Then a large fixed $\lambda$ gives expected squared error $O(n^{-2/3})$ for every density $f\in H^1$. The same holds for likelihood if $f$ is bounded away from zero and $a$ is large enough.

If the entry wants to keep its own least squares price, add $f\ge m>0$ and $a$ large. Then all heights lie in $[m/2,2M]$ with high probability, where $M=\max f$. The price is then between $\frac{\lambda m}2(D-1)$ and $2\lambda M(D-1)$, and the proof of Proposition 1 applies.

The tree example also needs a condition: the trees must be allowed to grow until every width is at most $n^{-1/3}$. The note says this and the entry does not.

### 2. Moderate. Second bullet of the entry: the same change of price

*Place:* the same section, second bullet.

Proposition 2 covers penalties bounded by a multiple of $D$. The entry's price is not bounded that way, because isolated cells are tall. The claim is still true. On the constructed partition let $u=nh\ge1$. Then

$$\sum_I\hat f_I\le\tfrac32D+\Bigl(D\sum_I(\hat f_I-\bar f_I)^2\Bigr)^{1/2}\le\tfrac32D+(DN_P)^{1/2}.$$

Here $D\le CK\log n$ and $N_P\ge A^2K\log n/4$, so the last term is at most $2\sqrt C\,N_P/A$. Choose $A$ large.

*Repair:* add these two lines to the note, or say in the entry that each bin costs the same. The entry omits the condition $w\ge1/n$. This does no harm for $0<w<1/n$, since the family only grows and the bound covers larger families. At $w=0$ no best fit exists, so write $0<w=o(\log n/n)$.

### 3. Minor. Off by one in the Brownian version

*Place:* `allowed-bins.md`, "Brownian version without a floor". The text says $k_1\le\log_2D+A$. Three equal bins have $k_1=2>\log_23$ and $A=0$. *Repair:* $k_1\le\log_2D+1+A$. The count changes by a constant factor only.

### 4. Minor. A bound that drops a term

*Place:* `priced-trees.tex`, section 4.2, "A refinement for positive scaled floors". The text bounds the extra cost where $a=|f'|>0$ by $C\int\Pr(x\in S)^{1/2}dx$, from the noise inequality and the cap on the number of leaves. Those two alone leave the bias term $A_I$, which adds $CL^2\int|f'|^2\Pr(x\in S)^{1/2}dx$ (with block averages of $|f'|^2$). *Repair:* keep this term. By the bound on $\Pr(x\in S)$ just above and reverse Fatou, its limit superior is at most $C/L$. Comparison with the full tree works too. The conclusion stands.

### 5. Minor. A redundant condition

*Place:* `priced-trees.tex`, condition (high). The requirement $\lambda>t_4$ follows from $\alpha>0$, since $\frac{1+2\theta}{1-2\theta}\ge(1-2\theta)^{-1/2}$ turns $\alpha>0$ into the chi-square tree count, which holds only above $t_4$ when $\lambda>1$. It can be dropped or marked as implied.

### 6. Minor. The limits for unequal fractions are reached slowly

*Place:* `priced-trees.tex`, zero price formula and numerical section. At price zero, $p=0.4$, $c=0.7$ and constant $f$ with the slope term added, I computed the full-tree value directly. The limit is 0.986. The values at $n=10^6,10^{10},10^{25}$ are 1.003, 0.942 and 0.971. The theorem is not affected, but the text should say that errors of a few percent remain at every practical $n$. Close agreement at $n=10^6$ should not be read as precision of the limit.

### 7. Minor. Status and duplication

`priced-fraction.md` proves the special case $nw_n/\log n\to\infty$, $\lambda>t_4$, of the paper draft. It has no result that the draft lacks, so it can be retired as the ledger plans. Its formula (2) agrees with the paper's phase convention. The bounds on $t_{\mathrm c}$ rest on a program, so mark them Computer-assisted.

## What I checked

* **Proposition 1.** I rederived the code count, the disjointness of boxes of equal parity, the bound $Z(I)^2\le3Z(B)^2$, the Poisson tail with truncation, the step back to $n$ points, and the log variation after subdivision. I also rederived the integration by parts, the absorption and the exceptional event. $\lambda$ depends on $a,b,M$ only (and $m$ for likelihood). $\|f'\|$ and $B$ enter only the constants in the rates. The bound covers all partitions at once, so data-dependent families are allowed.
* **Proposition 2.** I rederived the count probability, the marking rule and the score identity. A script built the marked partitions at four depths, 40 random cases each. All neighbouring ratios were at most 2.
* **Critical price.** I read the rounding directions in [critical.py](../sim/priced_fraction/critical.py) and found each one correct. A rerun gave exactly the recorded integers.
* **Trees.** I rederived the scaling $\kappa=(a^2/b)^{1/3}$, the overshoot laws, both moments of the overshoot, the stop probabilities, the pure noise limit on both sides of $t_{\mathrm c}$, the infinite-risk criterion and the comparison without a floor.
* **Simulation, with new code.** $n^{2/3}$ times the risk at $p=0.4$, $n=10^6$ unless noted. $f_1=\frac12+x$. $f_2$ is $\frac34$ on $[0,\frac12]$ and then has slope 2. "Fine" means $w=n^{-2/3}$.

| Case | Sample (s.e.) | Formula |
|---|---|---|
| least squares, $f_1$, $\lambda=12$, fine | 1.857 (0.008) | 1.846 |
| likelihood, $f_1$, $\lambda=8$, fine | 1.524 (0.007) | 1.534 |
| likelihood, $f_2$, $\lambda=6$, fine | 1.310 (0.007) | 1.305 |
| likelihood, $f_2$, $\lambda=1$, $c=1$ | 1.107 (0.004) | 1.124 |
| least squares, $f_2$, $\lambda=2$, $c=0.5$ | 0.980 (0.005) | 1.003 |
| least squares, $f_2$, $\lambda=2$, $c=0.2$ | 1.507 (0.010) | 1.604 |
| the same, $n=10^7$ | 1.587 (0.011) | 1.607 |
| least squares, $f_1$, $\lambda=0$, $c=0.7$ | 1.010 (0.006) | 0.984 |

The formula column is itself a Monte Carlo value with cutoffs. Several gaps exceed the standard errors. The gap at $c=0.2$ shrinks with $n$, and finding 6 accounts for the one at price zero. The table supports the formulas but does not prove them.

## Dependencies

* `allowed-bins.md` is self-contained apart from textbook inequalities (Bernstein, Chernoff, Dvoretzky–Kiefer–Wolfowitz).
* `priced-trees.tex` uses no other project note. It uses the Komlós–Major–Tusnády coupling, Gaussian concentration and renewal theory. These are standard, and I did not open the cited sources.
* [adaptive-trees.tex](../note/adaptive-trees.tex) cites `priced-trees.tex`. I did not review it.
* Nothing here is in Lean.

## Not checked

* The attributions and the literature. No claim that a result is new should rest on this report.
* The arithmetic case (periodic profiles) and the wide bin theorem by simulation. I checked them on paper only.
* The transfer to samples of the no-floor likelihood result by simulation.
* The table and figure of `priced-trees.tex`, beyond reading the code that made them.
* The compiled PDF against the source.
* A second reading of the counterexample in finding 1. It should get one if the entry is to state it. The repair does not depend on it.
