# Review of sections 4, 5, 7 and 8 of the survey

*The numbers are those at the time of the review. Theorem 5.3 (`number_price`) is no longer numbered, and 5.4 and 5.5 are now 5.3 and 5.4.*

*Written by an AI agent that did not write these sections. No human has read this.*

Read: sections 4, 5, 7 and 8 of the [survey](../survey.md). Every theorem was compared with its Lean statement and the definitions that decide its meaning. No Lean file was built and no Lean proof was read. The ideas were compared with the proofs in the entries. "Fixed" means changed in the survey together with this review.

## Verdicts

| Section | Verdict |
|:--|:--|
| 4. A pilot picks | Correct. Theorem 4.3 was said for more rules than Lean covers |
| 5. The fit picks | The theorems are correct after small additions. One sentence contradicted Theorem 5.2, and one bound was rounded the wrong way. Still too long |
| 7. What the best histogram looks like | Correct. Some simulated numbers looked more exact than they are |
| 8. Where the picture ends | Theorems 8.1 to 8.5 are correct. Four of the eight open problems were not stated exactly, and two said too much about what an answer would show |

No theorem marked Lean was found to be false.

## Findings

**Serious** (the text said more than is true or proved). All are fixed.

1. *Section 5, price per bin.* "Can a price replace the width? Only if it grows" says that a growing price can. By Theorem 5.2 no price does: the loss keeps the factor $\Lambda^{2/3}$.
2. *Section 5, number of bins of the string.* "At least $1.33$" is above the proved bound. [`string_count`](../lean/StringBins/Count.lean) has every number below $2G$, and $G>0.6635$ gives $1.327$. It is now $1.32$.
3. *Section 8, problem 3.* The text said that CART would lose to "the simplest" method, which reads as equal bins. $C_{\rm fix}J$ is the limit of the best bins fixed in advance. Equal bins reach it only if $f'^2/f$ is constant. The text also did not say that the proved excess is only $3.001/3$.
4. *Section 8, problem 2.* "Searching for edges does not pay" is false in general, since a pilot searches all edges and gets $0.22$. It is about choosing edges by their fit.

**Moderate.** All are fixed.

5. *Theorems 4.3, 5.1 and 5.2.* In Lean a rule ([`IsRule`](../lean/Survey/Basic.lean)) takes countably many partitions as values, each on a measurable event. The text did not say so. One sentence in section 4 now does.
6. *Theorem 5.2.* The mean was said to tend to infinity for $0\le q\le\frac12$ without $\lambda\ge0$, which Lean needs and which $q=0$ does not give. The case $q=1$ was left out without a word.
7. *Theorems 5.1 and 5.2.* The tolerance is for the score with the price included.
8. *Theorem 5.4.* "$h$ lies between two multiples" is for all large $n$.
9. *Theorem 5.5.* The bins of the string have observations at their edges. Lean counts each of them in the bin where the string is steeper. The text did not say where.
10. *After Theorem 5.3.* The claims on hold-out and hindsight did not name their density, and mentioned conditions on $w$ only. Lean also has conditions on $\tau$ and on the size of the hold-out sample.
11. *Section 5, trees with balanced cuts.* "A high enough price" hid that the price depends on the bounds of $f$.
12. *Theorem 7.2.* The normal, Cauchy, exponential and Gamma densities live on unbounded intervals. The text did not say what a histogram is there.
13. *Section 5, peaks.* "Fitted bins are for peaks" rests on one density in one simulation. The sentence is gone.
14. *Theorem 8.5.* The bound is compared with the oracle at $f$, not at $g$. At $g$ the oracle may lose more too. The text now says so.
15. *Problem 1.* Smoothness of $f$ and the unit of the loss were missing. The simulated values $0.73$ and $0.885$ are added.
16. *Problem 5.* "A tree, built with $f$ known" could be a greedy tree. [`equal_price`](../lean/CountGap/Upper.lean) is about the best tree for the sample.
17. *Problem 7.* The constant may depend on $f$. The normal limit needs its scaling, because the variance divided by $n$ need not converge.

**Small.** All are fixed.

18. *Section 4.* "Both rules minimize" stood before two different scores.
19. *Section 4.* The factors $5.3$, $2.0$ and $1.3$ use the simulated $C$ and the leading term of the truth's loss. "In practice it is better" did not say that both sides of the ratio have edges on the same grid.
20. *Section 5.* "Four ways out" had five headings. A number of bins is a price in disguise, as Theorem 5.3 says, so it is now a part of the section on prices. The four ways are named in one sentence.
21. *Section 5.* "$9$ for $g=100$" is the value of $2\log g$. The mean of the largest of $100$ variables is $7.7$.
22. *Section 5.* The equal bins at the sharp peak lost $5.6$ to $6.0$, not "about 6".
23. *Section 7.* $51$ and $5150$ come from $\kappa=0.52\pm0.04$. They now have their errors, $\pm4$ and $\pm400$.
24. *Section 7.* The text said that the normal limit fails for some smooth densities and gave as reason that the variance has no limit. The linked theorem is only about the variance, and so is the text now.
25. *Section 8.* The heading has six limits, but the formula for the loss survives the first two, jumps and tails. The text now says so.

## The ideas

| Idea | Verdict |
|:--|:--|
| 4.1, 4.4, 5.1, 7.1, 7.2, 7.3 | The true reason, with the stated order |
| 4.3 | The true reason. It does not explain why the excess is a fixed share of the loss. Left as it is |
| 5.2, the place of the jump | True |
| 5.2, the factor three | Had no reason. Added: just below $\Lambda$ the sum is that of section 2 with noise $\Lambda$, one third bias and two thirds noise. Just above, only the bias is left |
| 5.3 | Only the easy half. The other half is added |
| 5.4 | Did not explain the double logarithm. Added: $\log M$ partly new draws, and the largest is about $2\log\log M$ |
| 5.5 | Did not give $n^{-2/3}J$. Added: the known local error, squared and integrated |

## Numbers

Recomputed, and correct unless listed above:

* *Section 4.* Pilot error $\frac{11}{12n}$ (exactly, and by 20,000 samples of size 200: $0.911/n$). Ratios $5.28$, $1.99$, $1.28$. Slope $0.01$ against a standard error of $0.110$. The mean sum of cubed lengths for the factor five: $0.1997$ in 1,500 samples of size 2,000, limit $\frac15$, so $b^2/60$.
* *Section 5.* The spike adds $1000^2\cdot10^{-6}=1$. $\frac13C_{\rm fix}=0.2752$. The function of $q$ is $4.52$ at $0.55$, $3.15$ at $0.75$, tends to $3$ from below $1$ and to $1$ from above. $\log\log100=1.53$. In the picture the best fitted dot is at $0.855$ and equal bins at $0.330$. $0.6635/0.32509=2.041$ and $0.6645/0.8255=0.805$.
* *Section 7.* $\int(f|f'|)^{1/3}=0.990$, so $51.5$ and $5149$ bins, $5.04$ per natural length. Equal bins $55.03$. Standard deviation $612$. Uniform density $39.6$. Borel shares $0.368$, $0.135$, $0.075$.
* *Section 8.* For $w=n^{-3/2}$ the order $n^{-1/3}$. $r\,n(n-1)\cdots(n-r+1)/n^{r+1}$ is the birthday law. $f=3x^2$ has $f'^2/f=12$.

## Section 5 is long

It had about 1580 words, formulas included. Repeats are cut, but the missing hypotheses and reasons took more room, so it now has about 1770. Theorem 5.3 is shorter: that $\hat kw$ converges is left to the entry. What could go next, in this order:

1. Theorem 5.3 (about 170 words with its idea). One sentence would do: at widths of order $n^{-1/3}$ a number of bins is a price per bin, with a link to the [entry](../entries/bin-number.md#6-a-number-of-bins-is-a-price-per-bin).
2. The numbers for BIC (about 60 words), which belong to the table in the [entry](../entries/width-and-price.md#6-usual-penalties).
3. The second half of Theorem 5.4, with the double logarithm and its idea (about 110 words). "If and only if" is the message.
4. The picture of a simulated string, if space is short.

Cuts 1 to 3 bring the section to about 1450 words. They remove statements, so they are left to the user.

## Not changed

* The note under the title of the survey still says that only the opening and sections 1, 2, 3 and 6 are written. It belongs to another review.
