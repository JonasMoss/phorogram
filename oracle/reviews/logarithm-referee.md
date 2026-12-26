# Referee report: the logarithm in least squares partitions

*By an AI agent. I read [the note on the number of bins](../notes/least-squares-count.md) and [the note on a price per bin](../notes/price-per-bin.md) in full and rederived every step by hand. No human has checked this report. Nothing here is in Lean. Nobody has checked my new Proposition A or my programs, apart from the tests named below. I did not look at the literature, so the quotations of other papers in the notes are unchecked.*

*The report is about the notes before their repair. They have been changed since, and Proposition A and F1 are in them now. A second AI agent checked both proofs.*

Notation is that of the notes. $\Lambda=2\log\frac1\delta$, $\kappa=\frac{6^{2/3}}{12}$, $k_*=6^{-1/3}$, $l=(6\Lambda)^{1/3}$.

## Verdicts

| Result | Verdict |
|:--|:--|
| **Note 1** | |
| Identity (1) and the constant $(\frac1{12}\log^2\frac1\delta)^{1/3}$ | correct |
| Lemma 1 (noise), all intervals at once | correct |
| Lemma 2 (bias) | correct |
| Lemma 3 (noise on order) | correct after small repairs (R1) |
| Theorem, upper and lower bound | correct, same constant on both sides |
| "So there is no constant at the rate $n^{-2/3}$" | gap: proved for the local model only. The order of limits is not that of a sample. The order can be repaired (R2) |
| "This is CART with ... a perfect choice of the size. So neither the greedy search nor the pruning is what makes CART fail" | **wrong** (F1) |
| Table of the local model | numbers reproduced. They are for a mesh $\delta/2$, which the note does not say. A finer mesh gives about 10 percent more (F5) |
| Section on samples | stated as not proved, and rightly so |
| **Note 2** | |
| Lemma 4 (noise and its places) | correct. The letter $e$ has two meanings in it (R3) |
| Inequality (4) and $\psi$ | correct |
| Theorem for $\rho>1$, for $\frac12<\rho<1$, for $\rho\le\frac12$ | correct |
| Factor 3 between the two sides of $\Lambda$ | correct as a statement on $\rho\uparrow1$ and $\rho\downarrow1$ after $\delta\to0$ |
| "At $\rho=1$ ... the limit is between 1 and 3" | true but not sharp. At $\lambda=\Lambda$ the limit is 3 (Proposition A) |
| "The factor is exactly 2 in this model, to first order" | correct for the price. It does not make $2\times$ the minimal price a good price (F3) |
| "RMG is the critical price to first order. So it is about the best price there is" | **does not follow** (F2). In the Gaussian local model the same kind of price costs three times the best |
| RMG "cannot reach the rate, but no other choice of the number of bins can either" | heuristic, needs the open theorem for samples (F4) |
| The derivative $\lambda_D$ of the RMG penalty, $\rho$ for AIC and BIC | correct |
| Tables for samples and the five readings | consistent with the output files. The description of the code is not exact (F6) |

Both theorems stand. The errors are in what is concluded from them.

## The main findings

### F1. The conclusion about pruning is wrong

*Place: note 1, last paragraph.*

The oracle of note 1 chooses only the *number* $m$. It must keep all bins of $\pi_m$. The perfect pruning of [the CART note](../notes/cart.md) is stronger. It knows $f$ and the noise, and drops the bad cuts one by one. These are not the same, and the difference is the whole logarithm.

**Claim.** *For every $\eta>0$ there is a price $\lambda$ such that, with probability tending to one ($L\to\infty$, then $\delta\to0$), dropping cuts from $\hat\pi_\lambda$ leaves a partition of cost at most $\eta\Lambda^{2/3}L$.*

*Proof.* Take $\lambda=\rho\Lambda$ with $\frac12<\rho<1$. By the theorem of note 2, $\hat\pi_\lambda$ has bias $(1+o(1))\kappa(2\rho-1)^{2/3}\Lambda^{2/3}L$. Its short bins have total length at most $\sigma m=o(1)L$. Merge each run of short bins into a neighbour if its total length is below 1, and otherwise into bins with lengths between 1 and 2. This changes the bias by a factor $1+o(1)$ and an additive $o(1)L$. Now all bins are longer than $\sigma$. There are $O(L\Lambda^{-1/3})$ of them, so by Lemma 1(1) their noise is at most $Ce\Lambda^{2/3}L+R$. So the cost is at most $(\kappa(2\rho-1)^{2/3}+o(1))\Lambda^{2/3}L$. Let $\rho\downarrow\frac12$. $\square$

So with a perfect search and a perfect pruning the constant $\kappa$ is not a lower bound. The least squares partition at a low price contains the good cuts. What fails is to choose only their number. In simulation ($\delta=2^{-12}$, price $0.4\Lambda$) the partition costs 165 and its best coarsening 0.27. The best price costs 3.0.

*Repair.* Say: "This is a perfect search with a perfect choice of the *number* of bins. Both together still lose the logarithm. A pruning that sees $f$ and may drop single cuts does not." CART is different, since it may only drop cuts from the bottom of its tree. Its theorem has $(\log\log M)^{2/3}$ and stands on its own proof.

### F2. A critical price is not the best price

*Place: note 2, "In short", second point; and the section on RMG, "The first term of the penalty is exactly the critical price".*

The theorem says nothing at $\rho=1$. There the loss can be 1 or 3 times the best. So "critical to first order" cannot give "about the best". The note has a warning further down, but the summary has not. In fact more can be said.

**Proposition A.** *Let $\lambda=\Lambda+x$ with $-o(\Lambda)\le x\le b\log\Lambda$ for a fixed $b<\frac53$. First $L\to\infty$, then $\delta\to0$. The cost of $\hat\pi_\lambda$ per length, divided by $\kappa\Lambda^{2/3}$, tends to 3 in probability. This includes $\lambda=\Lambda$.*

*Proof.*

1. *What (4) gives.* Here $\lambda/\Lambda\to1$. So (4) holds with $\tau\to1$, and equal bins attain the minimum. As in the note, $u\to k_*$ and the normalized bias tends to $\kappa$. All but $o(k)$ runs have $r\in\{0,1\}$, and the others have $o(k)$ bins in total. By equality in Jensen all but $o(k)$ long bins have length between $\frac l2$ and $2l$. By Lemma 1(1) all but $o(k)$ long bins have $\eta_I^2\le o(1)\Lambda$. It remains to show that $r=0$ is rare.
2. *Good cells.* Fix $b<b'<\frac53$ and a small $\zeta>0$ with $\zeta<\frac56-\frac{b'}2$. Let $d=\Lambda^{-2/3-\zeta}$. Divide $[0,L]$ into cells of length $d$. A cell $J$ with right neighbour $J'$ is *good* if (i) $J'$ contains an interval of length in $[\delta,2\delta]$ with $\eta^2\ge\Lambda+b'\log\Lambda$, and (ii) $W$ varies on $J\cup J'$ by at most $\Lambda^{-1/3-\zeta/4}$.
3. *(ii) fails rarely.* The bound is $\Lambda^{\zeta/4}\sqrt d$. So the probability of failure is at most $C\exp(-c\Lambda^{\zeta/2})$.
4. *(i) fails rarely.* Take a block of length $3\delta$ and the $\Lambda^2$ or so intervals in it with left ends and lengths on a mesh $\delta/\Lambda$. Let $w^2=\Lambda+b'\log\Lambda$. Two of the intervals that are $n$ mesh steps apart have correlation at most $1-c\min(n/\Lambda,1)$. So both exceed $w$ with probability at most $C\Pr(\eta>w)e^{-cn}$. By the second moment method one of them exceeds $w$ with probability at least $c\Lambda^2\Pr(\eta>w)\ge c\,\delta\,\Lambda^{3/2-b'/2}$. There are $cd/\delta$ disjoint blocks in $J'$. So (i) fails with probability at most $\exp(-c\Lambda^{5/6-\zeta-b'/2})$. The exponent of $\Lambda$ is positive.
5. *Count.* So all but $L\Lambda^{-10}$ cells are good, with probability tending to one. This is $o(k)$, since $k$ is of order $L\Lambda^{-1/3}$. This holds for all cells at once, so it does not matter that $\hat\pi$ depends on $W$. Cuts between two normal long bins are more than $d$ apart, so there is at most one in a cell.
6. *Improve.* Let $\hat\pi$ have a cut $t$ between two normal long bins, in a good cell. Replace $t$ by the two ends of the interval in (i). The bias changes by at most $Cl^2d=O(\Lambda^{-\zeta})$. The term $2X$ changes by at most $C(l\Lambda^{-1/3-\zeta/4}+d\sqrt{l\Lambda})=o(1)$. The $\eta^2$ of the two long bins change by $o(1)$. So the criterion changes by at most $\lambda-\Lambda-b'\log\Lambda+o(1)\le-(b'-b)\log\Lambda+o(1)<0$. This contradicts that $\hat\pi$ is minimal.

So all but $o(k)$ runs have $r=1$. Hence $m=2k+o(k)$. The formula of the note gives noise $u\to k_*=2\kappa$, and the cost is $3\kappa$. $\square$

*Consequence.* In the local model the analog of the RMG price is $2\log(\text{places per bin})+2$, that is $2\log\frac l\delta+2=\Lambda+\frac23\log\Lambda+O(1)$. Since $\frac23<\frac53$, its loss tends to **three** times the best. So the first order says nothing about the quality of RMG, and the sign of the next order is against it in the Gaussian model.

*What this does not show.*

* It is about $\delta\to0$ in the Gaussian model. In samples with least width $\frac1n$ the shortest bins have a few observations, and the power of $\Lambda$ is another one. So the case of RMG itself stays open, as the note says in its warning.
* It is an asymptotic statement. For sizes of practice the terms of order one win, and RMG is above the critical price. The simulations of the note show this.
* I have no matching upper bound. The density of places suggests that for $b>\frac{11}3$ the limit is 1. I have not proved it.

*Repair.* In the summary, replace "So it is about the best price there is" by "To first order it is the critical price. This does not decide between a factor 1 and a factor 3. In simulations up to $n=10^5$ it is a good price." At the place "At $\rho=1$", replace the text by Proposition A, once it has been refereed.

### F3. Twice the minimal price

*Place: note 2, "Twice the minimal price".*

The two halves are correct. The number of bins, in units of $L\Lambda^{-1/3}$, is $2(6(2\rho-1))^{-1/3}$ for $\frac12<\rho<1$ and tends to infinity as $\rho\downarrow\frac12$. For $\rho<\frac12$ it is unbounded, since the note shows $N\ge V$ and Lemma 1 bounds $N$ by $(1+e)\Lambda m+R$. The infimum of the limit loss is at $\rho\downarrow1$. So the ratio is 2.

Two things should be added.

* The advice "take twice the minimal price" does not work here. The loss jumps at that point, from 3 to 1. By Proposition A the price $2\cdot\frac\Lambda2=\Lambda$ is on the bad side. The best price is higher by a term that is at least $(\frac53-o(1))\log\Lambda$.
* The number of bins does not jump at $\frac\Lambda2$. It goes to infinity on both sides of it. In simulation at $\rho=0.4$ there are 7.5, 21 and 50 bins per unit of length for $\delta=2^{-8},2^{-12},2^{-16}$, far from $\frac1\delta$. So "explodes" is right only in the units of the theorem.

### F4. Statements on samples that are written as facts

* Note 1, "The answer": "So there is no constant at the rate $n^{-2/3}$". This is a statement on samples. Note 1 lists it as open further down. Write "This suggests".
* Note 2, "In short", third point. "If this heuristic is right" stands only in the first half. "No other choice of the number of bins can either" needs the theorem for samples too, and with bins of one observation. The last sentence, "The factor $(\log n)^{2/3}$ belongs to the family of all partitions with their best fit, not to the penalty", has no hedge at all.
* That sentence also needs the words "with only their number chosen", because of F1.
* The constant $\frac13$ is a formal limit $\beta\to1$ of a conjecture for fixed $\beta<1$. At $\beta=1$ the counts are not Gaussian, and note 2 itself says that squared errors are then larger. "Exactly $\frac13$" is too strong.

### F5. The table of the local model depends on the mesh

*Place: note 1, "How far away is the limit?".* The program uses a mesh $\delta/2$. The model of the theorem has cuts everywhere. My own program gives the same numbers with that mesh, and larger ones with a mesh $\delta/16$:

| $\delta$ | note | mine, mesh $\delta/2$ | mine, mesh $\delta/16$ | best price, mesh $\delta/2$ | best price, mesh $\delta/16$ |
|:--|--:|--:|--:|--:|--:|
| 1/4 | 1.76 | 1.75 | 1.99 | 6 | 8 |
| 1/16 | 2.10 | 2.05 | 2.31 | 9 to 11 | 13 |
| 1/64 | 2.21 | 2.27 | 2.44 | 12 | 16 or more |

The first order of the theorem is the same for all these meshes. But the place of the jump is not, as the proof of Proposition A shows: the many overlapping short intervals add up to $4\log\Lambda$ to the critical price. (On a mesh $\delta$ the exponent $\frac32$ in step 4 becomes $-\frac12$. Then the same argument gives only $b<-\frac73$.) So Proposition A is for the model of the notes, where cuts can be anywhere, and not for a coarse mesh. Say in the note which mesh was used.

The table is also not the oracle of the theorem. It has one price for all paths. The note says this correctly ("with a price $\lambda$ for each bin").

### F6. The programs do not do exactly what the notes say

* `samples.cpp`: "The exact least squares partition for every $m$" is exact on a grid of cuts with spacing $n^{-1/3}/16$ or $n^{-1/3}/8$ (and $n^{-1/3}/32$ for $n=1000$), and only for $m\le2n^{1/3}$. The cap looks harmless, since the oracle takes $m\approx0.3\,n^{1/3}$ for the small widths. For the width 0.125 at $n=10^5$ and $10^6$ the least width is a single grid cell.
* `penalty.cpp`: the row "RMG" is the best of 16 prices for the RMG criterion, not the maximum over all partitions. The check against the R package uses another branch of the code with a fine grid of prices. So "24 of 24" does not test the row in the table. I tested it. With 370 prices in place of 16 the mean loss for the smooth density at $n=10^3$ is 2.168 against 2.168, from 150 samples. So the effect is negligible there. I have no result for larger $n$.
* The standard errors in `samples.txt` and `local.csv` divide by the number of samples and not by one less. With 3 samples they are too small by the factor $0.82$. The entry with 0.002 in `samples.txt` is no error estimate, and it is outside of the stated range "0.03 to 0.09".

## Repairs of the proofs

**R1. Lemma 3.** Three small points.

* $r$ equal bins have $r-1$ inner cuts, so $j=r$ always needs one extra cut. "For the few that are missing cut a bin anywhere" covers it.
* In the case $k_*\le\mu\le2k_*$ the number $j=m-r$ can be $r+1$ or $r+2$, because of the integer part. Cut one or two bins more. Nothing changes.
* Note 2 uses the lemma for $r=uL\Lambda^{-1/3}$ with other values of $u$, already for $\frac12<\rho<1$. It says so only later. State the lemma for every fixed $u$, with bias $\frac1{12u^2}$.

**R2. Order of limits.** The theorem takes $L\to\infty$ for fixed $\delta$. In a sample $L$ is of order $n^{1/3}$ and $\delta$ of order $n^{1/3-\beta}$, so both move together. The proofs give this too. In Lemma 1 all bad sums have mean at most $C\Lambda^CL\delta^{c}$. Markov's inequality bounds them by $o(1)L$ with probability tending to one as $\delta\to0$, for every $L$. No independence is needed. The same works for the bad cells in Lemma 4, with mean $L\delta^2$. Lemma 3 needs only that the number of cuts $L\Lambda^{-1/3}$ tends to infinity. So both theorems hold for $\delta\to0$ and $L\Lambda^{-1/3}\to\infty$ in any way. I suggest to state them like this.

**R3. Lemma 4.** The letter $e$ is the small parameter in $E\exp(\frac{1-e}2\tilde\eta^2)=e^{-1/2}$ and in $\delta^e$. It is Euler's number in $e^{-h}$, $e^{-L}$ and $e^{\Lambda U/2}$. Read like this the proof is correct. Use another letter for one of them. At the end the exponent is $\frac12[\cdot]-L\le L$, so the bracket is at most $4L$, and $C=4$ works up to the bad cells.

**R4. Smaller points.** In Lemma 1 extend $W$ beyond $[0,L]$, so that all cells have the same law. In "In words" of note 1, "one more bin can always gain $\Lambda$" is true only up to $2k_*$ (normalized). After that two more bins gain $\Lambda$ together, as note 2 explains.

## What I checked, step by step

**Identity (1).** $S(I)=|I|\mathrm{mid}_I+W(I)$ gives $\frac{S(I)^2}{|I|}=|I|\mathrm{mid}_I^2+2\,\mathrm{mid}_IW(I)+\eta_I^2$. With $\int_Ix^2=|I|\mathrm{mid}_I^2+\frac{|I|^3}{12}$ and $\sum\mathrm{mid}_IW(I)=\int x\,dW-X$ this is (1). The true cost is $B+N$.

**Lemma 1.** At most one bin of a partition has its left end in a cell of length $h$ and length at least $h$. So the supremum over partitions is inside the sum over cells, and no exchange is needed. The law of $M_Q$ is free of $h$ by scaling, also for $\xi$. Borell's inequality gives (2). The shift by $\mu$ costs a factor $e^{\mu\sqrt c}$, which $\delta^{e/2}$ absorbs. The sum over scales is geometric. For the independence: terms of one scale depend only within three neighbouring cells, and the standard deviations sum to $C\sqrt{L/\delta}=o(L)$ for fixed $\delta$. The three cases of part 2 are right. For short bins I used $\sqrt{2\Lambda+y}\le\sqrt{2\Lambda}+\sqrt y$ and $2\sqrt{y\,|I|^3/12}\le y+\sigma^2|I|$.

**Upper bound.** A minimizer of $A+c\,\#\pi$ also minimizes $A$ for its own number of bins. All three terms on the left are positive. $\min_l(\frac{l^2}{12}+\frac cl)=\frac{(6c)^{2/3}}4$, of which $\frac{(6c)^{2/3}}{12}$ is bias. Order: $\varepsilon$ fixed, $e\to0$ and $\delta\to0$, then $\varepsilon\to0$. No circle.

**Lower bound.** The four ranges of $m$ cover all $m$. The events of Lemma 1 and Lemma 3 do not depend on $m$, so the bound is uniform. In the second range $b-\nu\le\kappa-(\mu-k_*)$ and $\nu\le\mu-u$ give $\frac1{12u^2}+u\le g(k_*)+o(1)$. This forces $u\to k_*$, and $b\ge\kappa$. In the third, a refinement cannot fit worse, and every number up to $\frac L{2\delta}$ can be reached. In the last, the $m$ equal bins are allowed since $m\le\frac L\delta$. The constant is the same as in the upper bound.

**Lemma 4.** The number of places after rounding is $C\Lambda^4h_i/p_i$. I checked the four cases of $h_i,h_{i+1}$ below and above 1. In each case $h_i/p_i\le\max(1,h_i)\delta^{-(\theta_{i+1}-\theta_i)_+}$, because $\theta$ is defined with the dyadic $h$. The first upward step is counted in $U$ but not needed. For a fixed rounded partition the $\tilde\eta_I$ are independent, since its cuts are not random. The sum over all partitions replaces a maximal inequality.

**Inequality (4).** In a run of $r$ bins the upward steps form at most $\lceil\frac r2\rceil$ blocks, each of total height at most 1. A step into a long bin has height at most $e$. The bound on $m$ follows from $\lambda k+\sum\psi(r_i)\ge(\lambda-\frac\Lambda2)m-\frac\Lambda2$.

**The three cases.** For $\rho\ne1$ and $\rho>\frac12$ every run with a wrong $r$ costs at least $c_\rho\Lambda\max(r,1)$, so such runs are rare and have few bins. The noise from $N=B+\lambda m-(A+\lambda m)+2X$ is $0$ for $\rho>1$ and $u=(6\tau)^{-1/3}=2\kappa\tau^{-1/3}$ for $\rho<1$. The sum $\tau^{2/3}+2\tau^{-1/3}$ is 3 at $\tau=1$ and $3.15$ at $\tau=\frac12$. For $\rho<\frac12$ and $\rho=\frac12$ the contradictions are right.

**RMG.** $\frac{d}{dD}$ of the penalty is $\log\frac nD+1+\frac52\frac{(\log D)^{3/2}}D$ to leading order. Twice this is $\lambda_D$. With $\delta=n^{-2/3}$, $\Lambda=\frac43\log n$, so BIC has $\rho=\frac34$. The factor $\frac{\log n}{(\log\log n)^2}$ in the warning is right for a Poisson count with mean one.

**Readings of the table in note 2.** I compared the rows of the table and all five readings with `penalty.csv`. The numbers agree. The largest loss from the greedy search is 6.0 percent.

## Computations

**Program.** I wrote a new exact solver for $\min_\pi(A(\pi)+\lambda\,\#\pi)$ on a mesh. It does not use the code of the notes. It keeps, for each level of the fit, the best last cut, and prunes the others (functional pruning). A cut enters only once it is $\delta$ away, so the least width is exact. The time is linear in the number of mesh points, times about 20. A path of length 32 with $\delta=2^{-20}$ takes less than half a minute for one price. In ten runs with $\delta=\frac1{64}$ and $\frac18$ its minimum agreed with plain dynamic programming to $10^{-9}$. File: [referee.cpp](../sim/lscount/referee.cpp), [output](../sim/lscount/referee.txt).

**Test of the theorem of note 2.** Mesh $\delta$. The entries are simulated cost over the first order $\kappa\Lambda^{2/3}\,(\cdot)$ of the theorem. Total lengths are 4096, 1024, 768 and 192.

| $\delta$ | $\kappa\Lambda^{2/3}$ | $\rho=0.75$ | $\rho=1.5$ | cuts with one noise bin, $\rho=0.75$ | bias over theory, $\rho=0.75$ | noise over theory, $\rho=0.75$ |
|:--|--:|--:|--:|--:|--:|--:|
| $2^{-8}$ | 1.37 | 1.33 | 1.45 | 51% | 1.28 | 1.34 |
| $2^{-12}$ | 1.79 | 1.20 | 1.30 | 78% | 1.25 | 1.19 |
| $2^{-16}$ | 2.17 | 1.18 | 1.30 | 96% | 1.15 | 1.19 |
| $2^{-20}$ | 2.52 | 1.04 | 1.12 | 97% | 1.22 | 1.00 |

This fits the theorem. The ratios come down slowly, and "every real cut gets one noise bin and no more" is clearly visible. The errors are about 0.01 to 0.05 for the first three rows. The last row has six paths of length 32 and is rough.

**The jump.** Mean cost at $\delta=2^{-16}$, mesh $\delta$: 85 at $\rho=0.5$, 8.1 at 0.75, 5.3 at 0.9, 3.7 at 1, 3.3 at 1.1, 3.1 at 1.25 and 3.7 at 1.5. So at this $\delta$ the jump by 3 is still a smooth slope, spread over several units of the price. "At once" is a statement on the limit only.

**The critical price.** Price at which half of the cuts between long bins have no short bin, minus $\Lambda$. One path for each row, but two for the last row with the fine mesh. "Least cost" is over the prices that I tried:

| $\delta$ | mesh $\delta$ | mesh $\delta/16$ | cost at $\lambda=\Lambda$ over the least cost, mesh $\delta/16$ |
|:--|--:|--:|--:|
| $2^{-5}$ | $-1.8$ | $+1.0$ | 2.8 |
| $2^{-7}$ | $-2.3$ | $+0.8$ | 2.2 |
| $2^{-10}$ | $-2.1$ | $+1.1$ | 2.0 |
| $2^{-13}$ | $-2.2$ | $+1.6$ | 2.0 |
| $2^{-16}$ | $-2.8$ | $+0.5$ | 1.8 |

With the fine mesh more than half of the cuts have a noise bin at $\lambda=\Lambda$, for all five $\delta$. This has the sign of Proposition A. The growth like $\frac53\log\Lambda$ is not visible: over this range it would be 1.9, and the last row has only a dozen cuts. So these numbers do not confirm the proposition, and they do not contradict it. It rests on its proof.

**Perfect pruning (F1).** For the least squares partition at price $\rho\Lambda$, the cost and the least cost of a partition that uses only its cuts. Mesh $\delta$.

| $\delta$ | $\rho=0.4$ | $\rho=0.5$ | $\rho=0.75$ | best price |
|:--|--:|--:|--:|--:|
| $2^{-8}$ | 42.9, pruned 0.34 | 21.8, pruned 0.51 | 5.7, pruned 1.41 | 2.5 |
| $2^{-12}$ | 165, pruned 0.27 | 48.7, pruned 0.45 | 6.8, pruned 1.66 | 3.0 |
| $2^{-16}$ | 498, pruned 0.25 | 84, pruned 0.39 | 8.1, pruned 1.79 | 3.1 |

For the low prices the pruned cost *falls* as $\delta\to0$, while the cost with the best number of bins grows. The best partition of all has 0.220.

## Not checked

* The papers that the notes quote, and the statement that the constant and the factor 3 are new.
* The comparison with the R package. I did not run it.
* The runs for $n\ge10^4$. I reran `penalty.cpp` and `samples.cpp` only for $n=10^3$, with other seeds. They agree with the files within the errors.
