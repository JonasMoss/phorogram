# Referee report on split-patterns.md

*The original report through section 2 was written by an AI agent
(Claude). The [reviews of Theorem 10](#independent-reviews-of-theorem-10)
appear below. No human has checked these reports.*

Read: [split-patterns.md](../notes/split-patterns.md) in full, [recursive-phase.md](../notes/recursive-phase.md) sections 1 to 5, [split-constants.md](../notes/split-constants.md) sections 1 to 3, [split-rate.md](../notes/split-rate.md) sections 1 and 2, the result and proof in [split-strict.md](../notes/split-strict.md), and [patterns.py](../sim/splitconst/patterns.py) with its output. Theorem 1 of split-rate.md was taken as given, since it is in Lean for arbitrary countable families of partitions (`counting_bound`).

**Verdict.** Theorem 1, Corollaries 2 to 4, Theorem 5 and Proposition 8 are correct, and I found no gap in their proofs. The table is reproduced by independent programs. One statement is false and occurs twice: that trees of $(\frac14,\frac12,\frac14)$ are halving trees. The first occurrence supports a true conclusion with a wrong reason. The second, in section 5, gives a false conclusion: adding this pattern to halving does change the profile, by about 16 percent. Besides this, the open question about thirds has a short answer by hand (point 2), and a few phrases are too strong.

## 1. Findings, by severity

**1. (Serious, false statement.) $(\frac14,\frac12,\frac14)$ is not made by halving.** *Locations:* section 4, the paragraph after the first table ("For $(\frac14,\frac12,\frac14)$ and four equal pieces this is a theorem at every phase, since their trees are halving trees"), and section 5, first item ("adding $(\frac14,\frac12,\frac14)$ to halving changes nothing, since halving makes the same partition").

The pattern has its knots at $\frac14$ and $\frac34$ and none at $\frac12$. Every halving tree with at least one cut has a knot at $\frac12$. So no halving tree makes this partition.

*The conclusion in section 5 is false, at every phase.* Let $h_0>0$, let $Q$ be a node of length $h_0$ in the halving tree on $[0,2^jh_0]$, and let $\Delta(Q)\ge0$ be the optimal cost on $Q$ for halving minus that for the menu with both patterns.

* $\Delta(Q)$ depends only on the bridge of $W$ in $Q$. On $[0,h_0]$ with $W(\frac{h_0}4),W(\frac{3h_0}4),W(h_0)$ close to 0 and $W(\frac{h_0}2)=w$, the new pattern costs about $\frac{h_0^3}{12}\cdot\frac5{32}$. The whole cell costs about $\frac{h_0^3}{12}$, and a halving tree with a cut costs at least about $\frac{4w^2}{h_0}$. So $\Delta(Q)>0$ with positive probability, and $\mathbb E\Delta(Q)>0$.
* An ancestor of $Q$ of length $a=2^ih_0$ is cut in the optimal halving tree if its own $\chi^2_1$ variable is below $\frac{a^3}{16}$. These variables are independent of one another and of the bridge in $Q$. So $Q$ is a node of the optimal tree with conditional probability at least $c=\prod_{i\ge1}\mathbb P(\chi^2_1<\frac{8^ih_0^3}{16})>0$, given the bridge in $Q$.
* Replace the subtree at each such $Q$ by the better one. The mean cost falls by at least $2^jc\,\mathbb E\Delta(Q)$. Divide by $2^jh_0$ and let $j\to\infty$. The new profile at $\log h_0$ is below the old one by at least $\frac c{h_0}\mathbb E\Delta(Q)>0$.

*Size.* A simulation of both menus on the same 8000 Brownian paths of length 41 and of length 58 (mesh 0.16 and 0.23, and 0.08 as a check) gives a cost of 0.720 and 0.725 for halving, and 0.607 and 0.609 for the two patterns together. The difference is $0.113(1)$ and $0.116(1)$.

*Repair of section 4.* The inequality $P_{(1/4,1/2,1/4)}\ge P_{(1/2,1/2)}$ is true at every phase, but it needs Proposition 8: the profile depends only on the multiset of pieces, so $P_{(1/4,1/2,1/4)}=P_{(1/2,1/4,1/4)}$, and the trees of $(\frac12,\frac14,\frac14)$ are halving trees. For four equal pieces the given reason is right.

*Repair of section 5.* Use $(\frac12,\frac14,\frac14)$ or $(\frac14,\frac14,\frac14,\frac14)$ as the example. The conjecture after it is then consistent with the example. The pattern $(\frac14,\frac12,\frac14)$ is a case where the new pattern helps, and it shows that order matters as soon as the menu has two patterns, unlike in Proposition 8. That is worth a sentence.

**2. (Missed result.) Thirds can be settled by hand, so Theorem 5 holds for every $k\ge3$.** *Locations:* Theorem 5 and section 5, second item ("For thirds the numbers leave no doubt, but there is no certified bound").

For $k=3$ the $\chi^2_2$ variable $E$ is exponential with mean 2, and a cut of $[0,h]$ saves the bias $t=\frac{2h^3}{27}$. Let $\psi(a)=\mathbb E(a-E)^+=a-2(1-e^{-a/2})$.

* *Upper bound at $h=6$.* Here $t=16$ and the children have $t'=\frac{16}{27}$. From $G\ge t-E+\sum G_i$ and $\mathbb EG_i\ge\psi(t')\ge0.0797$,
$$P(\log6)\le g(\log6)\le\frac{18+1-14-3\cdot0.0797}6<0.7935 .$$
* *Lower bound at $h=54^{1/3}$.* Here $t=4$ and $t'=\frac4{27}$. From $\mathbb EG\le\psi(t)+3\,\mathbb EG_i$ and $\mathbb EG_i\le\psi(t')+3\cdot\frac1{12}\cdot\frac2{27}$, where the last term is the whole bias of the grandchildren, $\mathbb EG\le2.2707+3(0.00536+0.01852)<2.3424$. So $g(\log h)\ge\frac{4.5+1-2.3424}{3.7798}>0.8353$. As in (3) of split-constants.md, $g(\log3h)=g(\log h)-\frac{D(3h)}{3h}$ with $0\le D(3h)\le\mathbb E(E-27t)^+=2e^{-54}$, and the later terms are smaller still. So $P(\frac13\log54)>0.835$.

Hence $P$ is not constant for thirds, $\max P-\min P>0.041$, and with Corollary 3 the risk has no limit for linear densities that are not uniform. My numerical values at the two points are 0.7933 and 0.8507. The method of Theorem 5 alone does not reach $k=3$: the best value of $\frac1h\mathbb E\min(\frac{h^3}{12},\chi^2_3)$ is 0.667.

With halving in Lean, the profile is then not constant for every number $k\ge2$ of equal pieces.

**3. (Moderate, overstated.) The comparison with a regular histogram.** *Location:* section 4, last sentence ("At the best phase it is no worse than a regular histogram with the same local bin width everywhere").

The proof compares with $g(\log h)\le(\frac34)^{2/3}$ in the homogeneous model. For a general $f$ the phase $\frac13\log n+\frac13\log\frac{f'^2}f$ changes with $x$, so there is no $n$ at which all of $[0,1]$ is at the best phase. "The same local bin width everywhere" is also unclear: $(\frac34)^{2/3}(f|f'|)^{2/3}$ is the price of cells whose width adapts to $f$, which is not a regular histogram.

*Repair.* "Where the phase is best, the local cost is at most $(\frac34)^{2/3}(f|f'|)^{2/3}$, the cost of equal cells of the locally best width. If $f'^2/f$ is constant this happens on all of $[0,1]$ for the same $n$." For such $f$ the comparison with a truly regular histogram also holds, since its best leading risk is $(\frac34)^{2/3}\bigl(\int f'^2\bigr)^{1/3}\ge(\frac34)^{2/3}\int(f|f'|)^{2/3}$ by Hölder.

**4. (Minor.) The grid of 24 phases is coarse for ten pieces.** *Location:* section 4, second table and the sentence below it. With 192 phases I get $\min P=0.8255$ and $\max P=1.7919$, against 0.8270 and 1.7849 in the table. The minimum equals the bound $(\frac34)^{2/3}=0.82548$ of Theorem 5 to four digits. The swing is 36.9 percent, and 35.4 percent for $f=\frac12+x$, so the rounded percentages stand. "A little lower" and "a little higher" is right in direction. *Repair:* use more phases, or give three digits for this row.

**5. (Minor.) Section 5, menus without (0).** "The upper bound in (1) follows from finite submenus" presupposes a profile $P_{\mathcal S}$, but Proposition 6 uses (0) for its window. What follows directly is $\limsup\bigl(n^{2/3}L_n^*-\int(f|f'|)^{2/3}P_{\mathcal S'}(\cdot)\,dx\bigr)\le0$ for each finite $\mathcal S'\subset\mathcal S$. *Repair:* say that the upper bound holds with $P_{\mathcal S'}$ for each finite submenu, and that the existence of a profile is part of the question.

**6. (Presentation.)**

* The letter $h$ is a length in section 2, the generator of $H$ in Proposition 6, and a shift in $L^2$ in the concentration step. $\Lambda$ is a limsup in Proposition 6 and a width in (6). The steps are right, but a reader has to check which one is meant.
* Section 2 speaks of the Lipschitz constant of $\log g$. This needs $g>0$. It is simpler to say $g(y)\le e^{2|x-y|}g(x)$, which is what is used.
* Lemma 7, bias: $T$ and its image live on different intervals $I$ and $I'$. One should say that $f$ and the step functions are extended by zero. The strips $I\triangle I'$ have measure at most $2\xi$ and are covered by the same bound.
* Table of phases: "lengths" in `patterns.txt` are representatives of a phase, not points where $g=P$. For $(\frac14,\frac12,\frac14)$ I get $g(\log5.339)=0.859(3)$, while $P$ there is 0.851, because $g$ approaches $P$ only like $2^{-j}$ for this pattern. The program uses the right formula.

## 2. What I verified, and how

**Proposition 6.** Correct, also for infinite menus. All delays lie in $[\log\frac1{1-\eta},\log\frac1\eta]$, so a bound on a window of length $\log\frac1\eta$ propagates. In a drop the weight of the low piece is at least $\eta$, and the other arguments stay late. The element $s\in H$ is a finite combination of delays also if the menu is infinite, so only finitely many drops are used. The staircase in the discrete case satisfies (2) because the delays are multiples of $h$.

**From samples to white noise.** The pruned tree has cells of length at least $\eta\rho/m$, the noise does not grow by Cauchy-Schwarz, and the bias grows by at most $\rho^2\|u'\|^2/\pi^2$. I rederived the coupling bound $2\sqrt m\,e_n/\delta+|Z|\|f\|/\sqrt m$ (at most $m/\delta$ cells, each with $1/|J|\le m/\delta$) and the Lipschitz constant $M/\sqrt m$ in (3) from Bessel's inequality. None of the steps depends on the number of trees.

**(5) and (6).** The constant 48 and the factor 2 for the dyadic scales are right. Pruning first and cutting second leaves all cells in $[\eta\rho/m,\Lambda/m]$, and $m\ge\Lambda/(\eta\gamma)$ ensures that no block is too short. The constant depends on $\eta$ only, so (6) is uniform over the layouts.

**Homogeneous blocks.** The scaling gives $h^3=m^3\ell^3a^2/v^2$ and the mean $\ell(|a|v^2)^{2/3}g(\log h)$. $\log\ell\in H$ removes $\ell$ from the phase. For $a=0$ the mean is exactly $v^2/m$, for $v=0$ it is 0, and for $0<h<X$ one cell bounds it by $(X^3/12+1)v^2/m$. At most $1/(\eta\gamma)$ blocks and bounded $v$ give a uniform $O(1/m)$. For $h\ge X$ the bound is weighted AM-GM.

**(7), (8) and the order of limits.** Correct. The inner limit in $m$ is taken for fixed $\gamma,\rho,\Lambda$, and the left side of (8) does not contain $\rho$ and $\Lambda$, so they can go to their limits last.

**Lemma 7 and steps 1 to 3.** With $\xi=m^{-6}$ the terms are of order $\omega\sqrt m\approx m^{-5/2}$ up to a logarithm (and at most $m^{-3/2}$ with the bound in the note), $\xi m^{3/2}=m^{-9/2}$, and $m(m\xi)^{1/2}=m^{-3/2}$ for the bias. The union bound has $m^{12}$ terms against $e^{-cm}$. The widths $\delta$, $\frac{3\delta}4$, $\frac\delta2$ are used in the right direction. Step 1 costs $O_{\rm P}(1/m)$ for fixed $\gamma$. Step 3 uses that the number of blocks is bounded for fixed $\gamma$. The passage to the mean is valid since $V\ge0$ and the integral is bounded.

**From (4) to almost sure and $L^1$.** Correct. For fixed $\rho$ the exceptional probabilities of the coupling, of $|Z|/\sqrt m$ and of (3) are summable in $n$ (the last two like $e^{-cn^{1/3}}$). Only marginal laws enter. Then $\rho\to0$ along a sequence.

**Corollary 2.** Correct, including the step $u\mid b^a$, which needs all $a_i\ge1$. **Corollary 3.** Correct. The cited proof uses boundedness, continuity and any period, and it covers $\alpha=0$ and $c<0$. **Corollary 4.** Correct. The plane trees with $N+1$ leaves and no single child are counted by the little Schröder numbers $1,3,11,45,\dots$ with growth rate $3+2\sqrt2<6$, and they are below $6^N$ for $N\le37$ by direct computation and for all $N$ by the growth rate. The label of a node fixes its number of children, so there are at most $q$ labels at each node, for any number of pieces. The counting bound is stated for arbitrary families, and each value of $P$ is a limit of $g$ along lengths that tend to infinity.

**Theorem 5.** Both bounds are right. I checked the share $\frac{h^3}{12}$ of the bias, the law $\chi^2_k$ (not $\chi^2_{k-1}$, since the increment of $Q$ itself is included), the values 0.8733 for $k=5$ and $4-10e^{-3}$, 0.8418 for $k=4$, and that $\frac{k-\sqrt{k/2}}{(12k)^{1/3}}$ increases in $k$. So the claim holds for every $k\ge4$, and the ratio tends to infinity. The exponents in the last paragraph of section 4 are right.

**Proposition 8 and tables.** I did not use `patterns.py`. I wrote (a) a recursion for the law of the gain with outward rounding, which gives lower and upper values, (b) a recursion with mean-preserving rounding, with the $\chi^2_{k-1}$ law from closed formulas, and (c) a simulation of the tree optimum with the actual cost, which does not use Proposition 8.

| Pieces | Quantity | Note | Mine (b) |
|---|---|--:|--:|
| $\frac12,\frac12$ | min, max, mean | 0.7197, 0.7238, 0.7217 | 0.7197, 0.7238, 0.7217 |
| $\frac13,\frac13,\frac13$ | min, max, mean | 0.7931, 0.8517, 0.8221 | 0.7931, 0.8519, 0.8221 |
| 10 equal | min, max, mean | 0.8270, 1.7849, 1.1975 | 0.8255, 1.7919, 1.1975 |
| 0.4, 0.6 | constant | 0.7358 | 0.7358 |
| 0.3, 0.4, 0.3 | constant | 0.8274 | 0.8274 |
| 0.2, 0.3, 0.5 | constant | 0.8618 | 0.8618 |
| 0.1, 0.8, 0.1 | constant | 1.1786 | 1.1786 |

With (a): four equal pieces 0.8169, 0.9879 and mean 0.8968, five equal pieces 0.8231, 1.1286 and mean 0.9591, $(\frac14,\frac12,\frac14)$ 0.8503, 0.8587 and mean 0.8546. The swing for $f=\frac12+x$ is 3.06, 8.6, 14.5 and 35.4 percent for 3, 4, 5 and 10 equal pieces, against 3.0, 8.6, 14 and 35 in the note. The simulation (c) with 20,000 paths gives $0.791(3)$ and $0.852(2)$ for thirds near the two extreme phases, $0.831(5)$ and $1.789(4)$ for ten pieces, and $0.821(6)$ and $1.130(4)$ for five. All agree.

**Not checked.** The proof of the counting bound, the KMT theorem, and the value $C\approx0.2197$.

## Independent reviews of Theorem 10

**Paper.** Two AI referees independently checked [section 7](../notes/split-patterns.md#7-which-additions-lower-the-profile)
at [ec57989b](https://github.com/JonasMoss/phorogram/blob/ec57989b99a9cdea15db1c6965c12d056e51d190/oracle/notes/split-patterns.md#7-which-additions-lower-the-profile).
Neither had helped develop or review this argument. Each checked both
directions and accepted the theorem as stated, including infinite
menus satisfying (0). Neither found a missing hypothesis or an error
that changes the conclusion. This is a summary of their reports.
No human has read this.

**Equality.** The first referee concentrated on three possible failures.

* The root intervals can differ between approximations. Ratios of
  interior cell lengths cancel the root length. Comparing one cell
  with an unchanged reference before and after a split identifies
  the required periods even if the approximating roots are unrelated.
* Several cuts can approach one mark. In a retained block, a branch
  with $N$ cuts would already force $N+2$ endpoints at separation at
  least $\eta^{N+1}\gamma$. If the target has $N$ knots this rules out
  unbounded depth. No such conclusion is needed for the two discarded
  ends.
* The blocks are chosen after observing the path. The grid maximum
  and the Brownian modulus in Lemma 7 bound the error simultaneously
  on all intervals of the required length. The two transports relax
  the width parameter from $\delta$ to $3\delta/4$ to $\delta/2$.
  The density argument for countable menus applies to the unrestricted
  infima before adding these constraints. It would not by itself
  justify approximation subject to an exact width cutoff.

**Strict gain.** The second referee concentrated on the path comparison.

* A cluster near an occupied mark cannot erase the distinct cell
  spans between successive occupied neighborhoods. Pruning the
  earlier splits outside $S$ preserves every cut in the current
  window. In the long terminal case even $1-d$ exceeds $\beta s^3+5d$.
* Round the window endpoints inwards. This keeps the shift zero at
  both actual endpoints and off the window, including on arbitrarily
  short neighboring cells. The finite list permits a union bound over
  deterministic shifts even when the successful shift depends on the
  base path.
* The outward increment processes are independent under the original
  law. Conditioning on $W(c)$ would turn the left side into a bridge.
  The lower bound on the event probability is uniform in the exterior
  rules. Each activation has a nonnegative saving and the expectations
  telescope without independence across blocks.

**Follow-up.** Both referees checked the revised argument, including
the width relaxation and the explicit positive margin. The formula for
the grid maximum specifies the minimum interval length suggested in
the second reading. The reviews concern the Brownian profile criterion.
The algorithm in section 8 was outside their scope. The [entry](../notes/split-patterns.md#7-which-additions-lower-the-profile)
records which parts of Theorem 10 have since been checked in Lean.
