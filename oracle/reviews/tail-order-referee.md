# Referee report on the tail order criterion

Report on [tail-order-criterion.md](../notes/tail-order-criterion.md), read against the [draft](../note/count-growth.tex), [compact-h1-counts.md](../notes/compact-h1-counts.md),
[count-almost-sure.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/count-almost-sure.md) and [general-densities.md](../notes/general-densities.md) ([G]). Notation as in the note.

## Verdict

**Correct.** I rederived every step and found no fatal error and no gap. Statement (1) holds in expectation and almost surely, and with it the if-and-only-if condition $\sup_s s^{1/3}B(s)<\infty$.
All issues are minor. The main one is that section 5 states its constants in two different orders, of which only the second works.

| Part | Verdict |
|---|---|
| 1. Statement, link between (1) and $s^{1/3}B(s)$ | Correct |
| 2. Leaf-sum identity, upper bound, truncation at $\Lambda$ | Correct (issue 2) |
| 3. Selection of bad cells | Correct (issue 3) |
| 4. Anchor knots | Correct |
| 5. Local event, comparison, crossings | Correct with the constants of the refinement paragraph (issue 1) |
| 6. Summation | Correct |
| 7. Integral test, staircase, Cantor example | Correct (issue 4) |

It answers the target in part E of [theorems.md](../notes/theorems.md) for densities with *strictly* monotone tails in $H^1$. Unimodal densities with flat stretches in the tail stay open for the lower bound.

## The delicate points

**Leaf sum.** Internal nodes are exactly the bad ones, since $b_J$ is monotone in $J$. A split replaces $\sqrt\lambda$ by $2\sqrt{\lambda/2}$. So
$$
\sum_{\rm leaves}\sqrt\lambda=\sqrt{nh_0}+(\sqrt2-1)\sum_{\rm bad}\sqrt\lambda ,\qquad \sum_{\rm bad}\sqrt\lambda=\sqrt n\,B(n^{-1/2}).
$$
The tree is finite because bad nodes have $\lambda>1$. This includes the branch at the infinite endpoint.

**Cells that are not bad.** For $\lambda>4$: $\sup f/\inf f\le e^{1/\sqrt\lambda}\le e^{1/2}$, so $V/a\le e^{1/\sqrt\lambda}-1\le1.3/\sqrt\lambda$ and $nwV^2/a=\lambda(V/a)^2\le1.7$. The compact argument needs only a bounded value here and $f\ge ca$.
Leaves with $\lambda\le4$ contribute at most $\lambda\le2\sqrt\lambda$ in mean. The almost sure version is that of count-almost-sure.md, word for word.

**Lost fractions.** Three counts, all right:

* *Neighbours.* Among the bad indices $i_1<i_2<\dots$ of a group of $K$, every $i_r$ with $r\ge5$ has $i_1$ at distance between 4 and $K-1$. So at most 4 fail on each side. Eight cells weigh $8/\sqrt K$ of the ancestor, and ancestors of one level are distinct. Loss at most $8W_*/\sqrt K$.
* *Quiet descendants.* $2^L$ bad descendants weigh $2^{L/2}$ times the parent. Loss at most $2^{-L/2}W_*$.
* *Ends and top levels.* Geometric, $O_K(\sqrt n)$.

$K=1024$, $L=5$ gives $0.25+0.18<1/2$. The two losses are fractions of the same $W_*$, so they add. Neighbours need only be bad, not selected, so discarding cells does not undo the choice.
$K$ and $L$ do not depend on $\Lambda$, so there is no circularity with the truncation.

**Cut at the midpoint of a bad neighbour.** Put $\delta=1/(2\sqrt\lambda)$. One half of the neighbour has log drop at least $\delta$. On the side with the drop at least half of the bin portion lies beyond it, because the portion has $t$-length at least one and the half cell has $1/2$.
With mean density equal to the reciprocal of the average of $1/g$,
$$
\frac{\mu_l-\mu_r}{\mu_l+\mu_r}\ \ge\ \min\Bigl(\frac{1-e^{-\delta}}{3+e^{-\delta}},\ \frac{e^\delta-1}{e^\delta+3}\Bigr)\ \ge\ \frac1{10\sqrt\lambda}\qquad(\lambda\ge1).
$$
The relative tests give $|D-d|\le\frac{c_0}{\sqrt\lambda}(\mu_l+\mu_r)\le10c_0d$. So $c_0=1/20$ suffices. A log oscillation of only $1/\sqrt\lambda$ is enough because the test compares two *whole* sides, whose noise is also $1/\sqrt\lambda$.
The bin may extend into the interval between the middle and the tail, where $f$ is still strictly monotone, but not across it.

**Order of constants.** It works in this order, each depending only on earlier ones:
$$
c_0;\ K,L;\ \text{crossing constants }\eta,\beta,p,B;\ M_0;\ d;\ \gamma;\ \Lambda;\ A;\ n .
$$
Requirements: $4d\le2^{-L}/(2M_0)$, $C\sqrt d+\gamma\le c_0/8$, $\gamma/d$ small, and $\lambda d$ large. None involves the cell or $f$. The law of $Z$ depends on the cell only through $\lambda$, so the probability is bounded below uniformly for $\lambda\ge\Lambda$.
The guards do imply the relative tests: at distance $t'\ge1$ from a midpoint the error is at most $c_0/4+c_0(1+t')/4\le\frac34c_0t'$.

**Steep outer portions.** The cancellation is exact. There is no old knot in $(P,0]$ or $[2d,Q)$, so on an outer portion $O$ both fits are constant and
$$
\int_O(H-f)^2=\int_O(f-\mu_O)^2+|O|(H-\mu_O)^2
$$
holds with the same first term. What remains is $L_{\rm old}(\text{bridge})+\sum|O|(H_{\rm old}-\mu_O)^2\le L_{\rm new}(\text{bridge})+\sum|O|(\hat\mu_O-\mu_O)^2+\tau$.
The noise of an outer piece is at most $C\gamma^2f_0/(nd)$, since the piece contains $t$-length $d$ of the quiet cell and so has width at least $cd\lambda/(nf_0)$, however steep $f$ is further out.
The offset uses $f\ge f_0$ to the left only:
$$
|u(0)-u(P)|=\frac{n|O|\,|H_{\rm old}-\mu_O|}{\sqrt\lambda}\le\sqrt{C_K\cdot{\rm cost}},\qquad {\rm cost}\le\frac{C_Ld}{M_0^2}+\frac{C\gamma^2}d .
$$
Divided by $\sqrt d$ this is $C_{K,L}/M_0+C_K\gamma/d$. So the refinement by $M_0$ is needed and sufficient. The right offset is never used.

**Distinct bins across cells and levels.** Two marked observations in one bin give a first upward passage of $A-P_n$ through zero between them. Just left of it $2D<z<0$, because $D<0$ on every bin inside the strictly monotone region. This uses neither the cell nor the level.
So all marked observations of the tail lie in distinct bins, and only double marking of one observation must be avoided. Within a class modulo $L$, a selected node at least $L$ levels deeper and inside a quiet descendant would make that descendant bad. So the quiet descendants are disjoint.
In the last $L$ levels, windows of radius $K+3$ around cells more than $2K+8$ apart are disjoint. Each has a knot on either side of its target and an observation in it.

**Fixed sample.** For the anchors the gain has a positive minimum over finitely many centers. For crossings the compactness argument is right: anchors bound the endpoints, bounded loss bounds the height, the margins $\beta/n$ are closed conditions, and strict monotonicity gives $D\ne0$ in the limit.

**Summation.** Windows in one color are disjoint if indices differ by more than $2(K+3+A\log n)$, so $O(\log n)$ colors suffice and each has at least $c(\log n)^2$ trials. The failure probability $C\log n\,e^{-c\log^2n}+Cn^{1-cA}$, times $O(\sqrt n\log n)$, is summable.
Cells of one level have equal weight, so a fraction of the cells is a fraction of the weight. Levels with fewer than $(\log n)^3$ cells weigh at most $C\sqrt n(\log n)^3$.

## Issues

**1. Section 5, two orders of constants. Minor, but it should be fixed.** The event is first defined with $d$ fixed and an origin anywhere in the quiet descendant. The paragraph "Refine the quiet interval choice" then changes the origin and makes $d$ depend on $M_0$. The first version does not prove the claim, as the text says itself.
*Repair:* choose the quiet piece of index $M_0$ first, state the order above once, and drop the unrefined estimate. Say also that $C$ in $C\sqrt d$ comes from the bound $B$ of the crossing lemma and the return path.

**2. Section 2, "applies verbatim".** The compact note assumes $nwV^2\le a$, here it is at most $1.7a$. *Repair:* say that only a bounded multiple and $f\ge ca$ are used.

**3. Section 3, wording.** Say that the retained levels are fixed by $\Lambda$, which is chosen after $K$ and $L$, and that the bad ancestors used in the count are themselves retained (they have larger $\lambda$).

**4. Section 7, staircase upper bound.** The displayed sum omits the square-root terms of the drops, $\sum_j\min(n4^{-j},\sqrt n2^{-j})\le C\sqrt n$. Harmless.

**5. Section 1, hypotheses.** Positivity everywhere is used only in the tails. For the lower bound with constant $c_f$ in the almost sure version, cite count-almost-sure.md A2 with the consistency argument of section 4, as section 6 does. It is stated there for a compact interval.

**6. Consequence for [G].** [G] says after Proposition 4 that the threshold $a=3/2$ "is the same" for smooth and step-like tails with shell masses $k^{-a}$. That is true for $a\ne3/2$. At $a=3/2$ the smooth tail has order $n^{2/3}\log n$ and the staircase $n^{2/3}$, so
Theorem 2 of [G] is not sharp there. Also $(n/\log n)^{1/a}$ in Proposition 4 improves to $n^{1/a}$, as section 7 shows. I had found the same independently in [heavy-tail-referee.md](heavy-tail-referee.md), remark B.

## Examples, checked by hand

* **Formula for $1/(x\log^px)$.** At tail mass $\tau$, $\log g\approx-\tau^{-1/(p-1)}$. Cells of length $h$ contribute $n^{1-1/(2p)}h^{1-3/(2p)}$ for $1/n\lesssim h\lesssim n^{-1/3}$. The dyadic sum is $n^{1/p}$, $n^{2/3}\log n$, $n^{2/3}$ for $p<\frac32$, $=\frac32$, $>\frac32$, as in [heavy-tail-counts.md](../notes/heavy-tail-counts.md).
* **Formula for $1/(x\log x(\log\log x)^2)$.** $n/\log n$, also as there.
* **Formula for the staircase.** Bad cells of length $h$ are those with a drop, about $h^{-1/a}$ of them. $\sqrt n\sum_hh^{1/2-1/a}$ is $n^{1/a}$ for $a<2$, $\sqrt n\log n$ for $a=2$ and $\sqrt n$ for $a>2$. With $n^{2/3}$ added this agrees with the direct bounds of section 7.
* **Staircase, lower bound.** $f(Bx)\le0.6f(x)$ follows from $f\asymp1/(x\log^ax)$ for large $B$. For $r\ge2Bx$ at least half of $[x,r)$ lies beyond $Bx$, so the right average is at most $0.8f(x)$. The mass of $(x,2Bx)$ is $O((\log x)^{-a})$, so $x\ge\exp(Cn^{1/a})$ works.
* **Integral test.** $\int_r^{2r}(f|f'|)^{1/3}\ge c\int_r^{2r}f^{2/3}x^{-1/3}dx\ge c'(rf(2r))^{2/3}$, and the next shell has mass at most $2rf(2r)$. So $I<\infty$ implies $\sum q_j^{2/3}<\infty$, which implies order $n^{2/3}$, which implies $I<\infty$ by the lower bound. The three tests are equivalent under $|xf'|\ge cf$.
* **$I>0$ on the line.** $f^{4/3}$ is locally absolutely continuous, so $f|f'|=0$ a.e. would make it constant. Right.
* **Cantor example.** The values match at integers, $w_S\asymp2^{-j}$ is summable to the power $2/3$, and $I=0$. Right.

## Numerical check of the formula

Dynamic program of [heavy-tail-referee.md](heavy-tail-referee.md), in $\log x$, with restricted knots, against the tree computed exactly with the whole half-line as root. 40, 20, 8 and 2 samples at $n=60,250,1000,3000$ for the smooth rows, 40, 20 and 4 for the staircase.
The staircase here has exact plateaus and zero-width drops at masses $\sum_{i\ge j}q_i=j^{1-a}$. It therefore lacks the $n^{2/3}$ term, and I compare with $\sqrt nB$ alone.

| Mean count divided by | density | 60 | 250 | 1000 | 3000 |
|---|---|---:|---:|---:|---:|
| $a_n$ | $p=1.2$ | 0.31 | 0.29 | 0.27 | 0.24 |
| | $p=1.5$ | 0.29 | 0.25 | 0.22 | 0.20 |
| | $p=2.5$ | 0.26 | 0.21 | 0.17 | 0.15 |
| | $1/(x\log x(\log\log x)^2)$ | 0.29 | 0.26 | 0.24 | |
| $n^{2/3}$ | $p=1.5$ | 2.20 | 2.44 | 2.55 | 2.73 |
| | staircase $a=1.5$ | 1.60 | 1.61 | 1.63 | |
| $n^{1/a}$ | staircase $a=1.2$ | 1.25 | 1.28 | 1.24 | |
| | staircase $a=1.35$ | 1.44 | 1.48 | 1.48 | |

* The staircase counts follow $n^{1/a}$ closely. At exponent $3/2$ the smooth tail grows relative to $n^{2/3}$ and the staircase does not. This supports the most surprising claim of section 7.
* $m/a_n$ stays within a factor two but still falls. Part of this is the slow convergence of the tree sum itself. For $p=2.5$, $\sqrt nB/n^{2/3}$ is 4.7, 5.2, 5.7, 6.0 at these sizes and 6.5, 6.8 at $n=10^5,10^7$, so it levels off, as it must. For $p=1.2$, $\sqrt nB/n^{1/p}$ is 4.0 to 6.1, then 6.7, 7.6.
  So these sizes are consistent with (1), but do not test the constant-factor claim sharply.

## Verified and taken on trust

*Verified by hand:* all of sections 1 to 7, except as listed next.

*On trust:* the tube and crossing lemmas of the draft with all fixed moments, positivity of the probability that a compensated Poisson path with small jumps stays in a small tube, and the $O(1)$ and $O(\sqrt n)$ conditioning costs. The leaf envelope of the compact note with its twelfth moments, and the lower bound on one fixed interval.
These were checked by other referees. I read the first two for their hypotheses, and they are used within them.
