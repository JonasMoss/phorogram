# Referee report on the Borel law

Report on [borel-law.md](../notes/borel-law.md), read against the [draft](../note/count-growth.tex), its [audit](../note/count-audit.tex),
the Lean statements and [step-counts.md](../notes/step-counts.md). Notation as there.

## Verdict on the main theorem

**Correct.** I rederived every step of sections 1 to 7 and found no fatal error and no gap. The statement holds as written: in total variation,
in probability, uniformly over all minimizers in the closure class. The points under "Issues" that touch these sections are wording.

| Part | Verdict |
|---|---|
| Main theorem (sections 1 to 7) | Correct |
| 8.1 Rate, growing $k$ | Correct |
| 8.2 Consecutive sizes | Correct |
| 8.3 Bin widths | Correct |
| 8.4(a) Tolerance $o(n^{-7/3})$ | Correct. The count lower bound should be written out (issue 1). |
| 8.4(a) Count lower bound at $c'n^{-7/3}$ | Correct, given the draft's buffer argument. **Not** covered by the Lean theorem. |
| 8.4(b) Failure at $cn^{-7/3}$ | Correct, with one quantifier to state (issue 3) |
| 8.5 Fine grids | Correct |
| 9 Criterion | Correct as a criterion |
| 9 Its application to piecewise $C^1$ densities | Correct after repair (issue 2): the hypotheses are too weak as worded |

## Issues

No fatal issue. No gap in the main theorem.

**1. Section 8.4(a), count lower bound. Severity: minor (exposition and status).**
The text says "Follow the draft's section". `occupied_lower` gives the bound only within $cn^{-3}$, so the extension to $c'n^{-7/3}$ rests on a modified written proof.
I checked the places where the tolerance $\tau$ enters:

- buffer knots: a forced split gains at least $c/n$, and $c/n>\tau$;
- local energy: $nL$ between the buffer knots is at most $C'd^3+n\tau$ in every good block, each block compared separately, with $n\tau\le c'n^{-4/3}\to0$;
- heights: $H_0>3$ would cost at least $H_0/4>3/4$ in $nL$ on one bin, more than $C'd^3+n\tau$.

So Lemma 2 of the draft still gives order $T$ robust crossings per good block. *Repair:* include these three lines and say that this extension is not Lean-verified.

**2. Section 9, last paragraphs. Severity: gap in the stated application, easy repair.**
"For $\inf f>0$ and $f$ piecewise $C^1$ ... the Borel law follows from the lower count bound alone" does not follow from those two hypotheses.

- The criterion needs finitely many strictly monotone pieces. A piecewise $C^1$ density may have infinitely many turning points. The text excludes only constant pieces.
- The first condition is asserted without a comparator. If $f$ has a jump, a regular histogram with $T$ bins does **not** work: the bin over the jump alone gives $nL$ of order $n/T=T^2$.

*Repair:* assume $f$ is $C^1$ on each of finitely many closed pieces and has finitely many turning points and no flat piece. As comparator take $\lceil T\rceil$ equal bins per piece, with knots at the jumps. This gives
$n\,\mathbb EL\le CT$. Also assume $f\in L^2$ and a compact interval in the criterion. Then the closure argument of step-counts.md gives existence of minimizers.
The remaining condition $m\ge cn^{2/3}$ is track B's and is not checked here.

**3. Section 8.4(b), constant in $m\le CT^2$. Severity: minor.**
The upper bound is in expectation, so "with high probability" means: for each $\epsilon$ there is $C_\epsilon$ with probability at least $1-\epsilon$. Then $\eta$ depends on $\epsilon$ and $c$.
This suffices, since a fixed deviation with probability bounded below contradicts convergence.

**4. Section 7, first returns. Severity: minor.**
"After the first zero with $t_i\in I$" may refer to a time that does not exist. *Repair:* take the first zero with $t_i$ at or after the left end of $I$. It is almost surely finite because the walk is recurrent.
If it falls beyond $I$ then $h=0$ and (7.1) is trivial. The events then concern $N$ on $[0,\infty)$. The factor $C\sqrt n$ in (I4) applies to them too, being a bound on $\Pr(\cdot\cap\{N(n)=n\})/\Pr(N(n)=n)$.

**5. Section 3, remark after Lemma 1. Severity: minor.**
"$z\le0$ ..., where merging gains" is false at $z=0$ (equal heights), where merging is neutral. An empty bin after an occupied one has $z<0$, so the conclusion used in 8.4(b) is right.

**6. Section 8.5. Severity: minor.**
$D$ must be the larger of $216$ and the $D$ of the count theorem. The window step needs $2\kappa/n<\delta$, so it holds from some $n$ on, uniformly in $G$.

## What I checked, step by step

**Inputs against their sources.**

- *(I1).* `fixed_sample_envelope` has the quantifiers the proof needs: one constant $M$ for all $n$ and all windows $(a,a+b]$ with $b\le1/2$, $nb=\varepsilon^{-2}$, $\varepsilon\le1$. For each window there is one $Q\ge1$ with
  $\mathbb EQ^4\le M$. Almost surely the bound then holds for **all** $u$ of energy at most one and all radii in $[\varepsilon,1]$. It bounds time plus $\varepsilon^2$ times jumps, which is stronger. With $\ell=nb$ and $r=d\sqrt\ell$ it becomes $Q\,r\sqrt\ell$.
  There is no condition on $u(0)$, so centring is free. Only countably many windows occur, so one null set suffices. The variables are $F(X_i)$, so any continuous $F$ is covered.
- *(I2).* `LargeCounts` covers all grid minimizers with $G\ge Dn^2$ and all partitions within $cn^{-3}$ of the infimum, on one event. Passing to the closure class is valid: approximants have the same count and converging loss.
- *(I3).* Rederived. $L_{\rm old}-L_{\rm new}=2z(\bar f_2-\bar f_1)-z^2w/(ab)$ uses only masses.
- *(I4).* Correct, including the maximal inequality.
- *Closure class.* Existence of a minimizer and $L_*=\inf$ over ordinary partitions are correct.

**The points most likely to fail.**

| Point | Finding |
|---|---|
| Forced contact | Correct. The end counts of the covering bin are integers strictly below and above $i$, so both new masses are nonnegative. The new knot is not an observation. |
| Empty bins, knots at observations | Harmless. $y_i$ is the leftmost knot of its count. Windows with an observation are charged, never analysed. |
| Leaves chosen by the minimizer | Correct. $Q_J$ belongs to deterministic candidates. At depth $j\ge1$ at most $2\Lambda T$ are selected, bounded by the largest $q$ candidates. Exponents recomputed: $T^2r2^{-j/4}$. |
| Leaves near length 1 | Correct. All lengths are at least 1, and leaves with energy above one have $\ell<2$. |
| Active blocks | Correct. One knot puts the whole block into a tube of deterministic radius $r_b$, so Lemma 2 applies to all $P$ at once. |
| Data-dependent level | Correct. At most $n^4$ pairs $(I,\theta)$ are fixed in advance, and (6.1) and (7.1) hold for all of them. |
| Lemma 3 | Correct. At most one rank is lost per edge since $5\delta<1$. The windows are disjoint since $6\delta<1$. |
| Conditioning on $N(n)=n$ | Costs $C\sqrt n$. Every event used has failure probability $n^{-A}$ with $A$ free. (I1) and (I2) are already for fixed $n$. |
| Random number of returns | Correct. The Hoeffding bound for every prefix allows $q=h-1$ although $h$ depends on the $\xi_j$. |
| Block edges | Correct. At most one difference per nonempty block, included in $J$ and $J_{\rm bad}$. |
| Final sum | Orders confirmed: $T^{-1}(\log n)^{32}$, $(\log n)^{-5/2}$, $(\log n)^{-5/4}$. The step from $\sum h_I$ to $m(P)$ costs only $J\sqrt{\Delta\log n}\le J\Delta$. |
| Total variation | Correct, since both sides are probability vectors. |

**Extensions.**

- *8.1.* With $b=n^{4/45}$, $\delta=b^{-3/4}$ the three terms have exponents $-1/45$ each. Total variation $n^{-1/135}(\log n)^{1/4}$ and $K_n=n^{0.014}$ (limit $2/135\approx0.0148$) follow.
- *8.2.* An insertion changes a pattern count by at most $q+1$, within the claimed $2q+1$. Residue classes give independent indicators.
- *8.3.* Both end knots lie in $I$, so the error is at most $4\delta$, and $4\delta/(1-4\delta)\le5\delta$ for $\delta\le1/20$. No optimality is used, so it carries over to near-minimizers.
- *8.4(a), contacts.* Constants recomputed: $1/6\le H_0\le 2.5$, $a\ge1/(3n)$, $b\ge1/(6n)$, $z\le ab/2$, gain at least $\kappa/(6n^3)$. After earlier insertions $B$ has moved by $O(T^2\sqrt{b\log n}/n)=o(\delta)$, so the end counts of the
  covering bin are still on the two sides of $i$. Hence the number of missing ranks is $O(\tau_nn^3)$.
- *8.4(a), counts.* $a,b\ge\beta/(9n)$ and gain at least $\beta\kappa'/(9n^3)$ are right. Pairs of neighbouring crossings have disjoint interiors, so the current bin still contains $[s,s']$ at each step.
- *8.4(b).* The cost is at most $wab/4\le32n^{-3}$ per pair. Costs add over disjoint pairs. The limit $(p_1-2\eta)/(1-\eta)$ is right.
- *8.5.* The admissible interval has length at least $\kappa/(3n^2)$. One split already contradicts optimality, so no accumulation argument is needed. The events do not depend on $G$.
- *9, criterion.* Lemma 2 rescales to $C_\Lambda r\sqrt{n\mathcal E_n}$. Bad blocks cost $b^4\mathcal E_n=o(\sqrt{n\mathcal E_n})$ because $\mathcal E_n\le n^{1-\epsilon}$. On a decreasing piece the split goes left of the contact, still with count $i$. A bin over a breakpoint
  can meet only the two active blocks containing its ends.

## Independent numerical test

I wrote a separate solver. It minimizes over **all** partitions with knots on a grid of $Dn^2$ cells by dynamic programming with monotone argmins. That is exact up to rounding, unlike the heuristic solver of section 11.

| $n$ | $D$ | Samples | Contacts with room for a split | Largest $n^3\times$ cost of merging narrow (1,1) | Active good blocks | $\sum\lvert S\triangle R\rvert$ | Violations of Lemma 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 216 | 150 | 0 | 8.5 | 301 | 95 | 0 |
| 100 | 216 | 12 | 0 | 5.5 | 88 | 20 | 0 |
| 300 | 20 | 6 | 0 | 5.7 | 89 | 20 | 0 |
| 30 | 1 | 400 | **113** | 12.2 | 777 | 208 | 0 |

"Room" is the interval in 8.5 with $\kappa=1/72$, and "narrow" means both widths below $4/n$. Lemma 3 was tested with blocks of length 3 and $\delta=1/12$, since the lemma holds for every block length. The last row is a control: on a coarse grid contacts are missed, as 8.5 predicts.
The proved bound on the merging cost is 32. The share with more than ten observations is $0.24551$, as stated.

These sizes test the deterministic steps only. They say nothing about convergence, since the proof uses $b=(\log n)^8\le n^{1/3}$, which holds only for astronomically large $n$.

## Verified and taken on trust

- **Verified by hand:** all of sections 1 to 9 as described above, and the draft's "Forcing many bins" section where 8.4(a) modifies it.
- **Verified by reading only:** that the Lean statements say what the proof uses. I did not run Lean.
- **On trust:** the Lean proofs of (I1) and (I2). The draft's crossing lemma (Lemma 2 there) and block frequency, used again in 8.4(a). The upper count bound, used in 8.4(b).
- **Not checked:** the lower count bound for other densities, and the numbers in section 11 from the authors' solver other than $0.24551$.

## Summary

The Borel theorem for $1/2+x$ is correct. The device that makes it work, one deterministic level per short block plus a renewal bound for all levels and all prefixes, does deal with the dependence of the knots on the sample.
All extensions hold. Two texts should change before publication: section 8.4(a) should show how the tolerance enters the draft's argument and say that this part is not in Lean, and
section 9 should state finitely many turning points and a comparator with knots at the jumps.

## Second pass (2026-12-22)

I reread the repaired passages of `borel-law.md` (version of 09:46) and rederived the new arguments. **All six repairs are correct, and no new issue arises.** Issues 1 to 6 are closed. By hand only: no new computation, no Lean run.

| Item | Verdict | What I rederived |
|---|---|---|
| 8.4(a), 1. Buffer knots | Correct | Both distances to the bin ends are at least of order $1/T$ in $x$, so the gain $wab/8$ is at least $c/n$, which exceeds $c'n^{-7/3}$ for large $n$. |
| 8.4(a), 2. Local energy | Correct | The replaced partition has loss at least $L_*$, so replacing one block lowers the loss by at most $\tau$. This holds for each block on its own, so the full $\tau$ may be used every time. The energy is at most $2(C'd^3+n\tau)$. |
| 8.4(a), 3. Heights | Correct | $f\le3/2\le H_0/2$ gives cost at least $nwH_0^2/4\ge H_0/4>3/4$, using one observation in the bin. A bin with a crossing has one, and it lies between the buffer knots. |
| 8.4(a), 4. Shared bins | Correct | $\tau=c'T^2/n^3$, so $c_2T^2-q\le9c'T^2/(\beta\kappa')$. Hence $q\ge c_2T^2/2$ once $c'\le c_2\beta\kappa'/18$. |
| 8.4(b), restated failure | Correct | With $\epsilon=1/2$ and $\eta$ fixed, the bound on $m$ holds with probability at least $1/2$ and the other events with probability tending to one. So $1/3$ is safe for large $n$, and the deviation tends to $\eta(2-p_1)/(1-\eta)>0$ on them. |
| 9, criterion | Correct | On a compact interval with $f\in L^2$, bounded loss keeps occupied bins from collapsing, so minimizers exist in the class. The new hypotheses are the ones the proof uses. |
| 9, comparison histogram | Correct | Bias at most $n\|f'\|_\infty^2\sum_jw_j^3\lceil T\rceil^{-2}/12\le CT$. Noise mean $\sum_GF(G)(1-F(G))/\lvert G\rvert\le g\lceil T\rceil\|f\|_\infty$. So $nL_*=O_P(T)$, and dividing by $\inf f$ gives the first condition with $\mathcal E_n=T$. |
| 7, first zero | Correct | The walk has mean zero and is irreducible and recurrent, so the zero is almost surely finite. If it lies beyond $I$, both sides of (7.1) vanish. |
| 3, remark | Correct | An empty bin after an occupied one has $z<0$, and merging then strictly lowers the loss. |
| 8.5, constant $D$ | Correct | $D=\max(216,D_0)$, and the threshold for $n$ does not depend on $G$. |

**Scope.** The count bound at tolerance $c'n^{-7/3}$ still rests on the draft's written crossing lemma and block frequency, now stated clearly as outside `occupied_lower`.
For piecewise $C^1$ densities the Borel law is conditional on Theorem 1 of [general-densities.md](../notes/general-densities.md), which I did not referee. The status line of `borel-law.md` ("those repairs have not been read again") can now be updated.
