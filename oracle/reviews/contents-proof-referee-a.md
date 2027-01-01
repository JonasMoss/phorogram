*By an AI agent.*

# Referee report A on `contents-proof.md`: sections 0, 1 and 2

This agent did not write the note. Scope: sections 0 to 2 of [contents-proof.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-proof.md). Sections 3 to 7 were read only to see which statements are used there.

## Verdict

**Correct after repairs.** No idea is missing and no constant has to change. One statement (Lemma 5) is false in its literal reading, and two steps (null sets in Proposition 3, the place $a$ in Lemma 6) do not go into Lean as written. All three repairs are short.

| Part | Verdict |
|---|---|
| Section 0, (0.1) | correct, one hypothesis is new for Lean (finding 8) |
| Lemma 1 | correct (finding 6 makes it simpler) |
| Lemma 2 | correct |
| Proposition 3 | correct after repair (findings 2 and 4) |
| Lemma 4 | correct (finding 9) |
| Lemma 5 | correct after the statement is changed (finding 1) |
| (2.1), $G$, $T$, $h_n$ | correct |
| Lemma 6 | correct after repair (findings 3, 5, 7) |
| Lemma 7 | correct |
| Proposition 8 | correct, given the repaired Lemma 6 (finding 10) |
| Lemma 9 | correct, agrees with `no_cross` |

## Findings

### 1. (error) Lemma 5: the order of the quantifiers

*Where.* "there is $\kappa>0$ such that for all $\lambda\in[\varepsilon,M]$, off an event of probability $\eta$: ...".

*Why.* This can be read as one event for all $\lambda$ at once. In that form the lemma is false. For fixed points the best list can change as $\lambda$ runs through $[\varepsilon,M]$. The functions $W_{\mathbf c}$ are continuous in $\lambda$, so two lists tie at some $\lambda$ in between, and there no $\kappa$ works. This has positive probability. In a test with three uniform points in $[0,3]$, the best list changed for some $\lambda\in[0.2,2]$ in 28% of the cases. The proof does not give the strong form either: the number of neighbourhoods depends on $\kappa$, so it depends on $\eta$.

*Repair.* Write: "For each $\eta>0$ there is $\kappa>0$ such that for **each** $\lambda\in[\varepsilon,M]$ there is an event $A_\lambda$ with $\Pr(A_\lambda)\le\eta$, off which ...". The proof shows this: $\kappa$ is the least one of finitely many, and $A_\lambda$ is the event $\{\kappa_0<2\kappa_i\}$ of the neighbourhood $i$ in which $\lambda$ lies. This is measurable. The weak form is enough for sections 3 and 4: in Proposition 11 each $\lambda_I$ is a fixed number, and Lemma 12 works at one $\lambda_0$.

### 2. (gap) Proposition 3, Steps 1 and 3: Fubini needs a measurable set, and the fact on kinks is not the one in Lean

*Where.* "*Fact (kinks)*. ... (In Lean, used in `common_knots`.)" and "By Fubini it does not happen".

*Why.* The fact is true: for a rational $q\in(\alpha,\beta)$ the point $x$ is a strict local maximum of $W(x)-qx$, and a function has countably many of these. But countable slices give a null set only if the set is measurable. The note does not show this. The condition runs over all small real $r$, and Lemma 1 gives only that $W$ is measurable. Also, `common_knots` does not use this fact. It uses `ae_not_slope` (in `FreeCuts/Balance.lean`). That is a statement about a measurable function and rational shifts, proved with disjoint translates (`null_of_shift`). It covers only a strict fall on one side and no rise on the other side, that is slopes separated by $0$. Step 3 needs slopes separated by any number.

*Repair.* Replace the fact by the following, which needs only that $W$ is measurable. For $K\in\mathbb N$ and $q\in\mathbb Q$ let $E_{K,q}$ be the set of points $\xi$ such that for all rational $t\in(0,\frac1{K+1})$
$$W(\xi+te_j)-qt<W(\xi)\quad\text{and}\quad W(\xi-te_j)+qt\le W(\xi).$$
This set is measurable. If $\xi$ and $\xi+te_j$ are both in it, then the second condition at $\xi+te_j$ gives $W(\xi)+qt\le W(\xi+te_j)$, against the first one at $\xi$. So its translates by rational multiples of $e_j$ are disjoint, and `null_of_shift` applies word for word. Step 1 is $q=0$ (the existing lemma, also with $-e_j$). Step 3 uses a rational $q$ strictly between $-E_r(P)$ and $-E_r(Q)$. If a shift leaves the set $\xi_0<\dots<\xi_N$, let $W=+\infty$ there, as `least` does.

An alternative is to show that $W$ is continuous in the points. This is true, but it is more work.

### 3. (gap) Lemma 6: the place $a$ can lie to the left of $r_0$

*Where.* "If this bin starts to the left of $r_0$, it ends at $V(a)<b$."

*Why.* The bin may end to the left of $r_0$, even to the left of $z$. The hypotheses of the lemma allow this, because (H1) is an upper bound only. $\Xi$ may have no point in $(0,b)$, and then the last occupied bin before $\sigma$ lies outside of the region. Then two things fail. The second gap uses `not_late` with the knot $a$, and `not_late` has the hypothesis $z\le a$. And Proposition 8 uses Lemma 7, which needs $a$ in the region ($V$ concave on $[a,x]$, and $x-z\ge x-a$).

*Repair.* Take $\max(a,r_0)$ in place of $a$, and add $a\ge r_0$ to the statement of the lemma. By "inner" the bin with $\sigma$ has $l\ge r_0$, so $\max(a,r_0)\le l$. No occupied bin meets $(a,l)$, so the new place is not inside an occupied bin. It is in $D$, because $D$ is an interval that contains the ends $a\le r_0\le l$. And $V(r_0)=0\le b+G-2M-2$. The rest of the proof stays as it is.

In Proposition 11 the case does not occur off the exceptional event: there $b\ge24n^{2/3}$ and the count errors are at most $4n^{2/3}$, so there are observations in the region before $b$. But Lemma 6 and Proposition 8 do not assume this.

### 4. (small) Proposition 3, Steps 2 and 3: the parts are not finite problems in the sense of section 1

*Where.* "$P$ and $Q$ are both best on it" and "Let $U$ be the least cost on this part".

*Why.* In section 1 the first point is not counted and the last one is. A forced knot can have the other side. A force $F<0$ gives the knot $(x_{K+1},K)$, which leaves its point out on the left, and $F>0$ gives $(x_K,K)$. So a part goes from $(x_i,K_i)$ with $K_i\in\{i-1,i\}$ to $(x_j,K_j)$ with $K_j\in\{j-1,j\}$. These are four types. Lemma 1 (measurable) is stated for one of them, and it is needed for $U$.

*Repair.* Define the problem once for free ends: knots $(t,K)$ from $(s,K_0)$ to $(s',K_1)$, with $s\le x_{K_0+1}$ and $x_{K_1}\le s'$, and with the points number $K_0+1,\dots,K_1$. Both ends are variables, like the points. Lemma 1 has the same proof. Then $U$ is this function with $s=x_i$, $s'=x_j$.

I checked that Step 3 holds for both types at the right end. If $K_j=j$, the inner knots have numbers at most $j-1$, and those with number $j-1$ are strictly to the left of $x_j$. If $K_j=j-1$, the inner knots have numbers at most $j-2$, so $x_j$ is no constraint for them. So $x_j$ and the last knot can move together in both directions, for $P$ and for $Q$. The same holds for $x_j=x_N$.

### 5. (small) Section 2: "Empty bins of $P$ may be dropped"

This is really used. In Lemma 6 the place $a$ can be $w$ or (after finding 3) $r_0$, and such a place can be inside an empty bin of $P$. Then it is not a knot in the sense of `IsKnot`, and `not_late` and `Near.best` do not apply. In Lean a small lemma is needed: without its empty bins $P$ is still a fit, with the same loss, the same $D_k$, and still "inner". A `LineFit` has to cover the observations only, so this is true.

### 6. (small) Lemma 1: the bound on $\frac{t-s}{S(t)-S(s)}$ is not needed

*Where.* "This is bounded below if ... which holds under (0.1)."

The lemma is stated for all continuous, strictly increasing $S$, and it is true for them. A bin has a negative cost only if $y_i>\frac{c_i}2\ge\frac12$. Then $S(r_i)-S(l_i)$ is at least the minimum of $S(s+\frac12)-S(s)$, which is positive by compactness. So the hypothesis can go. The proof should also say that $l_i=r_i$ is possible only for $c_i=1$. So the numerator tends to $1$ and the cost tends to $+\infty$.

The proof that $W_{\mathbf c}$ is measurable is correct. The conditions on the fractions ($r_i\le l_{i+1}$ in the same gap, and not $l_i=r_i$) do not depend on the points, and the rational ones are dense in the admissible ones.

### 7. (small) Section 2: points at $r_0$, equal points, and the uniform tolerance

* $\Xi$ is a set in the open interval $(0,Y)$. An observation exactly at $r_0$ is not in $\Xi$, but it is counted in $[a,w)$ if $a=r_0$. This adds one to $c$ in the first gap, and the margin there is at least $\frac B2+5$. So the proof holds with this remark. (The sparse law had the same point.)
* Two observations with the same $V$ would be one point of $\Xi$. Assume that the $V(X_i)$ in the region are different, as in [S, section 3].
* In Lemma 6 one tolerance has to work for all inner blocks. It does, also for real $b$: $V(w)<V(w')<Y-h_n$, so $w'-z$ is bounded for a fixed sample. One sentence is enough.
* In (2.1) add $u_0>0$, since `Chart.ratio` needs $0<u$.

### 8. (small) Section 0: "$f$ is nonincreasing in the region" is a new hypothesis for Lean

`Frame` and `Chart` do not have it. `not_late` and `no_cross` do not need it. Lemma 7 needs it (concave $V$), and so does Lemma 2 (convex $S$). So it has to be a separate assumption, for example `AntitoneOn f (seg r₀ r₁)`. For Proposition 3 alone nothing is missing, since $e^{y/\lambda}$ is convex.

### 9. (small) Lemma 4: the case $N=1$, and an explicit $\kappa_0$

For $N=1$ the gap is a minimum over the empty set. Let $\kappa_0=1$ then. Otherwise one can take
$$e^{\kappa_0}-1=\frac12\min\Bigl(1,\frac g{2W+g+4L\lambda}\Bigr).$$
Here $2W+4L\lambda\ge0$, so this is positive, and it is measurable because $W$ and $g$ are.

### 10. (small) Proposition 8: a case that is not needed

*Where.* "If the bin before is $[l,r)$, take $r$ for $a'$", and the remark after the proof.

By Lemma 6 no occupied bin meets $(a',l')$ and $a'$ is not inside a bin. So every occupied bin before $[l',r')$ ends at or before $a'$. In particular $r\le a'$, always. So the replaced list is a legal packing without a case distinction, and $V(x')-V(a')\ge2M+2$ comes from Lemma 6 in all cases. The sentence and the remark can go.

## What I checked, and how

**By hand, step by step.**

* *Lemma 2.* After the extension $l_{i+1}=r_i$, which lies in the allowed gap, so the list stays. The identity is correct, with $\Delta\ge0$ because $nf$ falls.
* *Energies.* In `ChainInterface.lean` the energy at the right end is minus the derivative of the cost, and the one at the left end is the derivative. So the force is $E_l$ of the right bin minus $E_r$ of the left bin, and force zero is the condition in `Chain`. The slope $-E_r$ in Step 3 has the right sign. `chain_goal` gives exactly the countable set of ratios that Step 4 uses. Its lists run from right to left, which does not matter for "different".
* *Step 1.* The forced point is never $x_0$ or $x_N$, because an inner knot lies strictly between them. $P$ has only one knot with number $K$, and the next knot is strictly to the right, so the shift of $x_{K+1}$ together with the knot is legal. $Q$ stays legal if $x_{K+1}$ moves to the left, also with a knot at $x_{K+1}$ that has the number $K+1$. The case $F>0$ is the mirror image and does not use the form of $S$.
* *Step 2.* If the lists of all parts agree, the whole lists agree, since the common knots have the same numbers. Both ends of a part are always observations. Best lists with different knots but equal counts are no problem, since only lists are compared.
* *Lemma 4.* The bound $B_0\le L\lambda$, both inequalities and the last condition on $\eta$ are correct.
* *Lemma 6.* With $\mu=\frac18$ the first gap has the margin $\frac38A-\frac18+\frac B2+6$. In the second gap $A\ge2M+3$ and $c=1$. The counts are $c'\le1+B+2u$ and $c'\le B+2u$, and (2.1) is the hypothesis `hs` of `not_late` with $u+c'+1\le3u+B+2$. If $V(r)\ge Y$, then $u>h_n$, because $V(w)+h_n<Y$, and the choice of $h_n$ covers it with $c'\le n$ and $V(r)-V(w)\le n$ (`Chart.total`). $G$ is large enough for $V(a)\le b+G-2M-2$ and for $V(r)<b+T$.
* *Lemma 7.* Each inequality holds. $2A-1\ge2M$ is used once, and $A'\le A$ in the last step.
* *Proposition 8.* The replacement covers $[a,r')$, has its ends in $D$, and its empty bins cost $0$. Moving a knot by $\eta$ makes the half-open bins count as prescribed, and no bin loses its length. Lemma 7 is used as a lower bound for ${\rm cost}[l,r)$ in the first part and as an upper bound for ${\rm cost}[a',x']$ in the second. Both have the right sign. The bins that are counted are those after $[l,r)$ up to and including $[l',r')$.
* *Quotes.* `not_late` and `no_cross` are quoted with the right constants, directions and scale ($q=n^2\tau$, counts and not shares). `err_fail` has $E=4n^{2/3}$, so $2h=24n^{2/3}$. `not_early` is not used in sections 0 to 2.
* *Use later.* Sections 3 and 4 use Lemmas 5 and 6 and Proposition 8 in the form that the repairs give.

**By computer.**

| Test | Result |
|---|---|
| Lemma 7, 10,371 random cases with piecewise constant, falling $nf$ | no failure |
| Lemma 7, 400,000 random cases of the model $\lambda=M$ | no failure |
| Lemma 7 with $V(x)-V(a)<M+\frac12$ | it can fail, for example at $1.15$ if $M=1$. So a condition of this kind is needed |
| Split identity of Lemma 2, 10,000 cases | relative error below $2\cdot10^{-15}$ |
| Energies against numerical derivatives, one bin | difference below $10^{-9}$ |
| Lemma 5, strong reading | 28% of 2,000 triples change their best list |
| Proposition 8 and Lemma 6 for best fits, constants of the note, $M=0.3,1,2$, 190 samples | the lists agree in all 190, and each block has its own bin |
| The same with $G=1$ | the lists differ in 19 of 300 samples, so the test can detect a failure |

For Proposition 8 the best fit was found by a dynamic programme over a grid of knots, with both sides of each point as further knots. $\lambda$ varied slowly between $\frac M4$ and $M$. The blocks were planted, and (H1) and (H2) were forced by rejection. A first run had different grids for the whole problem and for the finite one, and showed differences for this reason only. With one common grid there are none. The tests cover exact best fits on the grid, not fits with a positive tolerance, and no bins from the left of $r_0$.
