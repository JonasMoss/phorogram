# Referee report: normal-limit.md (the number of bins for tame densities)

*By an AI agent.*

**Verdict: correct after repairs.** I found no error in the proof of Theorem 2 that needs a new idea, given the quoted results. Theorem 2 implies Theorem 1. One case at fixed $n$ is not covered by the results cited for it (finding 1). The repair is a few lines. Theorem 1 needs the word "maximal" (finding 2). Two entries of the table in section 2 are wrong (findings 3 and 4). They do not touch the theorems. The other findings are about wording.

[A], [T], [V], [H1] as in the note. I took their results as given, and read the proofs that the note uses, to see what they assume. I ran no simulation of bin counts.

| Question | Answer |
|---|---|
| Theorem 2 implies Theorem 1 | Yes |
| Lemmas next to flat intervals, cut-off tails, jumps, $f=0$ | They hold |
| $C$ in (3.1) free of $\Theta$ | Yes, and it is not needed |
| Exceptional event in (3.2) | Justified |
| Joint limit, both models, variances, $m^-$, ties | Correct, except for finding 1 |
| Partition of a larger interval | Correct, with finding 1 |
| Prevalence, category, Sard, Lean | Correct up to wording |
| Table | Two wrong entries |
| "In plain words" | Not honest as it stands: one direction only |

## Findings

### 1. Fixed $n$, no $U$: the cited results miss some cases. Moderate, easy repair

*Place.* Section 3.4, last paragraph.

*What is wrong.* [step-counts.md](../notes/step-counts.md) treats bins that partition the support, with all heights $c_j>0$. [V, Theorem 1] treats bins that partition the line. Theorem 2 also claims these cases:

* a step density with a gap, $f=2$ on $[0,\frac14]\cup[\frac34,1]$ and $f=0$ between, with bins that partition $[0,1]$,
* the uniform density on $[0,1]$ with bins that partition $[-1,2]$ or $[0,\infty)$.

Neither source has them.

*Repair.* No citation of a theorem is needed. Section 3.3 is enough. Replace the paragraph by this.

> **Fixed $n$, no $U$.** There is no regular end, since $f'\ne0$ there. So almost surely all observations lie in $\bigcup S_k$, and $m^\pm=\sum_km^\pm_{S_k}$ exactly. (3.3) and [V, Lemma 1] hold for fixed $n$ directly, not by conditioning [V, section 7, "Fixed $n$"]. Given $N=n$ the scaled bridges of $W$ on the $S_k$ are independent in the limit. So $m^+/\sqrt n\Rightarrow\sum\sqrt{p_k}R_k$. Squares are uniformly integrable, so means and variances converge. And $m^-\le3K$.

### 2. "The intervals on which $f$ is constant" must be maximal, up to finitely many points. Minor, but the statement is false without it

*Place.* Theorem 1, definition of $p_1,\dots,p_K$.

*Example.* Let $f=1$ on $[0,1]$ except $f(\frac12)=5$. This density is bounded and tame. Read literally, $f$ is constant on the two intervals $[0,\frac12)$ and $(\frac12,1]$. The formula then gives $\sqrt{\frac12}(R_1+R_2)$. The truth is one $R_1$. The variance is the same and the law is not. [V, condition (C)] says "maximal interval of constancy", and Lemma 10 uses it: $f$ must not be constant almost everywhere near an end of $S_k$.

*Repair.* "Change $f$ at finitely many points so that it is right-continuous. Let $p_1,\dots,p_K$ be the probabilities of the maximal intervals on which $f$ is constant and positive."

### 3. Table: $f\propto(2+\sin x)e^{-x^2}$ has finitely many wiggles, and Theorem 2 covers it. Moderate: a false statement, outside the proofs

*Place.* Section 2, table, first row, right column.

*What is wrong.* Up to a factor $e^{-x^2}$ and the norming constant
$$
f'=\cos x-2x(2+\sin x),\qquad f''=(4x^2-2)(2+\sin x)-4x\cos x-\sin x .
$$
For $|x|\ge1$, $|2x(2+\sin x)|\ge2>|\cos x|$. So $f$ is strictly monotone on each side. For $|x|>\frac32$, $f''\ge4x^2-4|x|-3>0$. So $f$ is convex there. On $[-\frac32,\frac32]$ $f$ is analytic and not affine, so there are finitely many convex or concave pieces. The ends are light. **So $f$ satisfies all assumptions of Theorem 2, and both limits are $N(0,v)$.** On a grid of width $5\cdot10^{-5}$ on $[-60,60]$ I find one sign change of $f'$ and two of $f''$.

It is true that $f$ is not tame. The reason is another one. $f'/f+2x=\frac{\cos x}{2+\sin x}$ would be definable together with $f$, and it has infinitely many isolated zeros.

*Repair.* Use $f\propto\frac{2+\sin x}{1+x^2}$. The sign of $f'$ is that of $(1+x^2)\cos x-2x(2+\sin x)$. This is positive at $2\pi j$ and negative at $(2j+1)\pi$ for large $j$. So there are infinitely many wiggles, and neither theorem applies. The old example can stay as a remark: it is not tame, and Theorem 2 still covers it. It shows that Theorem 2 is more than a step in the proof of Theorem 1.

### 4. Finite mixtures of tame densities need not be tame. Moderate: a false closure statement

*Place.* Section 2, table, third row, together with the definition "definable in *an* o-minimal expansion".

*What is wrong.* The structure may depend on $f$. Two densities can be definable in two structures that have no common o-minimal expansion. Rolin, Speissegger and Wilkie, *Quasianalytic Denjoy-Carleman classes and o-minimality*, J. Amer. Math. Soc. 16 (2003), show that there is no largest o-minimal expansion of the real field. (I read this in a search summary of the abstract, not in the paper.)

I recall more, and could not check it: every $C^\infty$ function $h$ on $[-1,1]$ is a sum $h_1+h_2$, with each $h_i$ definable in some o-minimal expansion. If so, take $h$ with $h'=0$ exactly on a Cantor set of positive measure. For small $\epsilon$ the densities $c_i(1+\epsilon h_i)$ are bounded and tame. A mixture of them is $c(1+\epsilon'h)$. This has zero slope on a fat Cantor set, and by section 4 of the note its limit has another form. So the row would be wrong for the conclusion of Theorem 1 too, not only for the word "tame".

The same objection holds for "monotone changes of variable by tame functions".

*Repair.* Either write "finite mixtures of densities that are tame in the same structure", or fix one structure. I recommend the second for the text around the theorem: "Fix an o-minimal expansion $\mathcal R$ of the real field. The standard choice is the Pfaffian closure of the field with $\exp$ and restricted analytic functions." All named densities of the table are definable in it, and it is closed under all operations of the row. Theorem 1 then holds for every $\mathcal R$. Truncations are harmless in any structure. For real powers use the Pfaffian closure, which contains $\exp$ and $\log$.

### 5. "In plain words" gives a sufficient condition, not the definition. Minor

*Place.* Section 1, "Tame densities".

*What is wrong.* "In plain words: it is given by a formula ..." reads as an equivalence. True is: every density of this kind is tame, for the Pfaffian closure. The converse fails. Definable functions may be implicit or inverse functions, solutions of other Pfaffian equations, or come from other structures (finding 4). Two readings of the text are also dangerous:

* "Analytic functions on compact intervals" does not allow $\sin$ on $\mathbb R$ or $\sin(1/x)$ near $0$. A reader who composes freely will use both.
* "Finitely many case distinctions" is only right if the cases are given by equations and inequalities between such expressions. "If $\lfloor x\rfloor$ is even" is not allowed.

*Repair.*

> For example, $f$ is tame if it is given by a formula built in finitely many steps from arithmetic, real powers, $\exp$, $\log$, analytic functions **restricted to a compact interval**, integrals $\int_0^x$ of functions already built, and case distinctions by equations and inequalities between such functions. ($\sin$ on a bounded interval is allowed, $\sin$ on $\mathbb R$ is not.) The definition also allows implicit functions and more.

It should also be said that $f$ may be changed on a null set: "$X$ has a density that is tame".

### 6. Order of the limits: choose $x_0$ first, and drop the $\Theta$-free constant in (3.1). Minor

*Place.* Sections 3.1 and 3.4.

$C$ in (3.1) is free of $\Theta$. It depends on $A=1$ and on the number of the $U$, and cutting at $\Theta$ does not change that number. But this is not used. $\bigcup U$ is already cut at $\Theta$. For fixed $\Theta$ let $n\to\infty$, then $L\to\infty$ and $G\uparrow$. Then $P(\bigcup U\setminus\bigcup I_a)+\frac1L\to0$, and $T$ disappears for every $\Theta$, whatever $C(\Theta)$ is. **Only $C$ in (3.2) must be free of $\Theta$**, and [T, Proposition 7] says that it is. The sentence with "**not on $\Theta$**" can go.

At fixed $n$ the factor for the conditioning depends on $c(x_0)$. Say that $x_0$ is a density point of one set $G_0$, chosen before $\Theta$, and that all later $G$ contain $G_0$. For the same reason as above it would even do to choose it after $\Theta$.

### 7. Light ends: [A], Theorem 4 has stronger assumptions than what is used here. Minor

*Place.* Section 3.1, last sentence.

[A], Theorem 4 asks for a moment at both ends and for no flat interval. Here one end may be light and the other regular without any moment, and flat intervals are allowed. The proof in [A], section 14 permits this, and the note should say why:

* The moment enters only in "few observations", through $z_0$ and $k(z_0)$ at the end in question. It is used one end at a time.
* The bound $nP(B)\le C_0\log n$ for unbounded bins uses nothing about $f$. So it also holds if the other end is heavy.
* The left guard is an event for $W$ in the time $V$. It does not see what $f$ is.

*Status.* The first lines of the note say "given the refereed results". The header of [A], section 14 says that its repairs were not reread. I have reread them: the exchange for unbounded bins, bounded pieces longer than 1, and the bound for $k(z_0)$. All three are correct.

### 8. Intervals with $f=0$ in section 3. Minor

*Place.* Sections 3 and 3.1.

$S_1,\dots,S_K$ are "the flat intervals". In Theorem 1 these are the ones with $f>0$. The pieces with $f=0$ appear nowhere in section 3. Add: "Intervals with $f=0$ hold no observations. No bin is charged to them, and they join the gaps." [A], section 14 has this sentence. Also, the support of a tame density need not be an interval. In section 1 write "the smallest interval that contains the support, or a larger interval".

### 9. Two assumptions of [T]. Minor

*Place.* Theorem 2, "regular".

[T, (R)] asks that $f$ is decreasing towards the end. The note does not. It follows: $f'$ is continuous and not zero, so it has one sign, and $f$ is integrable. Add half a sentence. The constants of [T] want $a\le\frac12$, $b\ge1$, which is no restriction.

### 10. Prevalence, category and Sard: correct, but the space is not named. Minor

*Place.* Section 2, "Other ways to say".

* *Prevalence.* The proof is right. $\{f'/\varphi'=-t\}$ are disjoint sets, and at most countably many have positive measure. Shy sets are defined in a vector space and need a Borel set. The Borel property follows from the second item (the set is a countable union of closed sets). Say that the statement is in the vector space $H^1[0,1]$. For densities, $\varphi=x-\frac12$ has mean zero, so the same probe works in the plane $\int f=1$, in which the positive densities are an open set.
* *Category.* The proof is right. For $C^k$ use $\varphi=x-\frac12$. The same remark on the space applies.
* *Sard.* Right. $f'$ is $C^1$, so for almost every $t$ the number $-t$ is a regular value of $f'$ in $(0,1)$. The two ends exclude at most two more values of $t$.
* *"Open and dense in $C^2[0,1]$".* It should read "in the set of positive densities in $C^2[0,1]$". Open holds because $\min(|f'|+|f''|)>0$ by compactness.
* *Match with Lean.* `count_clt_smooth` asks for $f>0$ on $[0,1]$, mass 1, two derivatives (one-sided at the ends), and $f''\ne0$ at each zero of $f'$ in the closed interval. It gives $\operatorname{Var}m/n\to v>0$ and convergence of the distribution function, for the least and the greatest count, with bins on $[0,1]$. **The perturbed densities satisfy all of it.** But "is a theorem, in Lean" says too much. The limit theorem is in Lean. The step by Sard and the statement "open and dense" are not: "Sard" occurs in no Lean file under `oracle/lean`. Write "The limit theorem for these densities is in Lean. That they are generic is the written argument here."

### 11. Literature. Minor

I could open only abstract pages and search results.

| Statement | What I could check |
|---|---|
| Speissegger, Pfaffian closure | Abstract: every o-minimal expansion of the real field has an o-minimal expansion in which solutions of Pfaffian equations with definable $C^1$ coefficients are definable. It does **not** mention antiderivatives. They follow: $y'=g(x)$ is such an equation where $g$ is $C^1$, and a definable $g$ is $C^1$ off finitely many points. Add this sentence |
| van den Dries and Miller 1994 | The paper exists: *Israel J. Math.* 85, 19 to 56. A correction appeared in vol. 92, on subsection 9.9. I did not see the text. That the structure is o-minimal agrees with what I know |
| Hunt, Sauer and Yorke | The abstract fits |
| van den Dries 1998, chapters 3 and 7 | Not opened. Agrees with what I remember. For $C^2$ apply the $C^1$ version to $f$ and then to $f'$ |

## What I checked and found right

**Theorem 2 implies Theorem 1.** $f'$ and $f''$ are definable off finitely many points, so they have finitely many sign changes. $g=xf'/f$ is definable, so the limit $L$ exists. If $L>-1$, then $(\log f)'\ge(-1+2\epsilon)/x$ far out, and $f$ is not integrable. If $L=-\infty$, $f$ falls faster than every power. If $L\le-1$ is finite, $\frac12\le|g|\le|L|+1$ far out. If $f=0$ near an end, the end is light. Zeros of $f$ at finite points are allowed in [A]. The left end is the mirror image.

**Places where pieces meet.** I went through [A], sections 2 to 7, for what is assumed outside one $U$.

| Meeting | Why it is fine |
|---|---|
| Top of $U$ (large $\lvert f'\rvert$) next to anything | Lemma 1 of [A] cuts inside $U$. The new parts have length at least $w_n/4$, so their noise is bounded with $f\le F$ only |
| Bottom of $U$ next to a flat interval, $k\to0$ | The piece $[\alpha,y_0]$ has length $\lambda_0\to0$. Its count is bounded by an envelope that uses only data in it. No rate, and none is claimed |
| Bottom of $U$ at $\pm\Theta$ | $f>0$ and $k>0$ there, so $\lambda_0\asymp n^{-1/3}$ and $T'$ is empty. Bins and guards may reach into $E_\Theta$. Lemma 2 of [A] allows any $f$ on that side |
| Flat next to flat at a jump | Lemma 10 of [V] needs only that $f$ is not constant near the common end. The first knot outside may lie in the other flat interval. This is Case 2 there |
| Flat or $U$ next to $f=0$ | The same |
| Flat at an end of the partitioned interval | $l=\alpha$ is a knot, $E_1=\varnothing$, $e_1=0$ |

**Efron and Stein.** A flat interval or $E_\Theta$ is one piece. When it is resampled, a count $m_j$ in $\bigcup U$ changes only if no block between decouples for both data sets. The size of the resampled piece does not enter, and the sum over $i$ gets a bounded number of new terms. So (3.1) holds with $P(\bigcup U\setminus\bigcup I_a)$.

**(3.2).** The exceptional event is "a bin contains $K_i$". [V, Lemma 5] bounds it by $Cn^{-9}$ with no assumption on $f$ outside a sloping interval in $K_i$, and for unbounded bins too. Proposition 7 of [T] uses condition (C) nowhere. At fixed $n$ the one-sided problems of [T], section 6 have no exceptional event. The agreement with the full problem needs blocks between $K_i$ and $\Theta$ only.

**Joint limit.** In the Poisson model the windows and the flat intervals hold independent data. At fixed $n$, given the window counts, the flat data and $N$, the window samples are independent with the laws of [H1, Lemma 5]. The conditional means add up to a constant plus $o(\sqrt n)$ in $L^2$. So the conditional law has a fixed normal limit, and the flat part is a function of the condition up to a term that is small in probability. This gives independence. All squares are uniformly integrable, so the variances converge and add.

**$m^-$, $m^+$, ties.** Common knots are knots of all limiting minimizers, so extreme counts split there. (3.1) and (3.2) hold for both. $m^-_{S_k}\le3$, because knots between the first and the last one in $S_k$ lie on one line and can be dropped at no cost. The lexicographic rule respects the splitting.

**Partition of a larger interval.** No quoted lemma uses where the partitioned interval ends, after the repair in finding 1.

# Second round

Reread: the whole of normal-limit.md (commit 6ae38c7), Lemma 1 of [cantor-densities.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md), and the two passages that point to the note.

**Verdict: Theorems 1 and 2 are correct as they now stand. Proposition 3 is correct, and its proof needs three added sentences (S1).** All eleven findings are repaired. No repair broke anything. What is left is wording (S2 to S6), and one wrong cross-reference in variance-all.md (S5).

## Findings 1 to 11

| Finding | State |
|---|---|
| 1. Fixed $n$, no $U$ | Repaired correctly. The paragraph covers gaps and larger intervals |
| 2. Maximal intervals | Repaired correctly. $f$ is bounded and has one-sided limits, so the right-continuous version exists |
| 3. $(2+\sin x)e^{-x^2}$ | Repaired correctly. The new example has infinitely many wiggles. The old one is now an example for Theorem 2 |
| 4. Mixtures | Repaired correctly, with one fixed $\mathcal R$. One sentence needs a source, see S3 |
| 5. Plain words | Repaired correctly. It is now a sufficient condition, and $\sin$ on $\mathbb R$ is excluded. One word to add, see S2 |
| 6. Order of limits | Repaired correctly. The text now says which constant must be free of $\Theta$, and why |
| 7. Light ends | Repaired correctly. One sentence is too broad, see S4 |
| 8. $f=0$ | Repaired correctly, in section 3 and in the first bullet after Theorem 1 |
| 9. Decreasing end | Repaired correctly |
| 10. Prevalence, category, Sard, Lean | Repaired correctly |
| 11. Literature | Repaired correctly. The note says what was not opened |

The repairs of [A], section 14 that finding 7 mentions are correct. Its header can now say that they were reread.

## Proposition 3

**It is true.** I looked for a failure at each of these places and found none.

**Lemma 1 of cantor-densities.md is correct.** I derived it again without the split identity. Let $B$ have height $H>0$ and a contact at $x$, strictly inside a gap. Cut at $x$. Both parts have height $H$ and lengths $h_1,h_2$. Now move the cut by $\delta$, with the two counts fixed. The terms $H_i^2h_i$ change by $-H^2\delta+H^2\delta=0$ to first order. The terms $-2H_iP_i$ change by $2H(\bar f_1-\bar f_2)\delta$. The sign of $\delta$ is free, so $\bar f_1=\bar f_2$. $H>0$ holds because $B$ is occupied, and this is needed. This agrees with (2.1) of borel-law.md.

**Convergence of minimizers.** $L\ge0$, and $L=0$ for $f=1$ only if $H=1$. Occupied bins cannot collapse along bounded loss, and there are at most $2n+1$ bins. So every sequence of minimizers for $f_{t_j}$, $t_j\to0$, has a subsequence that converges in the closed class to a minimizer for $f=1$. So $A_t\to x$ uniformly, over all minimizers at once.

**Meetings.** A knot in the closed class is a point $(x,A(x))$ on the graph of the empirical distribution function, with the left or the right value at an observation. Call the number of observations to its left its *level*. **The number of occupied bins is the number of different levels in $\{1,\dots,n\}$ at the knots,** with the right end $1$ included. This makes the count easy to check:

* *None is lost.* Let $\frac kn$, $k<n$, lie strictly inside the gap of level $k$. For small $t$, $A_t$ is below $\frac kn$ at $\frac kn-\epsilon$ and above it at $\frac kn+\epsilon$, both in the gap. So there is a meeting at level $k$. By Lemma 1 it is not inside an occupied bin. So level $k$ occurs at a knot, for **every** minimizer. This is why $m^-$ gets all of them.
* *None is new.* Knots of $P_t$ can only tend to points where the line $y=x$ meets the closed graph. Almost surely no observation is of the form $\frac kn$, so these are the points $\frac kn$ above and the two ends. Levels are integers and are constant near such a point. So no other level occurs for small $t$.
* *At observations.* The limit points have a positive distance from the observations. So no meeting of $A_t$ is at an observation, with either count.
* *Exactly one knot for each level.* This is not needed for the count. It is true for small $t$: two knots of one level bound an empty bin, and the limit has $H=1$. So its length tends to $0$. Closing it, that is extending the neighbour of height near $1$ over it, lowers the loss.

**Coupling and moments.** $X_i^t=F_t^{-1}(V_i)\to V_i$ works, and the order of the points is kept. The counts are integers that converge almost surely, so they agree for small $t$. They are at most $n$, so means and variances converge. For each $n$ one may take $t_n<t_{n-1}$. Then $\mathbb Em$ and $\operatorname{Var}m$ differ from those of $m^+(1)$ by at most $\frac1n$, and the case of the uniform density gives the limit.

**Fixed $t\in(0,2)$.** $f_t$ is linear, positive and not constant. Theorem 1 gives $N(0,v)$.

**Exact check for small $n$.** For each sample I minimized the loss for each set of levels in $\{1,\dots,n-1\}$, with the knots free in their gaps, ends included. (Each set was solved numerically from three starting points. Partitions with an empty bin were left out.) I compared the set of levels of the best partition with the meetings for the uniform density on the coupled sample.

| $n$ | Samples | $t=0.1$ | $t=0.01$ | $t=0.001$ |
|---:|---:|---:|---:|---:|
| 4 | 300 | 279 | 299 | 300 |
| 6 | 100 | 90 | 97 | 99 |

The entries are the numbers of samples in which the two sets are equal. The second best set always had a loss at least 2.8% larger. So there were no ties, and $m^-=m^+$ in all cases. This is what the proposition says.

## What still needs a change

**S1. Three steps in the proof of Proposition 3. Minor.** The text says "near each such point $A_t$ meets the empirical distribution function in the same gap", "this meeting is a knot", and "There are no other meetings". The reasons are missing, and "a meeting is a knot" gives the count only with the remark on levels. Replace the part from "Minimizers for $f_t$" to "for small $t$" by

> Minimizers for $f_t$ have $A_t\to A$ uniformly, over all minimizers, because the class is closed. The number of occupied bins is the number of different values $k\in\{1,\dots,n\}$ of the left count at the knots. Let $\frac kn$ be one of the points above, $k<n$. $A_t-\frac kn$ changes sign near it, inside the gap, so there is a meeting with left count $k$. $f_t$ is strictly monotone, so by Lemma 1 of cantor-densities.md this meeting is a knot or lies in an empty bin, whose ends are knots with left count $k$. The point $1$ is a knot with left count $n$. Knots are meetings, and for small $t$ all meetings are near the points $\frac kn$ above or near the ends. So no other values $k\ge1$ occur.

Also say what is not uniform. **The law is not uniform:** $N(0,v)$ and $R-\sqrt{\pi/2}$ are different laws, whatever $v$ is. For $\operatorname{Var}m/n$ it follows only if $v\ne2-\frac\pi2$, which is not proved.

**S2. "Integrals $\int_0^x$ of functions already built". Minor.** Write "of functions **of one variable** already built". With a parameter, such as $\int_0^xg(s,x)\,ds$, this would contain convolutions. The table rightly says that they are not automatic.

**S3. "Two densities that are tame in different structures may have a mixture that is not tame in any." Minor.** This does not follow from "there is no largest o-minimal expansion", which is what the source is quoted for. It follows from a theorem of Mandelbrojt together with Rolin, Speissegger and Wilkie: every $C^\infty$ function on a compact interval is a sum of two functions from quasianalytic Denjoy and Carleman classes. Search results describe the theorem of Mandelbrojt in these words, and say that these authors have $h_1,h_2$ with $\mathbb R_{h_1}$ and $\mathbb R_{h_2}$ o-minimal and $\mathbb R_{h_1,h_2}$ not. I did not open the papers. Add "by a theorem of Mandelbrojt, quoted from memory", or drop the sentence.

**S4. Section 3.1, light ends: "The guards are events for $W$ in the time $V$ and do not see $f$." Minor.** This is true for the left guard, which reaches into the tail. The right guard contains $\int_J\varphi$, so it uses $f$ inside $U$. Write "The left guard, which reaches into the end, is an event for $W$ in the time $V$ and does not see $f$."

**S5. variance-all.md, end of the open list in section 12. A wrong reference.** "Flat intervals and power-like tails together with Theorems 3 and 4". Theorem 3 there is the uniform bound for almost flat densities, and normal-limit.md says nothing about it. It should be **Theorems 1 and 4**. The line also stands under "Open", and it is not open. Proposal:

> *Not open any more:* Theorems 1 and 4 with flat intervals and power-like tails allowed. See [normal-limit.md](../notes/normal-limit.md).

**S6. main-theorems.md, section 6, "On paper, not in Lean". Correct, but incomplete. Minor.** The box above it promises a normal limit for the least and the greatest count. With flat pieces this is false for the greatest count. Also, one structure has to be fixed. Proposal:

> On paper, not in Lean: one statement for all bounded densities definable in a fixed o-minimal expansion of the real field, on all three kinds of interval. If $f$ is constant on some intervals, the least count still has a normal limit, with $v\,P\{f'(X)\ne0\}$ in place of $v$. The greatest count gets an independent Rayleigh term for each such interval. See [normal-limit.md](../notes/normal-limit.md).
