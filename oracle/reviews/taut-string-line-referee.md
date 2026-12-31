# Referee report on taut-string-line.md

*Written by an AI agent, not the author of the note. No human has read this. Version read: commit a3d4e333. Points 1 to 8 have since been worked into the note and the other texts.*

## Verdict

**Theorem 1 is correct, and the proof is complete up to small repairs.** I found no wrong lemma, no event that is not negligible, no constant that depends on $x$ or $n$ where it must not, and no counterexample. Proposition 9 and its consequences are correct for the ties they assume.

There is one false statement outside the proof of the theorem: the Remark on W needs $\varepsilon\le\frac12$ (point 1). Two sentences claim too much (points 2 and 3). The proof has one missing sentence (point 4). The rest is wording.

| Statement | Verdict |
|:--|:--|
| Theorem 1, all ties, $h$ and $s$ | Correct |
| Remark on W as a penalised fit | Correct for $\varepsilon\le\frac12$, false for $\varepsilon>\frac12$ |
| (N'), Lemma 1, Lemma 2, outside the sample | Correct |
| (2), Lemmas 3 to 6 | Correct. One sentence is missing for W |
| Lemma 7, Proposition 8, dominated convergence | Correct |
| Section 4.5 | Correct. One phrase is wrong as written |
| Proposition 9, consequences 1 to 3 | Correct for $S(U)=1$ |

## Points, in order of severity

**1. (Error, not used in the proof) Section 2, Remark (what W is).** The setting allows every $\varepsilon>1/n$, but the Remark is false for $\varepsilon>\frac12$. Then $S$ goes from $\varepsilon$ down to $1-\varepsilon$, so $s$ is negative somewhere, and "$s$ goes up only on the upper wall, also at $X_{(1)}$" fails. *Counterexample:* $n=2$, observations $0$ and $1$, $\varepsilon=0.6$. Then $s=-0.2$ on $(0,1)$. With the convention $g(x)=\max\{g(x-),g(x+)\}$, $s=0$ at both observations. The criterion is $\frac12(0.04)-0+0.6\cdot0.4=0.26$ at $s$ and $0$ at $g=0$. *Repair:* assume $1/n<\varepsilon\le\frac12$, and say that $s\ge0$ is used (it is shown in Lemma 2). For $\varepsilon\ge\frac12$ the minimizer is $0$. The same condition is needed for $s\ge0$ in Lemma 2, but there $n$ is large.

**2. (Claim too strong) Section 1, "for $\beta\le\frac12$ the theorem is false although $J<\infty$".** This is shown for a string with $S(U)=1$ only. For W the note itself conjectures the opposite (section 6). At $\beta=\frac12$ it also needs $\varepsilon$ of order $n^{-1/2}$: for $\varepsilon=o(n^{-1/2})$ the lower bound in Proposition 9 is $o(n^{-2/3})$. *Repair:* "for tie D and $\varepsilon=n^{-1/2}$ the theorem is false for $\beta\le\frac12$".

**3. (Claim too strong) Section 6, consequence 3.** That $\varepsilon_n=O(n^{-1/2})$ cannot be weakened is proved for D, or a tie at the known end. "This proves what the referee sketched for a mode" reads as if the sketch were now a proof. The conclusion is the same but the example is another one, at an end. For W the sharpness still rests on the sketch with a mode, since Proposition 9 does not apply. *Repair:* say this in one sentence.

**4. (Small gap) Section 4.3, Tie W, second bullet.** Lemma 3 (a) is stated there for all remaining points with $h\le2n^{-1/3}$, and with $h=Kn^{-1/3}$ "at a fixed $x$". Lemmas 5 and 6 for $(s-f)_-$ use it with $h=Kn^{-1/3}$, $K\to\infty$, at the point $d'$ of the last piece. This point depends on $n$. *Repair:* as $n\to\infty$, $d'$ tends to the end of the flat top at the last mode, which is a fixed point below the supremum of the support. As $U\ge t$ on $\Omega$, $d'+Kn^{-1/3}<U$ on $\Omega$ for large $n$. So the change at $U$ does not matter at $d'$.

**5. (Wording) Section 4.5 (C), "and the same on the right".** On the right the inequalities are the other way round. Peaks need $S(U)\ge F_n(U-)$, dips need $S(U)\le F_n(U)$. Both hold for D. For W, $S(U)=1-\varepsilon<1-\frac1n=F_n(U-)$, so the one for peaks fails, and $S(U)\le F_n(U)$ holds. The conclusions in the note, also about which peaks to leave out for W, are right. *Repair:* write out the two inequalities.

**6. (No mark, no proof) Section 3, "the number of bins may be of larger order than $n^{1/3}$".** No argument and no status are given. It does not concern power tails: $\int(f'^2/f)^{1/3}$, which should govern the number, is finite for $|x|^{-a}$ with $a>1$. It is infinite for $f\sim1/(x\log^2x)$, which is in the class. *Repair:* give this example and mark it as a heuristic, or delete the clause.

**7. (Cannot be reproduced) Section 7.** `line.py check` has no option that drops the condition for plain points, or $E$ and half of $M$. So these two controls have no code. The loop also stops by the clock, so the counts change from run to run. I got 5808 samples in place of 6240, with no violations. *Repair:* add the controls and a fixed number of samples.

**8. (Stale text elsewhere)** If the note is accepted, these places need a change: section 2 and question 1 of [taut-string.md](../notes/taut-string.md) ("densities on the line are not covered"), the first open point and the paragraph on $\varepsilon_n$ in [the entry](../entries/taut-string.md), and row O13 in [THREADS.md](../../THREADS.md).

**9. (Optional) The end at $0$ can hide the limit on $[0,\infty)$.** "Heavy tails are the easy case" is right for the tail, but not for a density such as $f(x)=a(1+x)^{-1-a}$ on $[0,\infty)$ with small $a$. The noiseless cost of the first bin is $(2\varepsilon)^{3/2}|f'(0)|^{1/2}/12$. For $a=0.05$, $\varepsilon=n^{-1/2}$ this is a share of $1.4$ at $n=10^4$, twice the limit, and it falls like $n^{-1/12}$. My simulation has $1.96$ at $n=10^4$ (standard error $0.07$) and $2.08$ at $3\cdot10^4$ ($0.15$). The prediction $0.66$ plus this share is $2.06$ and $1.94$. So this agrees with the theorem, but nobody will see $0.664$ there.

## Steps checked and found right

*Noise.*
* (N'): both terms, also when $n\pi<1$. (N) follows since $(n\ell)^{1-p/2}\le1$.
* Lemma 1 (i): the crossover at $\ell=\varepsilon^2n\ge1/n$, the exponent $6$ for the small windows, and both sums. (ii): the window has at most twice the length of the interval. (iii): the sums over $\ell>1$ converge. (iv): at most five windows cover a point, and the factor $Cn$ is enough for $\ell\ge1/n$, for large $\ell$ also.
* (1) on $\Omega$: for intervals so short that $\ell<1/n$ the left side is $0$.

*Lemma 2.*
* $\Pr(\Omega^c)$ is smaller than every power, as $n\varepsilon\ge n^{1/3}$ for large $n$.
* $s\ge0$ for all combinations of ends. The binding case is W at both ends, $S(U)-S(L)=1-2\varepsilon$.
* $k\ge1$ on the tallest bin, or it is the only one. $\sup s\le\sup h\le1/\lambda$. The bound $n^m(2Bt)^{m-1}$ and $\mathbb E\lambda^{-2}\le Cn^4$.

*Signs in (2).* I derived $c$ for each end, each tie and each sign, also after $x\mapsto-x$. The only place where an end does harm is W for $(s-f)_-$, as the note says.

*Lemma 3.* The random end $z_J=U$ is harmless. $\int_x^U(f(x)-f)\ge\Delta(x)$ needs only $t\le U$, and $R$, $R_h$ are suprema over all intervals around $x$. For $x>t$ the integral is still nonnegative. For large $n$ the point $t$ is unique, since a monotone last piece has no gap inside the support near its end.

*Lemma 4.* The point $d$ is not random, exists for large $n$, and lies in $(L,U)$ on $\Omega$, since $F>0$ at the start of the flat stretch. I went through these cases:
* a density that vanishes beyond a finite point ($e=\infty$, $t$ inside the support),
* a flat stretch that ends at $e$ or at an inner common end,
* $f(0)>0$ and $f(0)=0$, for both signs,
* one piece that covers $[0,\infty)$, which is the last piece for one sign and, after reflection, for the other one too,
* a first piece $(-\infty,q]$.

(3) holds for $f(e)>0$ too. In the case of $-f$, $f(e)>0$ is right since $f$ is not constant on $J$.

*Lemmas 5 and 6.* All cases for $a$ and $b$. The bound $\min(A,\cdot)$ is applied for each sample, so $\int\min(A,2\varepsilon/u)^2=4\varepsilon A$ holds although $U$ and $A$ are random. $E$ depends on $K$, but $n\to\infty$ comes first. (4) and its integral are right.

*Lemma 7 and Proposition 8.* The limits $8f'^2$ and $4f$ in $L^1$. The generalised dominated convergence is used correctly. Steps 1 to 5 of [L] are local. They need $f$ bounded, and monotone and differentiable with $f'\ne0$ near and at $x$. They use $0$ and $1$ only through "the vertex is not an end", which holds for $L$, $U$ with probability tending to one.

*Section 4.5.* I rederived the harmless case with $L$ and $U$. Convexity gives
$$\beta\,|\Gamma((a',a))|+\alpha\,|\Gamma(I)|\ge\varepsilon(2\alpha+\beta),$$
which is more than is needed. The constant $8$ in $R$ is enough. The count of the other peaks is right, and at most one peak of each kind is left out for W.

*Proposition 9.* Both cases, the order of choice ($c_2$, then $\kappa$), and $\varepsilon/(\kappa\delta)=\delta^\beta/\kappa$. Consequence 1: $\frac{1+2\beta}{2+2\beta}<\frac23$ exactly for $\beta<\frac12$. Consequence 2: the use of Fatou, and that the zones leave every compact set. Consequence 3: the exponents.

*Examples and section 5.* $J<\infty$ by Hölder. All listed examples are in the class. Gamma densities with shape above $\frac32$ or equal to $1$ are right. All rows of the table in section 5 are right as orders. The table in section 7 agrees with risk.csv.

## Numerical checks (own scripts, not in the repository, with a separate program for the string)

The inequalities in sections 4.2, 4.3 and 4.5 hold for every sample, not only for typical ones. So I also used samples that do *not* come from $f$: quantiles distorted at random, or with waves of size about $\varepsilon$. The densities were random and piecewise linear, with up to 7 knots, flat stretches, zeros, one or more pieces, or a power tail, on $[0,\infty)$ and on $\mathbb R$, with all ties. No violations.

| Statement | Checks |
|:--|--:|
| $s\ge0$, tube, mass one, $h-s=k\varepsilon/\lvert I\rvert$, $\sup s\le\sup h$ | 4951 each |
| (2), with the sign of each end | 78708 |
| Lemma 3 (a), and (a) without a zone for W | 15681 and 7572 |
| Lemma 3 (b) | 14328 |
| Lemma 5, last piece and inner zones | 3065 and 1034 |
| $(s-f)_-\le f$ near a W end | 1773 |
| 4.5 (A), (B), the count in (C) | 15383, 2173, 7304 |
| 4.5 (C), harmless peaks | 6 and 94 |
| 4.5 (C), harmless dips | 654 and 765 |

In the last two rows the second number is from a script made for this step. There the inequality displayed above was tested directly. The largest ratio of its right side to its left side was $0.96$, at an end with tie D. Repeated runs with another seed gave no violations.

Risk for the exponential density and $2-2x$ on $[0,\infty)$, $n\le3\cdot10^4$: with D at both ends $0.93,\,0.81,\,0.78$ and $1.01,\,0.84,\,0.83$ for $n=10^3,\,10^4,\,3\cdot10^4$. This agrees with the theorem. It is not strong evidence for the limit.

## Not checked

* The literature: Groeneboom's law, the inequality of Dvoretzky, Kiefer and Wolfowitz, and what is said about Davies and Kovac and about `pmden`.
* The Lean files. I read [L] and its report, and rederived the parts of [L] that the note uses. I did not compare [L] with Lean.
* The simulation `line.py risk` was not run again.
* The "tangent" heuristic in section 5 beyond its orders, and the conjecture for W at ends that are not in $H^1$.
* Harmless peaks were hit about 100 times, dips about 1400 times. By reflection both are the same statement, but peaks alone are still the thinner test.
