# Referee report on taut-string-limit.md

*Written by an AI agent, a different one from the author of the note. No human has checked it. Version read: commit 9f45922.*

## Verdict

| Statement | Verdict |
|---|---|
| Theorem, for $h$ and for $s$ | Correct. It follows from what is proved. |
| Remark 1 (total variation) | Correct. |
| Remarks 2, 3 | Correct. |
| Remark 4 and the last paragraph of section 7 | Say more than the simulation shows (issue 1). |
| (N), (S), (1), Lemma 1 | Correct. |
| (2), Lemmas 2 and 3 | Correct. |
| Lemmas 4 and 5, uniform density | Correct. |
| Proposition 6, steps 1 to 5 | Correct. One clause is missing in step 5 (issue 4). |
| Section 6 | Correct. A convention is missing for the uniform density (issue 2). |

I found no wrong step, and no density or sequence $\varepsilon_n$ in the class for which the theorem fails. All issues are minor.

## Issues

**1. (Minor, claim too strong) Remark 4 and section 7, $\varepsilon=Kn^{-2/3}$.** "For $\varepsilon=Kn^{-2/3}$ the constant is larger than $G$ in simulations" is supported for $K=\frac12$ and $K=1$ only. At $n=10^6$ the values for $K=2,4,8$ are $0.69$, $0.69$, $0.72$ with standard error $0.01$ and still fall. They look like the columns with $n^{-1/2}$, for which the limit is $G$. For $K=1$ the effect is mostly in $h$: the file limit.csv has $1.11$ for $h$ and $0.71$ for $s$. *Repair:* "for $K\le1$ the histogram has a larger constant in simulations", and say that nothing can be read off for $K\ge2$.

**2. (Minor gap) The uniform density in section 6.** Pieces are defined for non-constant $f$ only, and section 4 treats the uniform density for $s$ only. Section 6 needs a piece for (C). *Repair:* for $f=1$ let $[0,1]$ be the only piece, and count it as nonincreasing and nondecreasing. Then every peak and every dip in (B), except in the first and last bin, falls under the first case of (C), as $k(a',a,b)=0$. The two end bins contribute at most $C\varepsilon\,\mathbb E\sup_xR(x)=O(n^{-1/2})\,O(n^{\kappa-1/3})$.

**3. (Minor gap) The reflection $(S,F_n,f)\mapsto(-S,-F_n,-f)$.** "They keep all assumptions that are used" is true, but the reader has to find out why. After it $f$ is not a density, $F_n$ decreases, and the walls have the left limits on the other side. *Repair:* add that the proofs use only: $f$ is monotone on the piece, bounds on $|f'|$ and on the oscillation of $f$, the bounds for $|\Gamma(J)|$ over intervals $J$ with any ends, and (2). The change of the left limits changes only which ends of $J$ are open. Positivity of $f$, $s$ and the mass of $F_n$ is never used.

**4. (Minor gap) Step 5, $K\to\infty$.** It should be said why the slope on $[-K,K]$ converges. *Repair:* since $Y(t)/|t|\to-\infty$, almost surely the least concave majorants of $Y$ on $[-K,K]$ and on $\mathbb R$ agree near $0$ for all large $K$. The order of the limits is $n\to\infty$ for fixed $K$, then $K\to\infty$.

**5. (Minor, presentation) The slope $s$ is not in the table.** The theorem also covers $s$, and there the convergence is much slower. For $\varepsilon=n^{-1/2}$ limit.csv has $1.65,\,1.43,\,1.24,\,1.10$ for $n=10^3,\dots,10^6$. This does not contradict the theorem: at a smooth mode Lemma 4 allows an excess of order $n^{2/3}\varepsilon M\approx n^{-1/6}$. *Repair:* add one row or one sentence.

**6. (Minor, scope) The link with taut-string.md.** There $F_n$ is linear between the observations, the string is tied at $X_{(1)}$ and $X_{(n)}$, and the tube of `pmden` is chosen from the data. Here $F_n$ is the step function, the string is tied at $(0,0)$ and $(1,1)$, and $\varepsilon_n$ is not random. So "the taut string has the same limit" in section 2 of that note is proved for the version of this note only. *Repair:* one sentence there.

**7. (Typo) Section 6, last paragraph.** "Each end of a piece is in at most two of them" should be "is in the interior of at most two of the intervals $[a',b']$". A common end can also be an end point of such an interval.

### Optional remarks

**8. The upper condition cannot be weakened to a smaller power.** For $\varepsilon_n=n^{-\gamma}$ with $\gamma<\frac12$ the theorem is false for some $f$ in the class. Sketch: let $f=c-|x-m|^a$ near $m$ with $a>\frac12$, so $f\in H^1$. The noise is of smaller order than $\varepsilon$, and the bin at the mode has length of order $\varepsilon^{1/(1+a)}$. On it $f$ varies by order $\varepsilon^{a/(1+a)}$. So the loss of $h$ is at least of order $\varepsilon^{(1+2a)/(1+a)}$. The exponent tends to $\frac43$ as $a\to\frac12$, and $n^{2/3}\varepsilon^{4/3}\to\infty$. My simulation with $a=0.55$, $\varepsilon=n^{-0.4}$ has $2.9$ at $n=10^5$ and $3.6$ at $n=10^6$ in place of $0.664$.

**9. The ends can converge more slowly than the mode.** If $f$ is monotone with slope $\pm\theta\ne0$ at an end of $[0,1]$, a computation without noise gives an end bin of length $(2\varepsilon/\theta)^{1/2}$ and loss $(2\varepsilon)^{3/2}\theta^{1/2}/12$. For $\varepsilon=n^{-1/2}$ the relative excess is of order $n^{-1/12}$. The example $1+0.8\cos2\pi x$ has slope $0$ at both ends and does not show this.

## What I rederived

*String and Remark 1.* The lower region has its corners at $(X_i,F_n(X_i)-\varepsilon)$ and the upper one at $(X_i,F_n(X_i-)+\varepsilon)$, so the walls and the two kinds of vertices are right. At a jump of $g$ with $g(x)=g(x+)$ the formula $\int g\,dH=-\int H\,dg$ needs $H(x-)$, and with $g(x)=g(x-)$ it needs $H(x)$. This is what the note uses. Equality for $s$ is right. The bound even gives that the criterion at $g$ exceeds that at $s$ by at least $\frac12\int(g-s)^2$.

*$h$ is a histogram.* I checked the four types of inner bins. With an upper vertex counted on the right and a lower one on the left, $S(b)-S(a)=N_I/n-k\varepsilon$ with $k=2,-2,0,0$, and $k=\pm1$ in the first and last bin, $k=0$ if there is one bin only. The slopes on both sides of a vertex are different, so "taller" has a meaning. Every observation is counted once, and the total mass is one.

*Noise.* (N): given $N$, $|\Gamma(J)|\le2\frac Nn\sup|\cdot|+|\frac Nn-\pi|$. The bound for $\mathbb E|N-n\pi|^p$ needs $n\ell\ge1$, which is assumed. (S): $|\Gamma(J)|\le\max(N/n,\pi)$ and $\pi\le2B/n$, so $N\ge n\varepsilon/4$. For $m>k$ the sum over dyadic $\ell\le1/n$ of $\ell^{-k}(2Bn\ell)^m/m!$ is at most $Cn^k(2B)^m/m!$, and $m\ge\omega n^{1/3}/8$. This covers all uses: weights $\ell^{-p}$ in Lemma 1, $\ell^{-1}$ in the union bounds. (1) holds with $2$ in place of $8$. The constant $8$ is needed in (A) and (C), where it is just enough. The crossover $\ell=\varepsilon^2n$ and both rates in Lemma 1 are right.

*(2), Lemmas 2 and 3.* All terms of $c$ are right, also for $y=0$ and $z=1$. Not plain means $b>q$ or $b=1$, together with $\Delta(x)<3\varepsilon$, so $q\le b$ in (b). In (a), $c\le-1$ for $y=a$, $z=b<1$, also for $a=0$. The cases in the proof of Lemma 3 are complete: if $q=1$ and $x$ is not plain, then $b=1$. For $q<1$, $d'$ is interior to the next piece, so $b<d'$ gives $b<1$. For large $n$, $d$ is not an end of $J$. The bound $M_1\le(9\eta\varepsilon)^{1/3}$ is right and holds for flat ends of any length, since the length of $[d,q]$ does not enter. Zeros of $f$ play no role. At $x=d$ the event "plain" holds for every sample, so Lemma 2 (a) can be used there.

*Lemmas 4 and 5.* $\int_0^\infty\min(A,2\varepsilon/t)^2dt=4\varepsilon A$. The hypothesis $\varepsilon=O(n^{-1/2})$ enters here, in $M$, and in (B) of section 6, and nowhere else. $\operatorname{osc}_h\le2h\mu$ holds for the centred maximal function. Both cases $1+\mu\le n$ and $1+\mu>n$ are right, and $(1+\mu)^{2/3}$ is integrable on $[0,1]$.

*Proposition 6.* The identity for $k$ and (4) are right: the error of the bracket is at most $\frac{4\theta}{100}\max(\alpha,\beta)$. In (5) one gets more, $2\varepsilon$ in place of $\varepsilon$, when $\alpha<\delta$. If $\alpha\le\beta$ and $\alpha=\delta$, then $\beta=\delta$, so case A is complete. In case B both $\alpha,\beta<\delta$ for large $n$. The sums are of order $\omega^{-3p/4}$ and $\omega^{-6}$ and need nothing but $\omega\to\infty$, however slowly. Numerically, $\omega^3$ times the first sum ($p=4$) and $\omega^6$ times the second one are constant to $0.5\%$ for $\omega$ from $1$ to $10^4$. Step 3 uses (4) with $|c-x|\le\ell/2$, as needed. In step 4 both inequalities hold: $S\ge\widehat F-\varepsilon$ since $S$ is concave on $V$, and $\widehat F-\varepsilon\ge S$ on the bin since $\widehat F$ lies above its chord.

*Constant.* For $aW(t)-bt^2$ the slope at $0$ of the majorant has the law of $2a^{2/3}b^{1/3}Z$. With $a=\sqrt f$, $b=\theta/2$ this is $(4f\theta)^{1/3}Z$. My own integration of Groeneboom's formula (inverse Airy function on the imaginary axis) gives mass $1.000000$, $\operatorname{Var}Z=0.26356$ and $G=0.66413$. The fourth moments make the squares uniformly integrable, and for large $n$ the events $P^\pm$ are certain at such $x$.

*Section 6.* (6), $T_I\le2Q$ and the bound for $\mathbb EQ$ are right. In (C) one gets $\beta|\Gamma([a',a])|+\alpha|\Gamma(I)|\ge\varepsilon(\alpha+\beta)+\varepsilon\alpha$, more than is claimed. The reflection $x\mapsto1-x$ maps peaks to peaks and exchanges $a'$ and $b'$. If neither case of (C) holds, $[a',b']$ is not in one piece. $b_1'\le a_2<b_2\le a_3'$ is right, as $a_2$ is an upper and $b_2$ a lower vertex.

*Hypotheses.* $n^{2/3}\varepsilon_n\to\infty$ is used for $\mathbb E\int R^2=o(n^{-2/3})$ and in step 2. The finite number of pieces is used in Lemma 4 and in the count of section 6. I do not know if it is needed. $\varepsilon_n>1/n$ follows from the first condition for large $n$.

## Numerical checks (own scripts, not in the repository; the string is computed with string01.c)

* **Inequalities, sample by sample.** Eight densities: two decreasing lines (one with $f(1)=0$), a cusp up and a cusp down with exponent $0.55$, one with zeros and flat stretches, one with a gap, one with six pieces, and the uniform. $n$ from $60$ to $1500$, $\varepsilon n^{2/3}$ from $0.5$ to $3$. All signs and both reflections. No violations.

| Statement | Checks |
|---|---|
| tube, side of the vertices | $458400$, $8149$ |
| total mass one, $h-s=k\varepsilon/\lvert I\rvert$ | $848$, $8997$ |
| (2) | $18844$ |
| Lemma 2 (a), (b) | $7946$, $10898$ |
| Lemma 3 (explicit bound) | $5972$ |
| uniform: $\lvert s-1\rvert\le R$ | $20353$ |
| section 6, (A) | $2933$ |
| section 6, (C), harmless peaks and dips | $7$ |
| section 6, (C), count | $436$ |

The harmless case of (C) is rare, so seven checks say little. That step rests on the proof.
* **Remark 1.** $60000$ random competitors for $200$ samples: the criterion is never below that of $s$ plus $\frac12\int(g-s)^2$.
* **The limit.** $n^{2/3}\,\mathbb E(\text{loss of }h)/\int(f|f'|)^{2/3}$, with $120$, $40$, $10$ samples and standard errors $0.01$ to $0.05$:

| Density | $\varepsilon n^{2/3}=\sqrt{\log n}$: $n=10^4$ | $10^5$ | $10^6$ | $\varepsilon=n^{-1/2}$: $10^4$ | $10^5$ | $10^6$ |
|---|---|---|---|---|---|---|
| $1.5-x$ | 0.75 | 0.70 | 0.68 | 0.83 | 0.78 | 0.79 |
| $2-2x$ | 0.75 | 0.72 | 0.71 | 0.83 | 0.80 | 0.80 |
| cusp up at $0.4$ | 0.85 | 0.82 | 0.76 | 1.02 | 1.02 | 1.10 |
| cusp down at $0.4$ | 0.95 | 0.85 | 0.77 | 1.16 | 1.18 | 1.11 |
| flat stretches, zeros | 0.82 | 0.76 | 0.72 | 0.77 | 0.70 | 0.68 |
| gap | 0.92 | 0.85 | 0.81 | 1.00 | 0.96 | 0.89 |

For the uniform density $n^{2/3}\,\mathbb E(\text{loss of }h)$ is $0.28,\,0.24,\,0.21$ and $0.12,\,0.04,\,0.01$. For slowly growing $\varepsilon n^{2/3}$ all rows fall towards the limit. For $\varepsilon=n^{-1/2}$ the cusps show no convergence at these $n$. This agrees with the theorem and does not support it: for exponent $a=0.55$ the excess is of order $n^{2/3}\varepsilon^{(1+2a)/(1+a)}=n^{-0.011}$, so it cannot be seen at any $n$ in reach.

## Not verified

* I did not open the papers. The law of the slope of the majorant (Groeneboom 1985) and the inequality of Dvoretzky, Kiefer and Wolfowitz are taken as known.
* The oracle's limit $C\int(f|f'|)^{2/3}$ and $C\approx0.22$ are from other notes. I did not check them here.
* I did not rerun limit.R. I compared the table of section 7 with limit.csv, and it agrees.
* Issues 8 and 9 are sketches, not proofs.
