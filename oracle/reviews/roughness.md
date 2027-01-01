# Review of the entry on rough densities

*Written by an AI agent that did not write the entry. No human has read this.*

Read: [the entry](../entries/roughness.md) as of commit `8f1677d1`, the notes it summarizes ([square](../explore/square.md), [which densities](../explore/which-densities.md), [the rule](../explore/rule-for-rough-densities.md)) and [`Final.lean`](../lean/RoughRisk/Final.lean) with its definitions. The proof of Theorem 4 was redone by hand. The other results were compared with their notes, not proved again. No numbers were computed and Lean was not run.

## Verdict

Theorem 4 holds as stated. Its proof left out one case, which is now added.

| Claim | Verdict |
|:--|:--|
| Theorem 4, $J=\infty$, both limits | Correct. $f\notin L^2$ was not treated (1) |
| Theorem 4, $J<\infty$ gives (A) for $f^2$ | Correct. **Gap** at cuts and poles, repaired (2) |
| $J<\infty$, $L^4$, $\mathcal F$ agree if polynomially bounded | Correct. Two cases were too short (3) |
| Examples of polynomially bounded structures | "Closed intervals" must be bounded, or $\sin$ on $[0,\infty)$ would count |
| Beta: $a,b>\frac34$ | Correct |
| $x^{-1/4}/\log\frac1x$ | Correct. A second example was added (4) |
| Theorem 1, Theorem 2, case $p=\frac23$, Lemma 3 | Agree with the notes and with Lean (5) |
| Table of classes | Correct. The example with $0.3$ needs $p<\frac{10}7$ |
| Table of rates | Correct. "One width for the class" was missing |
| Notes below the first table | Two lines had $V_p(f)$ where $V_p(f^2)$ was meant. The Banach spaces are spaces of $f^2$, not of $f$ |
| Figure: nesting and examples | Correct |
| Largest class | Correct. The condition for the limit is for bins before the data and needs a slope and $J<\infty$ |
| Why $p=\frac23$ | Correct as ideas. The Sobolev sentence was not true as a statement on functions, replaced (6) |
| Near the border | Numbers correct. The rate is a heuristic, which was not said |
| The answer | "Densities given by a formula" was too wide, since $\sin\frac1x$ is a formula. Now "tame" |

## Problems and repairs

1. *$J=\infty$.* The lower bound before the data drops $\frac1n\int f^2$, so it needs $f\in L^2$. If $f\notin L^2$, every histogram has infinite loss and both limits are $\infty$. $L^4$ is not needed: on the set where $f>0$ and $f+|f'|\le R$ the proof uses only the slope, $f\in L^1$ and, before the data, $f\in L^2$.
2. *Intervals across a cut or a pole.* The proof looked at each side of a pole alone. One interval can cross it. The other steps give $g=f^2\in L^2$, so its term is at most $(\int_Ig^2)^{1/3}$. This is finite and goes to $0$ with $|I|$. There are finitely many cuts, so nothing else is needed, also with poles on both sides. The cut that splits off the short end at the pole is of the same kind.
    * The words "up to the finitely many $j$ away from the pole" were not needed. $|g'|$ is monotone on the whole piece and unbounded at the pole, so it falls on the whole piece.
3. *Polynomially bounded.*
    * *$f\to\infty$ slower than every power* cannot occur: $f\sim cx^r$ with $r\ge0$ is bounded.
    * *$f$ bounded, $f'$ unbounded.* On a monotone piece $\int(f|f'|)^{2/3}\le M^{2/3}(\int|f'|)^{2/3}\le M^{4/3}$.
    * *$f'\sim crx^{r-1}$* for $r<0$ follows from the theorem for $f'$: if $f'\sim dx^s$, then $s<-1$, since $f$ has a power as its pole, and integration gives $s=r-1$ and $d=cr$.
4. *Logarithms.* For $f$ like $x^{-1/4}(\log\frac1x)^{-s}$, $J<\infty$ means $s>\frac34$ and $f\in L^4$ means $s>\frac14$. So $s=\frac12$ has $f\in L^4$ and $J=\infty$. For tame $f$ the order is always $\mathcal F$, then $J<\infty$, then $L^4$.
5. *Lean.* `rough_rule` is for bounded $f$ and the roughness of $f$, not of $f^2$. So it is a part of Theorem 1, and not all of its case of bounded $f$: bumps of height $\frac1i$ with zeros between have $V_1(f)=\infty$ and $V_1(f^2)<\infty$. The entry now says so.
6. *Sobolev.* For $p<1$ "one derivative in $L^p$" says nothing without $V_p$, and $V_p<\infty$ gives $f\in L^2$ for every $p$, by the interval $[0,1]$. What changes at $\frac23$ is compactness in $L^2$.

## Sources

* The theorem of Miller: *Exponentiation is hard to avoid*, Proc. Amer. Math. Soc. 122 (1994), 257 to 259, [doi](https://doi.org/10.1090/S0002-9939-1994-1195484-5). The abstract at Crossref and OpenAlex has the statement: in a polynomially bounded o-minimal expansion of the real field, each definable $f$ that is not zero near $\infty$ has $f(x)/x^r\to c\ne0$ for some $r$. The page at ams.org did not open, and the paper was not read.
* That powers and analytic functions on bounded closed intervals together give a polynomially bounded structure is cited from memory: Miller, *Expansions of the real field with power functions*, Ann. Pure Appl. Logic 68 (1994), 79 to 94. Crossref confirms only that the paper exists.

## Not checked by anyone else

This reviewer wrote the step for intervals across a cut, the case $f\notin L^2$ and the example $s=\frac12$.
