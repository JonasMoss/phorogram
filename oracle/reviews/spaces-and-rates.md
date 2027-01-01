# Review of the spaces and the minimax rates

*Written by an AI agent that did not write the note. No human has read this.*

Read: the sections [What the spaces are like](../explore/which-densities.md#what-the-spaces-are-like) and [Minimax rates](../explore/which-densities.md#minimax-rates) as of commit `22bc6e14`, and the statement of `piece_risk` in Lean. Every claim was redone by hand. No Lean file was built. The sentences on earlier work were not checked.

## Verdict

All rates in the table are right. One proof was false for $p<\frac23$ (1), one lower bound had no valid argument (2), and several conditions were missing. The repairs are in the note.

| Claim | Verdict |
|:--|:--|
| $\lvert f\rvert_p$ is an $L^p$ norm of a slope and grows with $p$ | Correct |
| $p>1$: $W^{1,p}$, reflexive, separable | Correct for $p<\infty$. Hilbert for $p=2$ only in an equivalent norm |
| $p=1$: Banach, not separable | Correct, proof added |
| $p<1$: complete | Correct |
| $p<1$: not locally convex | Correct, but the proof was false for $p<\frac23$ (1) |
| $p<1$: separable or not | Was not said. Not separable for $\frac23\le p<1$, [below](#not-separable). Open for $p<\frac23$ |
| Compact in $L^2$ exactly for $p>\frac23$ | Correct, shorter proof (3) |
| All estimators, upper | Correct for every $p>0$ |
| All estimators, lower | Correct, proofs completed (4, 5) |
| Best bins, upper | Correct. $p<\frac23$ needed its own count |
| Best bins, lower | Correct rates, new proofs (2) |
| Equal bins, upper | Correct for $0<p\le2$ |
| Equal bins, lower | Correct, proofs completed (5) |
| Risk bound with $(M\lvert f\rvert_p)^{2/3}$ | Correct for $n\ge3\max(M,7)$ (6) |
| Size of $C_p$ | At most $C/(p-\frac23)$ for $p\le2$. "Grows like" was too much: only this upper bound is proved |
| One rule has the first column for all $p$ | Correct, also for $p\le\frac23$. It holds for the final rule, too |
| The price of not knowing is a logarithm at $p=\frac23$ only | Correct for the worst case over a class. At a single density it is a different question (Theorem 3) |

The endpoints agree: at $p=1$ both formulas for equal bins give $n^{-1/2}$, at $p=2$ we get $n^{-2/3}$, and at $p=\frac23$ we get $n^{-2/5}$.

## Problems and repairs

1. *Not convex.* Bumps of width $\frac1N$ and height $N^{(1-p)/p}$ do not have $V_p$ of order 1 if $p<\frac23$. The bin $[0,1]$ alone gives $N^{1-3p/2}\to\infty$. With height $N^{1/2}$ for $p<\frac23$ the proof works.
2. *Best bins, lower bound.* "Each piece costs $\frac1n$ or its bias" is true for the mean loss of a fixed bin. Bins chosen after the data can have much less noise. For $p\ge\frac23$ the stretches are not needed: a line has $J>0$, and its limit $CJ$ is a theorem. For $p<\frac23$ the note now uses blocks without observations.
3. *Compactness.* The count of intervals needs $f\le M$ to end, and functions in the unit ball need not be bounded. Equal bins give the proof in one line.
4. *Long intervals.* The text treated only families of intervals of equal length inside the stretch. Mixed lengths, short bins over a jump and bins that reach over the ends are now in the bound (1) of the note. For spikes no distance between them is needed.
5. *Constraints.* All densities in the lower bounds now have mass 1 and stay below $M$, for every $M>1$ and $v>0$. For $M=1$ the class has only the uniform density, so $M>1$ is now assumed. Small $v$ is handled by the height $a$ or the slope $L$, so the class is never too small, but the constants depend on $v$. For equal bins the same $a$ works for all $h$, so a rule cannot escape with wide bins.
6. *`piece_risk`.* It needs $M\le2^s$, $m\le2^s$ and depth at most $m$. The displayed bound had no condition on $n$.
7. *Role of $M$.* The power of $M$ in the bound is not claimed to be right. Without $M$ no estimator is uniformly consistent for $p\le\frac23$. This is now said.

## Not separable

Let $\frac23\le p<1$, and choose $\rho$ with $4\cdot2^{-p}\rho^{1-p}=1$. So $\rho\le\frac1{16}$. Take two patterns $A$ and $B$ of four intervals of length $\rho$ in $[0,1]$. All eight are disjoint, with gaps at least $c>0$ between them and to the ends. For a sequence $\varepsilon\in\{A,B\}^{\mathbb N}$ let $f_\varepsilon$ be the zigzag (up, up, down, up, each by $\frac12$) whose pieces at level $k$ lie in the pattern $\varepsilon_k$. It is constant on the gaps.

* *$V_p(f_\varepsilon)\le C$.* Let $K$ be the Cantor set and $\mu$ its natural measure, so a piece of level $k$ has $\mu=4^{-k}$. Let $f_\varepsilon$ not be constant on $I$, and let $z$ be its value on a gap of $K$ of the lowest level that $I$ meets. So $I$ cannot reach far over this gap, at most about the length of the piece that the gap lies in. Let $I$ reach a distance $r$ over an end of the gap, and let $i$ be the largest level with $r\le c'\rho^i$, or $i=0$ if $r>c'$. Here $c'$ is small and fixed, such that pieces of level $i$ are further apart than $c'\rho^i$. Within this distance $|f_\varepsilon-z|\le C2^{-i}$. Also $I$ contains a piece of level $i+C$ at this end of the gap, so $4^{-i}\le C\mu(I)$. Each side adds at most $C4^{-i}\rho^i$ to $b_I^2$, and $|I|\ge c\rho^i$. Since $1-\frac{3p}2\le0$,
$$b_I^{\,p}|I|^{1-3p/2}\le C\sum_{\text{sides}}2^{-ip}\rho^{ip/2}\rho^{i(1-3p/2)}=C\sum_{\text{sides}}(2^{-p}\rho^{1-p})^i=C\sum_{\text{sides}}4^{-i}\le C\mu(I).$$
  The sum over disjoint $I$ is at most $C$.
* *Distance.* Let $\varepsilon\ne\varepsilon'$ differ first at level $k$. On each of the $4^k$ pieces of $f_\varepsilon$ of level $k$ the function $f_{\varepsilon'}$ is constant, as $A$ and $B$ are disjoint. There $f_\varepsilon$ is a zigzag of height $2^{-k}$ with two flat ends, so $\omega_I\ge c2^{-k}$. Hence $V_p(f_\varepsilon-f_{\varepsilon'})\ge4^kc^p2^{-kp}\rho^{k(1-p)}=c^p$.

There are uncountably many $\varepsilon$, so the space is not separable. $\square$

## Numbers

[Code](spaces-and-rates.py), a few seconds. **Simulation**, only as a check.

* The largest sum over all families on a grid of 3840 points, for $p$ from $0.3$ to $1$ and alternating or random pairs: $V_p/a^p$ is between $0.8$ and $2.0$. The bound (1) gives $5$ to $8$.
* One bump for $p=\frac12$ and $N=8,32,128$: with the old height $V_p=1.8,\ 2.5,\ 3.6$, so it grows. With the new one $1.05,\ 1.07,\ 1.07$, and the average has $1.3,\ 1.8,\ 2.6$.
* The best bins after the data on a stretch with $p=\frac12$, $a=\frac12$: the loss divided by $S$ is $0.29,\ 0.27,\ 0.26,\ 0.23$ for $n=100,\dots,6400$ (20 samples each). The proof gives only the lower bound $0.0002$. Here $a$ is larger than in the note, which that proof allows.
