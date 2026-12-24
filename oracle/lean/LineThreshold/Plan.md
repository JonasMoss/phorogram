# The $n^{1/3}$ threshold on $\mathbb R$ and $[0,\infty)$: plan for the Lean files

$D=\mathbb R$ or $D=[0,\infty)$, $f$ is a density in $H^1(D)$, $p=f1_D$, $L_*$ is the least loss, and $R=C\int p^{2/3}|p'|^{2/3}$ is its sharp constant. All bins count, also empty ones. *Likely* means with probability tending to one.

**Theorem.** (a) For every $\lambda$ there is $\eta>0$ such that, likely, every histogram with at most $\lambda n^{1/3}$ bins has loss at least $(1+\eta)L_*$. (b) If $f$ is monotone for large $|x|$ and $K_n/n^{1/3}\to\infty$, then for every $\delta>0$, likely, some histogram with at most $K_n$ bins has loss at most $(1+\delta)L_*$. (c) So for monotone tails, $K_n/n^{1/3}\to\infty$ is necessary and sufficient. No moment condition is used.

1. **Setting** (`Basic`). One structure holds what both cases share: $p$ is a square integrable density on $D$, $D$ is closed upwards, $\int_K p'^2<\infty$ on bounded $K\subset D$, and $n^{2/3}\,\mathbb EL_*\to R>0$. The files up to `Enough` use only this.
2. **Lower bound, one window** (`Unit`, `Clip`, `Window`). For $p(u)>0$ and $u<v$ there is a density $\varphi\in H^1[0,1]$ that is a scaled copy of $p$ on $[u,v]$. The samples are coupled with equal counts in the window. A fit is cut at two points near the ends of the window, which adds a bounded number of bins. The theorem on $[0,1]$ then gives the sharp loss on the window, and a loss larger by a fixed amount for at most $\lambda n^{1/3}$ bins.
3. **Lower bound, sum** (`Few`). Finitely many windows cover $R$ up to $\varepsilon$. One of them has the fixed gap, and $\varepsilon$ is smaller than the gap. Also $n^{2/3}L_*\ge R-\varepsilon$ likely, and $n^{2/3}L_*\le R+\varepsilon$ likely, from the mean and the lower bound.
4. **Tail** (`TailKnots`, `Ends`). For $x\ge r$ let $p$ decrease, with $p(x)\le2/x$. Put $w(x)=x^{-1/4}+p(x)^{1/4}$, $m\approx n^{1/3}$, and place the knots $s_0=r<s_1<\cdots$ where $w$ falls by $1/m$. There are at most $3m$ bins, and the last knot is at least $m^4/16$. For each bin $(s_{i+1}-s_i)\,(p(s_i)-p(s_{i+1}))^2\le Cr^{-1/4}m^{-3}$. The noise of a bin is at most $4\sup p/n\le 8/(rn)$. So the scaled mean loss is at most $Cr^{-1/4}$. One last bin of length at least $n$ goes beyond all observations and costs $O(1/n)$, since $\int_s^\infty p^2\le2/s$.
5. **Near $0$** for $D=[0,\infty)$. Bins of length about $n^{-1/3}$ on $[0,l]$ have scaled mean loss at most $2\int_0^lp'^2+8\int_0^lp$.
6. **Upper bound** (`Enough`). In the middle, the chains of `LineRisk` and `HalfRisk` with knots in $d_n\mathbb Z$, $d_n=c\,n^{-1/3}\kappa_n^{-1/2}$ and $\kappa_n=K_n/n^{1/3}$. They have nearly the sharp risk, and at most $n^{1/3}\kappa_n^{1/2}+1$ bins. With the $O(n^{1/3})$ bins of steps 4 and 5 this is at most $K_n$ for large $n$. The excess over $L_*$ is nonnegative with scaled mean at most $\varepsilon$, so Markov's inequality and step 3 give (b). (c) follows from (a), (b) and $L_*>0$ likely.
7. **Final statements** (`Main`).

The dyadic shells of the sketch in `three-intervals.md` are replaced by the knots in step 4.

Estimate before the proofs: 2000 lines. Result: 2400 lines.
