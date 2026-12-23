# Sharp risk on the half-line: plan for the Lean files

$f$ is a density in $H^1[0,\infty)$ with $f(0)>0$ allowed, $p=f1_{[0,\infty)}$, and $n$ is the sample size. The line needs `LineH1`, which $p$ is not, since it jumps at $0$. So statements are proved on windows and moved.

1. **Extend.** If $0\le a\le b$ and the mass near $[a,b]$ is at most one, there is a density $F\in H^1(\mathbb R)$ with $F=f$ on $[a,b]$: $f(\max(0,x))$ times a trapezoid, plus a multiple of a tent far to the right.
2. **Couple.** Two laws that agree on a window up to an affine map have a coupling with equal counts in the window. Used for $p\to F$, and for $p\to$ the density $\varphi$ on $[0,1]$.
3. **Lower bound.** `copy_block_compare` is applied with $F$, one block at a time. The result is a variable $Z$ with $Z\le\int_{\alpha}^{2\alpha}(H-p)^2$ for every fit at once, and $n^{2/3}\,\mathbb EZ\ge C\int_\alpha^{2\alpha}(f|f'|)^{2/3}-\varepsilon$. The windows $[2^ja,2^{j+1}a]$, $j<m$, are added. Bins may cross the ends of the windows.
4. **Upper bound.** Middle: `middle_limit` for $F$ on $[a,L]$. Near $0$: bins of length about $2n^{-1/3}$ from the forced knot $0$ to $a$. Tail: the same on the right of $L$. The bins outside $[a,L]$ cost at most $C\big(\int_{[0,2a]\cup[L/2,\infty)}f'^2+f\big)n^{-2/3}$.
5. **Measurability.** Rounding knots down to multiples of $1/(m+1)$ keeps $0$ and, for large $m$, the bin of each observation. So countably many fits suffice, a near fit can be chosen measurably, and the oracle loss is measurable.
6. **Risk and knots.** One error for all fine knot sets and all fits to an accurate pilot.
7. **Rule.** The reflected, cross-validated kernel estimate of `KernelCv` as pilot, and the measurable near fit of step 5.

Estimate before the proofs, without step 7: 1300 lines.
