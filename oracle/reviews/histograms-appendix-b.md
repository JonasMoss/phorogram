# Second reading of Appendix B of the risk paper

*By an AI agent.* Read: Appendix B (`cvproof`) of [histograms.tex](../note/histograms.tex), the proof of Theorem 2 and the remark on fixed bandwidths. Not read as a referee: Appendix A, from which Theorem 2 takes the limit on the grid.

**Verdict: correct.** All constants were derived again. No change is necessary.

| Step | Result |
|---|---|
| Identity (`cverror`) | Right, also the sign of $2(P_n-P)f$. |
| $\mathbb ER_b^2\le c_fM_b/n$ | Right with $c_f=4F$. The two parts are uncorrelated. Needs $n\ge2$. |
| (`cvmean`) | Right. $1/(2\sqrt\pi)\approx0.282$ lies between $\frac14$ and $1$, and $\lVert a_b\rVert^2\le F$. |
| $\mathbb EE_b^2\le c_fM_b/n$ | Right. The diagonal part uses $1/n^2\le M_b/n$, which is where $b\le1$ enters. |
| All bandwidths at once | $\sqrt{ZM}\le M/24+6Z$ is exact. The chain gives $M_{\hat b}\le9M_{b_*}+8F/n+288Z$ and a factor $1.125+0.75=1.875\le2$ at the end. |
| Bias $o(b^2)$ | Right, from $(1-e^{-u})^2\le u\min(1,u)$ with $u=b^2\xi^2/2$. |
| Best bandwidth, Theorem 2 | Right. The limit superior of $n^{2/3}\mathbb E\lVert g_{\hat b}-f\rVert^2$ is at most $2/t$ for each $t$. |
| Fixed bandwidths | Right: $2s/5>2/3$ iff $s>5/3$, and $s>1$ for $n^{-1/3}\log(en)$. |

**Numerical check** ([script](histograms-appendix-b-check.py), 20 seconds): a mixture of two normals, $n=20$ and $200$. The identity holds to $5\cdot10^{-16}$ on every sample. The bounds on the moments and on $M_{\hat b}$ hold, the last on every sample.

**The study uses the same rule.** `sim/bd/cv.R` minimizes the same criterion over the same bandwidths. For $n=65536$ the data are rounded for the score, as the supplement says.

**Optional edits** (all three are now in the paper)

1. Say $n\ge2$ in Section 3, since (`cv`) divides by $n-1$.
2. The bandwidths $[1/n,1]$ depend on the unit of $x$. The theorem holds in every unit, but in practice the data should be on a scale near one. One sentence would do.
3. Before the last display, "using $2|R_{\hat b}|\le M_{\hat b}/12+12Z$ once more" would save the reader a step.
