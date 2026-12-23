# The cross-validated spline, almost surely: paper proof

Status: written before the Lean files, and proved in them. It replaces the sketch in section B of `oracle/notes/next-plan.md`. The statements of the contract do not change.

## Setting

$f\in H^1[0,1]$ is a density, $X_1,X_2,\dots$ are iid from $f$, $T=n^{1/3}$. Candidate $j$ is the kernel $K_j$ of the projection onto continuous linear splines with $2^j$ cells, $0\le j\le\mathrm{top}(n)$, $2^{\mathrm{top}(n)}\le T$. The estimate is $\hat g_j(x)=\frac1n\sum_iK_j(x,X_i)$. The rule $s$ minimizes
$$S_j=\int\hat g_j^2-\frac2{n(n-1)}\sum_{i\ne k}K_j(X_i,X_k).$$
There is no projection onto densities. $L_j=\|\hat g_j-f\|^2$.

**Theorem.** For every measurable rule $s$ that minimizes the score, $n^{2/3}L_{s}\to0$ almost surely.

The proof bounds all candidates at once, so measurability of $s$ is not used, and one null set serves all minimizers (`cvSpline_close_all`).

## Two exact identities (in Lean: `KerData.loss_eq`, `KerData.score_eq`)

Write $P$ for the law of one observation, $\beta_j=\mathbb E\hat g_j-f$, $B_j=\|\beta_j\|^2$ and $M_j=\mathbb EL_j=B_j+v_j/n$. $v_j$ is the mean of the squared norm of the centered column $\bar K_j(\cdot,X)$, so $v_j\le4\cdot2^j$. For $h:\mathbb R\to\mathbb R$ let $A_n(h)=\frac1n\sum h(X_i)-\mathbb Eh$. For $W:\mathbb R^2\to\mathbb R$ let $U_n(W)=\frac1{n(n-1)}\sum_{i\ne k}W(X_i,X_k)$. Then almost surely
$$L_j-M_j=2A_n(K_j^*\beta_j)+\tfrac1nA_n(d_j)+\tfrac{n-1}nU_n(\Gamma_j),$$
$$S_j+c_n-L_j=-2A_n(\beta_j)-2U_n(\Delta_j).$$
$c_n$ does not depend on $j$. $\Gamma_j(s,t)=\langle\bar K_j(\cdot,s),\bar K_j(\cdot,t)\rangle$, $d_j(t)=\Gamma_j(t,t)$, and $\Delta_j$ is $K_j$ centered in both variables. So the diagonal term of the loss is $d_j$, and the factor of the score is exact. $\Gamma_j$ and $\Delta_j$ are degenerate: both means in one variable vanish. With $F=\sup f$ and $G=\int f^2$ Lean already has
$$\mathbb E(K_j^*\beta_j)^2\le FB_j,\quad\mathbb E\beta_j^2\le FB_j,\quad\mathbb E\Gamma_j^2\le Fv_j,\quad\mathbb E\Delta_j^2\le Fv_j,\quad\mathbb Ed_j^2\le(8\cdot2^j+2G)v_j.$$

## The tool: a maximal inequality instead of high moments

Second moments at one $n$ give a failure probability of order $n^{-1/3}$, which is not summable over $n$. The sketch asked for moments of order eight, or for `concentrate`. `concentrate` does not apply: the projection kernel is not local, and candidates with few cells have cells longer than a block. Neither is needed.

For a fixed $j$ the sums $nA_n(h)$ and $n(n-1)U_n(W)$, with $W$ degenerate, are martingales in $n$ along the one infinite sequence. The next observation has mean zero given the past. Doob's inequality for the squares gives, for each $N'$,
$$\Pr\Bigl(\max_{n\le N'}|nA_n(h)|\ge\lambda\Bigr)\le\frac{N'\,\mathbb Eh^2}{\lambda^2},\qquad\Pr\Bigl(\max_{n\le N'}|n(n-1)U_n(W)|\ge\lambda\Bigr)\le\frac{2N'^2\,\mathbb EW^2}{\lambda^2}.$$
So one bound serves all $n$ in $[N,2N]$, and the sum is over $N=2^m$ only.

## One window

Let $N=2^m\ge2$, $t=N^{1/3}$, $\eta=\varepsilon/t^2$, $N'=2N$, $\kappa=1/40$. If $j\le\mathrm{top}(n)$ for some $n\le2N$ then $2^j\le(2N)^{1/3}\le2t$ and $v_j\le8t$. Outside the following events all $n\in[N,2N]$ satisfy
$$|L_j-M_j|\le\tfrac14(M_j+\eta),\qquad|S_j+c_n-M_j|\le\tfrac14(M_j+\eta).\tag{1}$$

| Term | Bound wanted | $\lambda$ | Probability at most |
|---|---|---|---|
| $A_n(K_j^*\beta_j)$, $A_n(\beta_j)$ | $\kappa(B_j+\eta)$ | $\kappa N(B_j+\eta)$ | $\dfrac{2N\,FB_j}{\kappa^2N^2(B_j+\eta)^2}\le\dfrac{2F}{\kappa^2N\eta}=\dfrac{2F}{\kappa^2\varepsilon t}$ |
| $\frac1nA_n(d_j)$ | $\kappa\eta$ | $\kappa N^2\eta$ | $\dfrac{2N(16t+2G)8t}{\kappa^2N^4\eta^2}\le\dfrac{C}{\varepsilon^2t^3}$ |
| $U_n(\Gamma_j)$, $U_n(\Delta_j)$ | $\kappa\eta$ | $\kappa N(N-1)\eta$ | $\dfrac{8N^2\,F\,8t}{\kappa^2N^2(N-1)^2\eta^2}\le\dfrac{256F}{\kappa^2\varepsilon^2t}$ |

The first row uses $B/(B+\eta)^2\le1/\eta$. The sum of the coefficients is $2+1+1+2+2=8$, and $8\kappa\le1/4$. So the failure probability for one $j$ is at most $C_\varepsilon2^{-m/3}$. There are at most $m+2$ values of $j$. Since $\sum_m(m+2)2^{-m/3}<\infty$, the lemma of Borel and Cantelli gives: almost surely (1) holds for all large $n$ and all $j\le\mathrm{top}(n)$, with $\eta\le2\varepsilon n^{-2/3}$.

## Conclusion

By (1) and `selection_bound` with $U=0$, for each candidate $k$,
$$L_s\le4M_k+2\eta.$$
Fix $a$ and take $2^k=2^{\mathrm{top}(n)-a}$. Then $n^{2/3}B_k\to0$, because the interpolation error times the square of the number of cells tends to zero (`nodal_error`), and $n^{2/3}v_k/n\le4\cdot2^{-a}$. So $\limsup n^{2/3}L_s\le16\cdot2^{-a}+4\varepsilon$ almost surely. Let $a\to\infty$ and $\varepsilon\to0$ along sequences. $\square$

## The rule

Take $(s,B)$ from `exists_fittedRule`. The histogram $B_n$ is within $n^{-3}$ of the best fit to the spline $\hat g$.

* *Count and contents.* `cvSpline_ae` with $\tau_n=n^{-3}$ and the theorem. For the count of the uniform density use `pilot_count_ae`, which has no condition on $f$.
* *Loss.* By the triangle inequality in $L^2$, for every partition $C$,
$$\sqrt{L_f(B)}\le\sqrt{L_{\hat g}(B)}+\|\hat g-f\|\le\sqrt{L_{\hat g}(C)+n^{-3}}+\|\hat g-f\|\le\sqrt{L_f(C)}+n^{-3/2}+2\|\hat g-f\|.$$
So $T\sqrt{L_f(B)}\le T\sqrt{L_*}+o(1)$, and $T\sqrt{L_*}$ converges by `oracle_loss_ae`. Also $L_f(B)\ge L_*$. Square.

## Files

| File | Content |
|---|---|
| `Maximal` | Doob's inequality for a martingale of the first $n$ observations |
| `Walks` | the two martingales and their second moments |
| `Window` | the table above, for one kernel |
| `Close` | Borel and Cantelli, `cvSpline_close_all`, `cvSpline_close_ae` |
| `Rule` | `data_driven_ae` |
