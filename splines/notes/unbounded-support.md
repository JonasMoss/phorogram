# Ordinary histograms on a half-line or the line

The [global quantile extension](fancy-unbounded.md) keeps the two
resolutions, single weight and true boundary correction on an expanding
interval, with regular exterior cells.

The [regular plug-in theorem](regular-unbounded.md) covers both domains
with a sparse implementation and full sample reuse.

See [unified irregular results](unified-irregular.md) for alternatives
to the conditional block estimator below that avoid its summability
conditions.

Kogure's [1989 exposition](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf)
uses a general interval and finite-length cells (p. 237). Theorems 3–4
allow unbounded support, including the Student examples on p. 243.
Theorem 5 on Rule 5 assumes a bounded interval (p. 244).

## Deterministic transfer

Let $D=[0,\infty)$ or $\mathbb R$, and let $f$ be an $H^1(D)$ density.
Allow locally finite grids of bounded intervals. Write
$C=3/(2\sqrt[3]6)$ and $J_E=\int_E|ff'|^{2/3}$.
Hölder gives $J_D\le(\int f)^{2/3}(\int |f'|^2)^{1/3}$.
The sharp limit of $n^{2/3}$ times the infimum MISE is $C J_D$.

Indeed, add $\|f\|_2^2/n$ to the risk. This gives the sum of
$(1+1/n)$ times squared projection bias and $\sum_I p_I/(n|I|)$.
Cutting at the endpoints of a fixed compact core $E$ reduces bias
and increases the second term by at most $2\|f\|_\infty/n$.
Discard the exterior terms for a lower bound. On $E$ of mass $p>0$,
the two terms are those for the conditional density $f/p$ multiplied
by $p^2$ with effective sample size $np$ in the variance term.
The bias prefactor differs by a relative $o(1)$, and rounding $np$
has the same negligible effect. The [bounded result](optimal-placement.md)
after affine rescaling gives $p^2(np)^{-2/3}C p^{-4/3}J_E$ to leading
order, with scaled limit zero if $J_E=0$.
For the upper bound use the bounded oracle in the core and regular
width $n^{-1/3}$ outside. By the interval Poincaré inequality the
exterior scaled risk is at most
$\pi^{-2}\int_{D\setminus E}|f'|^2+\int_{D\setminus E} f$.
Exhaust $D$ by cores after taking the sample-size limits.

## Conditional plug-in transfer

Fix a locally finite tiling by blocks $B_j$ of lengths $L_j>0$.
Let $p_j$ be block mass, $N_j$ its count, and $g_j$ the conditional
density in the original coordinate for positive mass. Fit the bounded
rule to each occupied block after affine scaling, transform back with
the Jacobian, and multiply by $N_j/n$. Empty blocks get zero.
Use one uniform bin for a singleton. The resulting ordinary histogram
has integral one. Conditional on $N_j=m>0$, observations within the
block are iid from $g_j$. Write $R_j(m)$ for the conditional estimator's
MISE in original units and $A_j=\sup_{m\ge1} m^{2/3}R_j(m)$.

**Sufficient condition.** For $f\in H^2(D)$ assume
$$
\sum_{j:p_j>0} p_j (A_j+\|g_j\|_2^2) < \infty .
$$
Then the rule attains the sharp constant $C J_D$.

**Proof.** Decompose the error on each block as
$(N_j/n)(\hat g_j-g_j)+(N_j/n-p_j)g_j$, taking the first term
zero for empty blocks. The second terms together have expected squared
norm at most $\sum p_j\|g_j\|_2^2/n=O(1/n)$.
The scaled expected squared norm of the first term is
$$
E[(N_j/n)^{4/3} N_j^{2/3} R_j(N_j)].
$$
For each fixed block the [bounded theorem](knot-regularization.md)
and bounded convergence give limit $C J_{B_j}$. Since
$(N_j/n)^{4/3}\le N_j/n$, the expectation is bounded by $p_j A_j$.
Dominated convergence and
Cauchy-Schwarz for the cross term finish the proof.

For an exponential density on unit blocks, every conditional density
is identical up to translation, so both bounds are automatic.
For $f(x)=\alpha x^{-\alpha-1}$ on $[1,\infty)$ use blocks
$[2^j,2^{j+1})$, $j\ge0$. After scaling to unit length the conditional
densities are identical, so both $A_j$ and $\|g_j\|_2^2$ scale as
$2^{-j}$. Translating the support gives the Lomax family.

The challenge is to replace the conditional risk envelope by transparent
tail conditions on $f$. Fixed blocks are important here. Estimating
their location and scale from the same data needs a further argument.
