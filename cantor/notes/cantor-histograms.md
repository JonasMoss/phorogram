# Cantor histograms and the approximation power of translated staircases

Research handoff · Jonas Moss · 19 December 2026

**Working question.** How well can one estimate a perfectly smooth density using a linear combination of translates of a single continuous function whose derivative is zero almost everywhere?

The main experiment uses the ordinary Cantor staircase on $[0,1]$. Allow both orientations, real coefficients and an intercept. No free scale parameter, extra polynomial, integrated generator or arbitrary change of coordinates. We can choose the knots. The statistical estimator is empirical least squares, ideally constrained to be a density.

**Start with §§1–5.** The headline problem is the optimal free-knot error for a straight line. The main constructive result to audit is §5, a proposed *deterministic* multiscale upper bound uniform over the $H^2$ ball. This strengthens the randomized proof outline in the conversation. The basic statistical application is §6. Sections 7–10 cover the very different behavior of other knot placements. Sections 11–13 collect alternative constructions and Brownian motion. Sections 14–16 give a computational plan, a correction log and a reading list.

This is a research notebook written to be split up in a repository. It contains original derivations and conjectures. No claim of priority or independent proof review is intended.

## 1. Status, notation and decisions

### 1.1 How to read the status labels

- **Derived** means an argument is supplied here, conditional on standard results stated or cited. Recheck before publication.
- **Candidate** means the argument is sufficiently specific to audit. Its use downstream is conditional on that audit.
- **Sketch** flags a missing technical step or a proof deliberately left short.
- **Open** marks a question, including proposed rates for which no matching lower bound is available.

| ID | Statement | Status |
|---|---|---|
| A | Universal $L^2$ density of one-sided translates iff the generator starts immediately | Derived, §2 |
| B | On triadic grids, exact characterization and saturation at order one for all biases and both directions | Derived, §3 |
| C | The line admits two-sided approximations with root error $O(m^{-1-d/2})$ and bounded coefficient mass | Derived, §4 |
| D | A common deterministic design of $O(m)$ original knots achieves $O(m^{-1-d/2})$ uniformly on $H^2$ | New candidate proof, §5 |
| E | Minimax performance on Hölder balls up to smoothness one on triadic grids | Derived, §6 |
| F | Polynomial upper bounds for arbitrary grids and both directions when $p\ne 1/2$ | Candidate, §§7–8 |
| G | Random one-sided knots have a sharp logarithmic $H^1$ rate for $p<1/2$ and a stretched exponential in $\sqrt{\log m}$ for $p=1/2$ | Candidate, §9 |
| H | Random two-sided fair knots have a slow worst-case $H^1$ rate despite fast approximation of the line by stratification | Candidate, §9 |
| I | One-sided equispaced grids with $3\nmid m$ have no positive algebraic order | Open, §10 |
| J | Integrating the base space $r$ times on triadic grids gives exact order $r+1$ | Derived, §11 |
| K | Brownian and absolute Brownian translates have logarithmic obstructions on fixed quasi-uniform designs | Candidate, §13 |
| L | Exact oracle exponents for the line and for the $H^2$ ball | Open |

### 1.2 Definitions

Let $K$ be the middle-thirds Cantor set. For $0<p<1$ write $q=1-p$ and

$$
Y_p=\sum_{\ell\ge1}2B_\ell 3^{-\ell},\qquad
\Pr(B_\ell=0)=p,\quad \Pr(B_\ell=1)=q,
$$

with independent digits. Write $\mu_p=\mathcal L(Y_p)$ and $C_p(x)=\Pr(Y_p\le x)$. Use $C_p=0$ to the left of 0 and $C_p=1$ to the right of 1. At $p=1/2$ drop the subscript and put

$$
d=\frac{\log 2}{\log 3}=0.63092975\ldots,\qquad
s_* = 1+\frac d2=1.31546488\ldots.
$$

The fair CDF is $d$-Hölder. One proof covers a short interval by at most a constant number of level-$k$ cells of comparable length, each carrying at most $2^{-k}$ mass. All the $C_p$ are increasing in the weak sense, continuous, constant on the same complementary intervals of $K$, and singular. Reflection gives $C_p(1-x)=1-C_q(x)$.

Let $\tau=(0=t_0<\cdots<t_m=1)$, $h=\max_j(t_{j+1}-t_j)$. Write

$$
V_p^+(\tau)=\operatorname{span}\{1,C_p(x-t_j):0\le j<m\},
$$

$$
V_p^\pm(\tau)=V_p^+(\tau)+
\operatorname{span}\{C_p(t_j-x):1\le j\le m\}.
$$

All errors are on $[0,1]$ with Lebesgue measure unless explicitly specified. The bin count, knot count and dimension can differ. Rate statements count $m$ up to constant factors. A reflected and a forward coefficient at the same location are allowed. Adding unused knots is harmless. At fair bias $C(1-x)=1-C(x)$, so drop one redundant endpoint column in numerical work.

Each finite approximant is continuous, of bounded variation and locally constant off a finite union of shifted or reflected copies of $K$. Its ordinary derivative vanishes almost everywhere. Its distributional derivative is a signed sum of singular continuous measures. The density being estimated is the function itself.

### 1.3 Keep the quantifiers visible

Write $E(f,V)=\inf_{g\in V}\|f-g\|_2$ and $E_{\mathcal D}(f,V)=E(f,V\cap\mathcal D)$, with $\mathcal D$ the nonnegative unit-integral functions in $L^2$. For a class $\mathcal F$ the following are different problems.

| Quantity | Meaning |
|---|---|
| $E(f,V(\tau_m))$ | Fixed target and specified grid |
| $\sup_{f\in\mathcal F}\inf_\tau E(f,V(\tau))$ | Oracle knots can depend on $f$ |
| $\inf_\tau\sup_{f\in\mathcal F} E(f,V(\tau))$ | One design for the entire class |
| $\sup_f\mathbb E_\tau E(f,V(\tau))^2$ | Random design independent of the target, averaged risk |
| $\mathbb E_\tau\sup_f E(f,V(\tau))^2$ | Adversary sees the random design |
| $\sup_{\tau:\,\mathrm{mesh}(\tau)\le h}\sup_f E(f,V(\tau))$ | Uniform mesh guarantee |

The word *rate* refers to root $L^2$ approximation error unless the display says MISE or squared error. A lower bound on $E$ also holds for $E_{\mathcal D}$. An upper bound need not. Oracle knots are a benchmark. Selecting knots from the same statistical sample requires its own estimation analysis.

## 2. Why translates are a reasonable starting point

The generator $\phi(x)=\mathbf 1\{x\ge0\}$ gives ordinary irregular histograms. Its coefficients in the translate representation are jumps. Differences manufacture localized boxes. The generator $x_+$ gives piecewise linear splines after adding the intercept. Truncated powers require the appropriate initial polynomial terms. This led to the question of how much is special to powers.

### A. Universal approximation from the left

For $\phi\in L^2[0,1]$ extend by zero to the left. The spans of $\phi(x-t_j)$ along **every** sequence of meshes tending to zero approximate every $L^2$ function iff

$$
\int_0^\epsilon |\phi(t)|^2\,dt>0\quad\text{for every }0<\epsilon\le1.
$$

If this condition fails all translates vanish on an initial interval. An intercept leaves only constants there. Conversely, if $v$ is orthogonal to all continuum translates, then $\int_t^1 v(x)\phi(x-t)\,dx=0$ for every $t$. Reflect $v$ about $1/2$, extend by zero and apply Titchmarsh's convolution theorem. The left endpoint of the essential support of a convolution adds, so the reflected $v$ vanishes before 1. Finite combinations of continuum translates are dense. Replace each of their finitely many locations by a nearest available knot and use continuity of translation in $L^2$. Nested grids are unnecessary.

This proves consistency of unconstrained approximation only. It gives no rate, numerical stability or control of the positive cone.

The construction uses a fixed shape shifted by $t_j$. The stationary spaces generated by $\phi(mx-j)$ introduce a second operation. Positive homogeneous powers hide the difference, whereas the Cantor example makes it crucial. Every contracted function below must be paid for in original translates.

## 3. Exact triadic algebra and the first-order ceiling

### B1. The elementary cancellation

For $0\le x\le1$,

$$
\boxed{C(3x)=2C(x)-2C(x-2/3).}
$$

Both copies must carry the factor 2. On the final third each rises by 1 after scaling. Their difference stays 1. On the initial third the identity follows from self-similarity. The biased version is

$$
C_p(3x)=p^{-1}C_p(x)-qp^{-2}C_p(x-2/3).
$$

These are interval identities. For $x>1$ unrestricted iteration can fail. Use the triangular construction below whenever the required range changes.

### B2. The triangular system

Fix $M=3^J$, $h=1/M$. Let $a_i=\mu_p([ih,(i+1)h])$ for $0\le i<M$ and set $a_i=0$ outside this range. The ternary word for $i$ has $J$ digits, including leading zeros. A digit 1 gives $a_i=0$. Otherwise $a_i=p^{N_0}q^{N_2}$. In particular $a_0=p^J>0$.

On cell $i$ at $x=(i+u)/M$, $0\le u\le1$,

$$
C_p(x)=C_p(i/M)+a_i C_p(u).
$$

Define $R_i(x)=C_p(Mx-i)$. Each $R_i$ rises from 0 to 1 in just one cell. Directly from the first $J$ digits,

$$
C_p(x-j/M)=\sum_{\ell=0}^{M-1}a_\ell R_{j+\ell}(x).
$$

On the interval the terms with $j+\ell\ge M$ vanish. This is an upper triangular change of generating functions. Equivalently, to realize desired increments $\Delta_i=y_{i+1}-y_i$ with shift coefficients $\beta_i$, solve

$$
\Delta_i=\sum_{j=0}^i a_{i-j}\beta_j,\qquad
\beta_i=\frac{\Delta_i-\sum_{j<i}a_{i-j}\beta_j}{a_0}.
$$

This proves equality of the one-sided space with the continuous functions

$$
g((i+u)/M)=y_i+(y_{i+1}-y_i)C_p(u).
$$

This representation is stable even when the translate coefficients are enormous. In particular, the fair $M=9$ case has $4a=(1,0,1,0,0,0,1,0,1)$. For the line, $9\beta/4=(1,1,0,0,1,1,-1,-1,1)$. Check by discrete convolution, truncating after the first nine entries.

Reflection gives the analogous $C_q$ interpolants. For the two-sided space the local form is exactly

$$
g((i+u)/M)=y_i+(y_{i+1}-y_i)C_p(u)+
\gamma_i[C_q(u)-C_p(u)].
$$

Indeed, the two families independently supply arbitrary increments whose sums give the required knot differences. At $p=1/2$ the extra term is identically zero. Otherwise it supplies one independent zero-endpoint function per bin. Dimensions are $M+1$ and $2M+1$ respectively. In the asymmetric case nonnegative knot heights alone do not enforce nonnegativity of the augmented form.

### B3. Saturation

All these functions are constant on the middle third of every cell. For the line $x$,

$$
E(x,V_p^\pm)^2\ge M\frac{(h/3)^3}{12}=\frac{h^2}{324}.
$$

This holds even if all biases are mixed on the same triadic grid. In the fair case the identities

$$
\int C=\tfrac12,\quad \int C^2=\tfrac3{10},\quad \int uC(u)\,du=\tfrac5{16}
$$

give the sharper bounds $h^2/192\le E(x,V_{1/2}^\pm)^2\le h^2/120$. The lower bound relaxes continuity and regresses $u$ on $(1,C(u))$ per cell. The upper bound interpolates the line at the knots. A counting histogram gives $h^2/12$ for the same projection problem.

For $f\in H^1$, the one-sided interpolant is a convex combination of the two endpoint values. Cauchy–Schwarz on each cell gives $\|f-I_h f\|_2\le h\|f'\|_2$. For a Hölder ball of order $s>0$, the uniform error is $O(h^{\min(s,1)})$. For densities it is nonnegative and its integral differs from one by at most the $L^2$ error. Divide by that integral for large $M$. The rate survives on bounded balls.

For $s\le1$ place a fixed, smooth, mean-zero bump of height $h^s$ in each middle third, added to 1 with a sufficiently small constant. The Hölder norm stays bounded. Every approximant misses the bump variance. For $s>1$ use the positive line $1+\epsilon(x-1/2)$. Thus on nondegenerate Hölder density balls the exact worst-case root order is $M^{-\min(s,1)}$, including the density constraint.


## 4. The line and the free-knot problem

Define the core quantity

$$
e_m=\inf_{a\in\mathbb R,\,\beta,\gamma\in\mathbb R^m,\,t\in[0,1]^m}
\left\|x-a-\sum_{j=1}^m\{\beta_j C(x-t_j)+\gamma_j C(t_j-x)\}\right\|_2 .
$$

All coefficients are real and unconstrained. The following bounds are far apart.

$$
\boxed{m^{-1/(1-d)}\lesssim e_m\lesssim m^{-1-d/2}.}
$$

The exponents are about 2.7095 and 1.3155. The possibility $e_m=O(m^{-2})$ is open here.

### C1. Constructive upper bound from stratification

Because $C(x)+C(1-x)=1$,

$$
\int_0^1[C(x-t)-C(t-x)]\,dt=x-\tfrac12.
$$

Differentiate the ordinary integrals of the continuous CDF, then evaluate at $x=1/2$. Take independent $T_j$ uniform in the $m$ equal strata of $[0,1]$ and write

$$
G_m(x)=\tfrac12+\frac1m\sum_j [C(x-T_j)-C(T_j-x)].
$$

It has expectation $x$. For any shift $v$,

$$
\|C(\cdot-v)-C\|_{L^2(\mathbb R)}^2
\le \|C(\cdot-v)-C\|_\infty
  \|C(\cdot-v)-C\|_1\lesssim |v|^{1+d}.
$$

The $L^1$ norm equals $|v|$ by Fubini and monotonicity. Apply the independent-copy variance identity in $L^2$ to each stratum. Variances add, so

$$
\mathbb E\|G_m-x\|_2^2\lesssim m^{-2-d}.
$$

Some placement achieves this. The coefficient mass is 2. For $1/2+x$ the candidate $1/2+G_m$ is nonnegative and can be normalized. This beats the best triadic-grid order for this *fixed* target. A common mistake would be to conclude that every smooth target is handled by the same rule.

### C2. Geometric lower bound

The union $S$ of the $2m$ supports of the singular derivative has $\epsilon$-neighborhood of length at most $C m\epsilon^{1-d}$ by covering $K$ at the matching triadic level. Choose $\epsilon=c m^{-1/(1-d)}$ so at least a fixed fraction of $[0,1]$ is further than $\epsilon$ from $S$ and the endpoints. On every centered interval of radius $\epsilon$ there, $g$ is constant. The line incurs squared error at least $(2\epsilon)^3/12$ on each. Integrate over centers and divide by the maximum overlap $2\epsilon$. This gives the lower bound even with arbitrary signed coefficients.

### C3. A useful reformulation on the circle

For the restricted choices $\gamma_j=-\beta_j$, $\sum_j\beta_j=1$, the distributional derivative on $(0,1)$ is the circle convolution of $\mu$ with $\nu=\sum_j\beta_j\delta_{t_j}$. This uses reflection symmetry to wrap the copy that extends beyond 1 back to 0. The residual against $x$ has matching endpoint values. Optimize the intercept to give it mean zero. With $\widehat\mu(k)=\int e^{-2\pi ikx}\,d\mu(x)$, Parseval gives exactly

$$
\min_a\left\|x-a-\sum_j\beta_j[C(x-t_j)-C(t_j-x)]\right\|_2^2
=\sum_{k\ne0}\frac{|\widehat\mu(k)|^2|\widehat\nu(k)|^2}{4\pi^2k^2}.
$$

For equal weights on a regular grid, only multiples of $m$ survive. At $m=3^J$, $|\widehat\mu(3^J k)|=|\widehat\mu(k)|$. This is another explanation of the order-one resonance. This formula suggests weighted periodic discrepancy, quadrature and energy minimization as search terms. A lower bound for this restricted subclass does **not** lower-bound the full unrestricted oracle.

## 5. Candidate D — a common multiscale design for the entire $H^2$ ball

**Highest-priority proof audit.** This section adds a deterministic selection argument to the conversation's randomized construction. The new ingredient is to control a primitive of the quadrature error uniformly over its upper integration limit. That lets every coarse cell reuse the same offsets for all targets.

### D0. Proposed statement

There are deterministic sets $\tau_N\subset[0,1]$, $|\tau_N|\le cN$, such that

$$
\boxed{\sup_{\|f\|_{H^2[0,1]}\le1}
 E(f,V_{1/2}^\pm(\tau_N))\lesssim N^{-s_*}.}
$$

Here and below use the full Sobolev norm, including the lower derivatives. A seminorm-only bound with $\|f''\|_2$ on the right would force exact reproduction of the line and is impossible. This candidate provides a uniform linear-space upper bound. It says nothing sharp about the fastest possible rate. It also gives no guarantee of satisfactory conditioning in the raw columns.

### D1. A decomposition using only the digits

Extend $f$ to a compactly supported element of $H^2(\mathbb R)$ by a fixed bounded linear extension, still denoted $f$. One explicit construction on a short strip to the left is $3f(-x)-2f(-2x)$, joined with a smooth cutoff that equals one near 0. Reflect the prescription at 1. Values and first derivatives agree at the joints. The final approximation is evaluated only on $[0,1]$.

Let $X=Y_{1/2}-1/2=\sum_{\ell\ge1}\epsilon_\ell 3^{-\ell}$ with independent fair signs. Put

$$
S_h f(x)=\mathbb E f(x-hX),\qquad
D_h f(x)=f(x)-\tfrac12[f(x-h)+f(x+h)].
$$

Since $3X\overset d=\epsilon+X'$ with independent summands,

$$
S_hf-S_{3h}f=S_hD_hf.
$$

Write $h_j=3^{-j}$, $q_0=f$, $q_j=D_{h_j}f$ for $j\ge1$. Then

$$
S_{h_J}f=\sum_{j=0}^J S_{h_j}q_j,\qquad
\|f-S_{h_J}f\|_2\lesssim h_J^2\|f''\|_2.
$$

The second bound follows by centering and the second-order translation remainder. In addition,

$$
\|q_j'\|_2\le h_j\|f''\|_2,\qquad
\|q_j''\|_2\le2\|f''\|_2\quad(j\ge1).
$$

This is a proof device. No dilations or integrals are added to the final dictionary.

### D2. One pattern per resolution, selected before seeing the target

Fix an integer $k\ge1$. For each $i=1,\ldots,k$ draw $U_i$ independently and uniformly in $I_i=[(i-1)/k,i/k]$. Set $U(v)=U_i$ on $I_i$ and define

$$
R(u,y)=\int_0^u[C(y-v)-C(y-U(v))]\,dv,
\qquad 0\le u\le1.
$$

The integrand as a function of $y$ vanishes outside $[0,2]$. The CDF itself is not square integrable on $\mathbb R$, but these differences are.

At the $k+1$ stratum boundaries the $L^2(dy)$-valued process is a martingale of partial sums. The independent centered increments $Z_i$ satisfy, using §4,

$$
\mathbb E\|Z_i\|_2^2\lesssim k^{-2} k^{-(1+d)}.
$$

For example, write the increment as the integral over $I_i$ of the difference and apply Cauchy–Schwarz in $v$. Doob's $L^2$ maximal inequality applied to the submartingale of norms now gives

$$
\mathbb E\max_{\ell\le k}\|R(\ell/k,\cdot)\|_2^2
\le4\sum_{i=1}^k\mathbb E\|Z_i\|_2^2
\lesssim k^{-2-d}.
$$

Between boundaries the extra integral has norm at most $C k^{-1-(1+d)/2}$. Hence **one deterministic choice** of the $k$ offsets satisfies

$$
\sup_{0\le u\le1}\|R(u,\cdot)\|_2\lesssim k^{-s_*}.
$$

This selection depends only on $k$ and the generator. The same pattern may be reused in every cell. For reproducibility, search for small maximum prefix norms or analyze the expected error directly. The argument proves existence without giving a closed formula for the offsets.

### D3. Error on a single scale

For compactly supported $q\in H^2(\mathbb R)$ use

$$
S_hq(x)=\int_{\mathbb R}q'(t)C((x-t)/h+1/2)\,dt .
$$

This follows from $q(x-hX)=\int_{-\infty}^{x-hX}q'(t)\,dt$. On each block $t=h(b+v)$, $b\in\mathbb Z$, $0\le v\le1$, replace $v$ inside the CDF by $U(v)$. The resulting $Q_{h,k}q$ uses weights

$$
q(h(b+i/k))-q(h(b+(i-1)/k))
$$

at centers $h(b+U_i)$. We did not replace $q'$ by a point sample. The exact cell increment is important.

For $y=x/h-b+1/2$, the block error is

$$
h\int_0^1 q'(h(b+v))\,\partial_v R(v,y)\,dv.
$$

Integration by parts in $v$ gives a boundary term $h q'(h(b+1))R(1,y)$ and the integral of $-h^2 q''(h(b+v))R(v,y)$. Write $B_b=[hb,h(b+1)]$. By the prefix bound and the change of variables $dx=h\,dy$, this block has $L^2(dx)$ norm at most

$$
C h^{3/2} k^{-s_*}
\left(|q'(h(b+1))|+\int_{B_b}|q''(t)|\,dt\right).
$$

The bracket is at most $C[h^{-1/2}\|q'\|_{2,B_b}+h^{1/2}\|q''\|_{2,B_b}]$ by the elementary one-dimensional trace bound. The block errors live on intervals of length $2h$ with overlap at most two almost everywhere. Square, sum and take the square root to get

$$
\boxed{\|S_hq-Q_{h,k}q\|_2
\lesssim k^{-s_*}(h\|q'\|_2+h^2\|q''\|_2).}
$$

There is no independence assumption between blocks in this argument. The variance calculation was used once, when choosing the offsets.

### D4. Pay for every contracted staircase

Fix $M=1/h=3^J$ and one offset $U_i$. The functions appearing in all the blocks are

$$
C(Mx-b-U_i+1/2)=C(Mx-l-u)
$$

where $u$ is the fractional part of $U_i-1/2$ and $l$ ranges over integers. Put $R_l(x)=C(Mx-l-u)$.

For $l\ge M$ they vanish on $[0,1]$. For $l\le-2$ they are constant. For $0\le l<M$, use

$$
C(x-(l+u)/M)=\sum_{j=0}^{M-1}a_j R_{l+j}(x).
$$

Here $a_j$ are the fair triadic masses from §3. Starting at $l=M-1$ and solving backwards shows that all $M$ contracted staircases share the same $M$ original forward translates. This also handles partial cells at the right endpoint.

The only remaining function is

$$
R_{-1}(x)=C(Mx+1-u)=1-C(u-Mx).
$$

Use the reflected version of the same triangular identity,

$$
C(u/M-x)=\sum_{j=0}^{M-1}a_j C(u-Mx-j)=a_0 C(u-Mx)
$$

for $x\ge0$, since $u<1$. Thus **one extra reflected translate** suffices. For $u=0$ the exceptional piece is constant.

Total cost is at most $k(M+1)$ locations plus the intercept and optional endpoints. The cancellation can be performed symbolically. No algorithm should expand into the enormous raw coefficients just to evaluate the functions.

### D5. Allocate the budget

Choose $1<b<2/s_*$, for instance $b=5/4$. Take $J=\lfloor\log_3(N)/b\rfloor$ and $k_j=\lceil N3^{-bj}\rceil$ for $0\le j\le J$. Then

$$
\sum_{j=0}^J k_j(3^j+1)=O(N).
$$

At level zero the approximation error is $O(N^{-s_*}\|f\|_{H^2})$. At each later level D1 and D3 give

$$
\|S_{h_j}q_j-Q_{h_j,k_j}q_j\|_2
\lesssim h_j^2 k_j^{-s_*}\|f''\|_2.
$$

The sum is bounded by a constant times $N^{-s_*}\sum_{j\ge1}3^{-j(2-bs_*)}$. The omitted tail is $O(N^{-2/b})$. D4 gives the required dimension bound. Restrict back to $[0,1]$ and absorb the extension norm. This finishes the candidate proof.

### D6. Further consequences and limits

- The deterministic prefix argument moves the supremum over $f$ outside the design choice. The earlier expectation argument alone did not justify this interchange.
- The approximation is linear in $f$ after the extension and offset choices are fixed. For empirical LS one needs only the space. The theoretical coefficients involving unknown $q_j$ serve as witnesses for the bias bound.
- A direct sup-norm convergence check is available. For fixed $y$, $v\mapsto C(y-v)$ is monotone with total variation at most 1. Any one-node-per-stratum rule therefore has absolute integrated oscillation at most $1/k$. Each block error is bounded by $h\|q'\|_\infty/k$ and at most two blocks contribute. At fine levels $\|q_j'\|_\infty\lesssim h_j^{1/2}\|f''\|_2$. With $b=5/4$ this sums to $O(N^{-1})$ on bounded $H^2$ balls, including the smoothing tail by the $1/2$-Hölder continuity of $f'$. Thus for densities bounded below by a fixed positive constant the witnesses are eventually positive. Renormalization preserves the root $L^2$ order. Densities with zeros still need attention for *in-space* positivity.
- The grid is a union of repeated shifted triadic grids at several scales. Ordinary independent jitter on all the fine locations has no similar representation argument.
- The result would refute first-order saturation across all common grids. It leaves open the existence of an order-two design.


## 6. Statistical translation

Given i.i.d. $X_i\sim f$, empirical measure $P_n$, a finite-dimensional space $V$ of bounded functions and a nonempty closed convex subset $A\subseteq V$, use

$$
\hat f_A=\arg\min_{g\in A}\{\|g\|_2^2-2P_ng\}.
$$

Choose representatives when using discontinuous functions. For a fixed space the unconstrained solution is $\tilde f=\sum_{j=1}^D(P_ne_j)e_j$ for any orthonormal basis. The constrained solution is the metric projection of $\tilde f$ onto $A$. In particular a histogram in the disjoint box basis gives empirical proportions divided by bin widths without needing the constraints.

For any deterministic $g\in A$, the projection inequality gives $\|\hat f_A-g\|^2\le\|\tilde f-g\|^2$, but simply using a triangle inequality here loses constants. A direct way to get the sharp oracle inequality is to use the population minimizer $g_*=\Pi_A f$ and the residual $\xi=\tilde f-P_V f$. The optimality inequality with competitor $g_*$ gives

$$
\|\hat f_A-f\|_2^2
\le \|g_*-f\|_2^2+2\langle \xi,\hat f_A-g_*\rangle-\|\hat f_A-g_*\|_2^2
\le \|g_*-f\|_2^2+\|\xi\|_2^2.
$$

Consequently,

$$
\mathbb E\|\hat f_A-f\|_2^2
\le E(f,A)^2+\frac1n\sum_j\operatorname{Var}_f(e_j(X))
\le E(f,A)^2+\frac{D\|f\|_\infty}{n}.
$$

The first inequality is equality for $A=V$. Conditional on a grid independent of the sample the argument is unchanged. The condition number of a particular matrix representation affects floating-point computations. The exact variance formula is representation invariant.

For densities there are three distinct procedures.

1. Compute LS within $V\cap\mathcal D$. One needs a density approximation theorem within $V$.
2. Compute unconstrained LS, then project in $L^2$ onto all of $\mathcal D$. Risk cannot increase. The result is $(\tilde f-c)_+$ with $c$ chosen for unit mass. It may leave $V$.
3. Impose nonnegative mixture weights on normalized generators. This usually restricts the cone further. Many of the cancellation arguments require signed coefficients.

The standard benchmark over nondegenerate one-dimensional bounded Hölder or Sobolev density balls of smoothness $s$ is $n^{-2s/(2s+1)}$ for MISE. For a self-contained lower-bound route, place disjoint signed smooth zero-integral perturbations of height $c h^s$ on $1/h$ cells about the uniform density. Neighboring sign vectors have squared $L^2$ distance of order $h^{2s+1}$ and $n$-sample KL bounded by a constant times $n h^{2s+1}$. Choose $h\asymp n^{-1/(2s+1)}$ and apply the hypercube testing argument, summing errors over cells. For fractional Sobolev balls check the common norm bound by scaling or interpolation. No lower bound here asserts optimality among all procedures for a class defined only by the generator.

| Setting | Root approximation guarantee | MISE upper bound after tuning |
|---|---|---|
| Triadic Cantor LS, Hölder $0<s\le1$ | $m^{-s}$ | $n^{-2s/(2s+1)}$, minimax |
| Triadic Cantor LS, smoother targets | $m^{-1}$ | $n^{-2/3}$ |
| Candidate D, bounded $H^2$ ball | $m^{-s_*}$ | $n^{-(2+d)/(3+d)}\approx n^{-0.72459}$ |
| Integrated hierarchy, $H^{r+1}$ | $m^{-(r+1)}$ | $n^{-(2r+2)/(2r+3)}$, minimax after full density projection |

Power-of-three restrictions change constants in bandwidth selection. The upper bounds for smooth targets under a saturating sieve do not automatically give lower bounds for arbitrary estimators outputting functions in very large sieves. Estimation can regularize the coefficients.

## 7. A common dual argument for arbitrary knots

This section concerns unrestricted linear approximation. Take $v\in V^\perp$ and
$F(t)=\int_t^1 v(x)\,dx$. The intercept gives $F(0)=F(1)=0$. Extend $F$ by zero, so $F\in H^1(\mathbb R)$ and $\|F'\|_2=\|v\|_2$. Put

$$
w_\pm(t)=\int F(t\pm y)\,d\mu_p(y).
$$

Integrating the CDF against $v$ and interchanging integrals gives $w_+(t_j)=0$ for forward translates and $-w_-(t_j)=0$ for the reflected translates. The unused extreme endpoint in each case vanishes automatically. Therefore for each available orientation,

$$
\|w_\pm\|_{L^2[0,1]}\le h\|v\|_2.
$$

Indeed the derivative norm is bounded by $\|v\|_2$ and cellwise Poincaré applies. Since $\langle f,v\rangle=\langle f',F\rangle$, a uniform bound on $\|F\|_2/\|v\|_2$ gives the $H^1$ approximation guarantee.

### One direction

On $[0,1]$ use zero-padded shifts $S_a u(t)=u(t+a)$. Put $a_\ell=2/3^\ell$. Then $w_+=\prod_{\ell\ge1} (pI+qS_{a_\ell})F$. The tail after level $k$ averages over displacements at most $3^{-k}$, so its difference from $F$ has $L^2$ norm at most $3^{-k}\|v\|_2$. Each factor has a finite inverse

$$
(pI+qS_a)^{-1}=p^{-1}
\sum_{\ell=0}^{\lceil 1/a\rceil-1}(-q/p)^\ell S_a^\ell.
$$

Hence an upper bound for $E_p^+(f,\tau)/\|f'\|_2$ is

$$
3^{-k}+h\prod_{\ell=1}^k\|(pI+qS_{a_\ell})^{-1}\|.
$$

For $p>1/2$ the product is at most $(2p-1)^{-k}$. For $p=1/2$ it is bounded by $\exp((\log 3)k^2/2+O(k))$. For $p<1/2$ it is at most $\exp(C_p3^k)$. Optimize to get

| Left-digit probability | Upper bound in units of $\lVert f'\rVert_2$ |
|---|---|
| $p>1/2$ | $O_p(h^{\log3/(\log3+\log(1/(2p-1)))})$ |
| $p=1/2$ | $\exp(-\sqrt{2\log3\log(1/h)}+O(1))$ |
| $p<1/2$ | $O_p(1/\log(1/h))$ |

Here the subscript $p$ means dependence of constants on the fixed bias. In the fair case choose $k$ a sufficiently large fixed number below $\sqrt{2\log(1/h)/\log 3}$. In the right-biased case take $3^k$ a sufficiently small constant times $\log(1/h)$ up to triadic rounding.

### The point of the asymmetry

For a two-mass toy measure $p\delta_0+q\delta_a$, solving $p\beta_j+q\beta_{j-1}=1$ from $\beta_{-1}=0$ gives $\beta_j=1-(-q/p)^{j+1}$. The construction propagates errors to the right. Swapping the probabilities changes which way the unstable recurrence runs. A reflection of the *entire* interval with a fixed $p$ interchanges orientations without changing the difficulty of a single family.

## 8. Candidate F — two directions restore a power bound for biased digits

For $p>1/2$ simply keep the forward columns. Consider $p<1/2$. Use full-line shifts in the following argument. Multiplying $w_-$ by $e^{-st}$ changes each factor into $pI+qe^{-sa_\ell}S_{-a_\ell}$. Full-line translations are isometries, hence their minimum gains are at least $|p-qe^{-sa_\ell}|$.

Write $L=\log(1/h)$ and $b=\log(q/p)>0$. Choose $s\in[(1-\epsilon)L,(1+\epsilon)L]$, $0<\epsilon<1/2$, avoiding fixed small relative neighborhoods of $b3^\ell/2$. The forbidden points are geometrically spaced, so this is possible with the relative exclusion radius depending only on $\epsilon$. The minimum gains have a positive lower bound depending on $p,\epsilon$. More precisely, for any $0<\eta<1-2p$, all except the first $O_{p,\eta}(\log s+1)$ factors have gain at least $1-2p-\eta$. Thus the cost of inverting $k$ factors is bounded by

$$
B_k(s)\le C(1+s)^C(1-2p-\eta)^{-k}.
$$

Let $F^{(k)}$ be the tail average in the negative shift direction. Then

$$
\|e^{-s\cdot}F^{(k)}\|_{L^2(\mathbb R)}
\le B_k(s)\|e^{-s\cdot}w_-\|_{L^2(\mathbb R)}.
$$

The right side is at most $B_k(s)(h\|v\|_2+e^{-s}\|F\|_2)$ since $w_-$ vanishes on the negative half-line and is an $L^2$ contraction on the full line. Restrict to $[0,1/2]$, undo the weight and add the tail error. Apply the reflected argument to the other half with $w_+$. This yields

$$
\|F\|_2\lesssim
(3^{-k}+B_k(s)e^{s/2}h)\|v\|_2+
 B_k(s)e^{-s/2}\|F\|_2 .
$$

For any $\alpha<\log3/(\log3+2\log(1/(1-2p)))$, put $k=\lceil\alpha L/\log3\rceil$ and take $\epsilon,\eta$ sufficiently small. Then
$\alpha+\alpha\log(1/(1-2p-\eta))/\log3<(1-\epsilon)/2$.
Absorb the last term for small $h$. This proves the candidate guarantee $E_p^\pm(f,\tau)\lesssim h^\alpha\|f'\|_2$ with no spacing ratio condition. It supplies no matching lower bound. At $p=1/2$ the fine factors lose their positive minimum gain.

## 9. Why ordinary random knots can be slow

### 9.1 Isolating a coefficient

Take independent uniform interior knots and include the endpoints. Each row of a triangular array may be sampled anew. The following almost-sure statements use summable bounds and require no independence between rows. Let $\rho=m^{-10}$. Since $|K_\rho|\lesssim\rho^{1-d}$, a union bound over all directed pair differences, including comparisons with fixed endpoints when one location is random, gives a failure probability $O(m^2\rho^{1-d})$. This is summable. Also exclude random knots within $\rho$ of the endpoints.

For forward translates we may therefore isolate each shift on an interval of length $\rho$ immediately to its right. Every other column is constant there. At the fixed knot 0 the same argument applies. For the two-sided fair case remove the redundant endpoint column first. At a random knot the opposite orientation is constant on the side used. The reflected columns are isolated analogously. For the two fixed endpoints in the biased two-sided case there is no such blanket isolation claim.

Take a triadic length $r\in(\rho/3,\rho]$. With $d_p=-\log p/\log3$ one has $C_p(ru)=r^{d_p}C_p(u)$. Minimization over the constant from all other columns gives

$$
\|g\|_2^2\ge \beta_i^2r^{2d_p+1}\operatorname{Var}(C_p(U)),\qquad U\sim\mathrm{Unif}[0,1].
$$

This bounds $|a|+\sum|\beta_i|$ by $O_p(m^{K_p})\|g\|_2$ for some finite exponent, including the analogous reflected coefficients in the fair two-sided case. Bound the intercept by the triangle inequality after bounding the other coefficients. This is an exact-arithmetic statement, and the exponent can be huge.

### 9.2 Laplace obstruction from the left

Use $L_\mu(z)=\int e^{-zx}\,d\mu(x)$ and $zL_{C_p}(z)=L_{\mu_p}(z)$ on the right half-plane, with the constant extension to the right. For $g=a+\sum\beta_j C_p(x-t_j)$, the functional $\ell_z(g)=\operatorname{Im}(z\int_0^1 e^{-zx}g(x)\,dx)$ obeys, for $\lambda=\Re z>0$,

$$
|\ell_z(g)|\le
|L_{\mu_p}(z)|\sum|\beta_j|+
e^{-\lambda}(|a|+2\sum|\beta_j|).
$$

Integration by parts against the derivative measure on $[0,1]$ proves it. The boundary value and the discarded tail of the translated measure each cost at most $e^{-\lambda}$ times the coefficient mass. The real constant at the left endpoint drops out. Also $\|\ell_z\|\le |z|/\sqrt{2\lambda}$. For $f_0(x)=1/2+x$ one has $\ell_z(f_0)=\operatorname{Im}(1/z)+O((1+1/|z|)e^{-\lambda})$.

For lower bounds restrict to $\|g\|_2\le 2\|f\|_2$, since larger approximants already incur constant error. The product formula is

$$
L_{\mu_p}(z)=\prod_{j\ge1}(p+q e^{-2z/3^j}).
$$

**Right bias, $p<1/2$.** Use $z_j=3^j(\log(q/p)+i\pi)/2$. These are exact zeros. Select the first $j$ with $\Re z_j\ge (K_p+12)\log m$. The geometric spacing implies $|z_j|\asymp_p\log m$. Then $E_p^+(f_0,\tau)\gtrsim_p(\log m)^{-3/2}$. This is a fixed analytic density.

For a worst-case $H^1$ lower bound let $z=\lambda(1+ib)$ as above. Pick a smooth compactly supported $\psi$ on $(0,\infty)$ of integral zero such that $\operatorname{Im}[(1+ib)\int e^{-(1+ib)t}\psi(t)\,dt]\ne0$. Two small bumps of opposite integral suffice. Then $f_\lambda(x)=1+c\lambda^{-1/2}\psi(\lambda x)$ is eventually a positive density with derivative norm $c\|\psi'\|_2$. Its functional is of order $\lambda^{-1/2}$, giving a lower bound of order $1/\log m$.

**Fair digits.** Put $\omega_k=\pi3^k/2$, $z_k=k^2+i\omega_k$. The first $k$ factors are bounded by $k^2/3^j$ in modulus. Therefore

$$
|L_\mu(z_k)|\le\exp(-(\log3)k^2/2+O(k\log k)).
$$

For coefficient mass bounded by $M\ge2$, choose $k$ a sufficiently large constant times $\sqrt{\log M}$, rounded up. Then $|\ell_{z_k}(f_0)|\asymp3^{-k}$ dominates the response of $g$, and $\|\ell_{z_k}\|\lesssim 3^k/k$. It follows that the root error is at least $\exp(-C\sqrt{\log M})$. This supplies both a random-grid obstruction and a lower bound $\exp(c(\log m)^2)$ on the coefficient mass needed for $O(1/m)$ one-sided approximation of the line on aligned grids.

For uniform random knots the largest gap is eventually $O(\log m/m)$ almost surely, by covering with bins of length comparable to $\log m/m$ and applying the empty-bin bound. Combining with §7 gives the following **candidate** conclusions, all for unrestricted approximation. Density classes can be intersected with a fixed positive lower bound below 1 and a sufficiently large fixed upper bound.

| Design and target | Root error |
|---|---|
| Random forward, $p<1/2$, fixed $f_0$ | Between $c(\log m)^{-3/2}$ and $C/\log m$ |
| Random forward, $p<1/2$, worst $H^1$ density ball | $\asymp1/\log m$ |
| Random forward, fair, fixed $f_0$ or worst $H^1$ density ball | $\exp[-\Theta(\sqrt{\log m})]$ |

### 9.3 Two-sided fair lower bound on a ball

A forward Laplace zero alone does not control backward translates. Use a real-frequency mode with a compact envelope instead. Let $A_\pm F(t)=\int F(t\pm y)\,d\mu(y)$. Take $F_k(t)=\psi(t)\sin(\omega_k t)$, where $\psi$ is a fixed nonzero smooth bump strictly inside $(0,1)$ satisfying $\|\psi^{(k)}\|_\infty\le C^{k+1}(k!)^2$. For example use a rescaled standard Gevrey-2 bump. The first $k$ factors of either averaging operator act on the complex envelope by normalized finite differences since $e^{\pm i\omega_k a_j}=-1$ for $j\le k$. Thus

$$
\|A_\pm F_k\|_\infty\le 3^{-k(k+1)/2}\|\psi^{(k)}\|_\infty.
$$

Test against $v_k=-F_k'$. Its norm is $O(3^k)$ and it kills the intercept. Each column pairs with it by $\pm A_\pm F_k$ at its knot. Let $f_k$ have derivative $c F_k$ and integral 1, choosing $c>0$ small enough to ensure uniform positivity and membership of a fixed $H^1$ ball. Then $\langle f_k,v_k\rangle=c\|F_k\|_2^2$ is bounded below for large $k$. Use §9.1 and $k\asymp\sqrt{\log m}$ with sufficiently large constant. The same upper and lower orders $\exp[-\Theta(\sqrt{\log m})]$ hold for the two-sided worst-case ball, conditional on the argument. This construction varies the target with $m$. It cannot be used to disprove §4 or §5.

For signed coefficients with no algebraic bound, none of these random-design lower-bound arguments applies automatically.


## 10. Ordinary equispaced grids and ternary arithmetic

Write $m=3^J n$ with $3\nmid n$. The regular $m$-grid contains the triadic grid of size $3^J$. This gives the immediate upper bound $3^{-J}\|f'\|_2$ for every bias and either dictionary including the forward direction. For fixed $n$ this gives at least order one.

**Open in the working ledger.** Do $m=3^J+1$, $2^J$ and $10^J$ really behave dramatically worse for the one-sided fair line? The following is a more explicit version of the counting idea. Audit before promoting to a theorem.

Choose $3\nmid m$ and first restrict a given translated staircase to its first cylinder of depth $L$ with $3^L>10m$. This keeps it inside the domain. Choose $B$ further blocks of $L$ ternary digits independently and uniformly from $\{0,2\}^L$. A final cylinder of depth $K=L(1+B)$ has length $3^{-K}$. Let its digits divided by two be $a_i\in\{0,1\}$.

If a rival cylinder at relative offset $r/m$, $0<|r|<m$, touches it, there are digits $b_i\in\{0,1\}$ with

$$
\left|\frac{r}{2m}-\sum_{i=1}^K(a_i-b_i)3^{-i}\right|\le\tfrac12 3^{-K}.
$$

For a block starting after $l$ digits, reduce $3^lr/(2m)$ modulo one. The block word of length $L$ in balanced digits $-1,0,1$ must represent a point of the circle within $3^{-L}/2$, by summing the tail and final rounding error. The possible centers form a complete $3^{-L}$-grid. Each nonzero balanced digit forces one specific bit of $a$. At a tie there are two words to count. Distinct signed $r$ map to distinct residues modulo $2m$ because $(3,2m)=1$. In a fixed block the lists of allowed words for different $r$ are disjoint and contain no all-zero word. Let $w_l(r)$ be the sum of $2^{-\mathrm{weight}}$ over the allowed words, with weight the number of nonzero digits.

Independence of the blocks for the randomly chosen cylinder bounds the probability of any rival by $\sum_r\prod_l w_l(r)$. Hölder with $B$ factors reduces this to bounding $\sum_r w_l(r)^B$ for each block. Ties need care. The crude factor $2^{B-1}$ from lumping every pair would undo the desired estimate. A sharper observation is that a tie requires $3^{l+L}r/(2m)$ to be a half-integer, which would imply $m\mid r$, impossible here. Hence there is only one word and the sum is bounded by $(1+2^{1-B})^L-1$. Take $B=\lceil\log_2 L\rceil+4$ to get a number below one. This gives a candidate isolated cylinder at depth $O(\log m\log\log m)$.

If valid as stated, the local variance argument yields a coefficient bound $\exp(O(\log m\log\log m))$ and hence the forward fair lower bound

$$
E(1/2+x,V_{1/2}^+)\ge \exp(-C\sqrt{\log m\log\log m}).
$$

Check signs, assignment of the first $L$ digits, boundary cells and the quantifier over all rival cylinders. This argument uses their supports only. It does not imply the same result for two directions. In particular the fixed-target forward Laplace test cannot be copied into the two-sided setting. The older adversarial-grid idea based on forcing many zeros of an almost invisible oscillation has been deprioritized in favor of the simpler random-grid argument.

## 11. Alternative A — integrate the approximation space

This is the clean fallback project. It changes the generator and so answers a different question from §5. Let $J u(x)=\int_0^x u(t)\,dt$ and $\mathcal P_j$ denote polynomials of degree at most $j$, with $\mathcal P_{-1}=\{0\}$. Define

$$
V^{(r)}=\mathcal P_{r-1}+J^r V^{(0)},\qquad r\ge1.
$$

If $V^{(0)}$ contains the intercept and approximates every $H^1$ function with error at most $a\|f'\|_2$, then

$$
E(f,V^{(r)})\lesssim_r a^{r+1}\|f^{(r+1)}\|_2
$$

for small $a$. Indeed, take $v\perp V^{(r)}$ and $w=(J^*)^rv$. Then $w\perp V^{(0)}$ and $\|w\|_2\le a\|w'\|_2$. Interpolate

$$
\|w'\|_2\lesssim_r \|w\|_2^{1-1/r}\|w^{(r)}\|_2^{1/r}+\|w\|_2
$$

and absorb to obtain $\|w\|_2\lesssim_r a^r\|v\|_2$. The Taylor polynomial of degree $r-1$ drops out of $\langle f,v\rangle=\langle f^{(r)},w\rangle$. Approximate $f^{(r)}$ in the base space to get the last factor $a$.

On triadic grids the base space can be either Cantor space from §3. Every integrated approximant is degree at most $r$ on the middle third of each cell. The monomial $x^{r+1}$, shifted and scaled to a positive density if desired, gives a matching lower bound by rescaling each middle third. Thus the exact root approximation order is $r+1$ and every approximant has ordinary derivative of order $r+1$ equal to zero almost everywhere. In particular $JC_p$ yields order two and $n^{-4/5}$ MISE under the conditions of §6. The result for $r=2$ gives $n^{-6/7}$ and for $r=3$ gives $n^{-8/9}$.

## 12. Other generators and general-purpose tools

### Smooth finite-order onsets

Take $\phi\in C^{r+1}[0,1]$ with $\phi^{(j)}(0)=0$ for $j<r$ and $\phi^{(r)}(0)=1$. Extend by zero to the left. Write $b_r(x)=x_+^r/r!$, $b_0=\mathbf 1_{x\ge0}$, and

$$
(Tu)(x)=u(x)+\int_0^x\phi^{(r+1)}(x-t)u(t)\,dt .
$$

Taylor's formula gives $\phi_+(\cdot-t)=Tb_r(\cdot-t)$ for every allowed shift. Volterra convolution commutes with causal shifts and $J$. If $K=T-I$, then $\|K^j\|_{2\to2}\le\|\phi^{(r+1)}\|_\infty^j/j!$, so $T$ has a bounded inverse on the interval.

The safe augmented space is $\mathcal P_r+\operatorname{span}\{\phi_+(\cdot-t_j)\}$. It satisfies $E(f,V)\lesssim_\phi h^{r+1}\|f^{(r+1)}\|_2$. To see it, subtract the degree-$r$ Taylor polynomial, commute $T^{-1}$ through $J^{r+1}$ and apply the following truncated-power bound to the remainder. Omitting the highest polynomial may be fine for a full-norm bound, but a seminorm-only inequality requires exact polynomial reproduction. Global regularity at a knot is $C^{r-1}$ for $r\ge1$ unless that jump coefficient vanishes. Smoothness on the positive half alone says little about smoothness after zero extension.

### Fractional powers

Let $\alpha>0$, $s=\alpha+1$ and $J^s u(x)=\Gamma(s)^{-1}\int_0^x(x-t)^{s-1}u(t)\,dt$. For $f=P+J^su$ with $P\in\mathcal P_{\lceil s\rceil-1}$, the space of those polynomials and $(x-t_j)_+^\alpha$ has error at most $C_s h^s\|u\|_2$. A dual annihilator $v$ gives $w=(J^s)^*v$ vanishing at every knot. The fractional integral maps $L^2$ into $H^s$ on the bounded interval, and the Sobolev inequality for scattered zeros controls $\|w\|_2$ by $C_s h^s\|w\|_{H^s}$. For integer $s$ the repeated Rolle and Poincaré argument works directly. For the pure remainder $J^s u$ no polynomial columns are necessary for this upper bound. Check the exact formulation of fractional trace conditions before replacing the stated class by an entire fractional Sobolev ball, especially at half integers.

### Other leads

- **Infinitely flat onset.** $\phi(x)=e^{-1/x}$ for $x>0$ is universally approximating with smooth zero extension. The finite-order Volterra argument supplies no rate.
- **Biased binary digits.** Replacing 3 by 2 and the digits by 0 and 1 gives a strictly increasing singular CDF for $p\ne1/2$. The forward inverse estimate for $p>1/2$ uses $\log 2$ in place of $\log 3$. At fair bias the function is exactly linear, illustrating the limits of coarse inverse estimates.
- **Takagi.** $T(x)=\sum_{k\ge0}2^{-k}\operatorname{dist}(2^kx,\mathbb Z)$. On each dyadic cell $T(jh+hu)=A_j+B_ju+hT(u)$. Local inclusion in $\operatorname{span}(1,u,T(u))$ need not give global reproduction.
- **Weierstrass.** Lacunary series offer a deterministic test of resonance between frequencies and knots.
- **Log-periodic powers.** $x^\alpha[1+\epsilon\cos(\omega\log x)]$ has an explicit transform, a sum of the power transforms at $\alpha,\alpha\pm i\omega$. Check right-half-plane zeros, coefficient stability and monotonicity separately before claiming a phase transition.
- **Two-sided sinc.** An untruncated analytic generator such as sinc yields an entirely different approximation problem from the left/right zero-extended staircases. Restricting fixed-bandwidth translates to a compact interval can give density by analytic continuation. A conditioning argument remains essential.
- **Generator design.** Perturbing $b_r$ by $J^{r+1}q$ with arbitrary continuous $q$ retains the finite-order Volterra guarantee. This is a controlled way of placing roughness in higher derivatives.

## 13. Brownian histograms as a companion problem

Freeze one realization $B$, extend by zero to the left, and use translates of the same path. All statements below refer to the one-sided family with an intercept unless otherwise specified. The statistical data are independent of this auxiliary randomness. Universal approximation is immediate from §2 on a single probability-one event. For fixed deterministic shifts the quadratic variation along dyadic partitions is $\sum_j\beta_j^2(x-t_j)_+$, since distinct fixed time shifts have zero mutual quadratic covariation. Its derivative is an increasing ordinary histogram.

### 13.1 Why logarithmic obstructions seem plausible

Let the path continue beyond 1 just for the Laplace transform. For fractional Brownian motion of Hurst exponent $H$, write $Z(a)=\int_0^\infty e^{-ax}B_H(x)\,dx$. Integrating the covariance gives, for $a,b>0$,

$$
\mathbb E[Z(a)Z(b)]=\frac{\Gamma(2H+1)}{2(a+b)}
\left(\frac{a^{-2H}}b+\frac{b^{-2H}}a\right).
$$

The normalized log-scale process $e^{(H+1)t}Z(e^t)$ is stationary Gaussian with correlation $\cosh((H-1/2)t)/\cosh(t/2)$. Exponential decay gives ergodicity and recurrent sign changes. Thus there are arbitrarily large positive Laplace zeros. Two comparable real zeros can remove a real intercept, using the two normalized Laplace evaluations. For a fully formal proof, establish positive probability of the desired sign pattern at three fixed log times by nonsingularity of the finite covariance matrix, then apply ergodicity.

For $|B|$ use complex zeros. The positive measure $\delta_a+c\delta_b$, $c>1$, $b>a>0$, has zeros $(\log c+(2j+1)i\pi)/(b-a)$. Replace the atoms by equal-shaped narrow positive bumps of those relative masses. A compactly supported nonnegative path starting at zero can therefore have an isolated zero strictly within the first quadrant. Choose a small disk there. Full support of Brownian motion on compact intervals, a conditional tail bound using independent future increments, and Rouché's theorem give positive probability of an absolute Brownian Laplace zero in the disk. The tail argument takes the compact interval well past the support of the bumps, with $B(T)$ bounded on the tube event. Ergodicity of the Brownian scaling map $B\mapsto e^{t/2}B(e^{-t}\cdot)$ returns to this event infinitely often. The zeros thus recur in expanding copies of the disk with real and imaginary parts comparable.

### 13.2 Fixed quasi-uniform grids

For a deterministic sequence with minimum gap $\gtrsim 1/m$ use a final window of length comparable to $1/m$ after all knots activate. Take $4m$ disjoint normalized Haar contrasts there of width $\delta\asymp m^{-2}$. Their pairings with the shifted Brownian paths form a rectangular matrix of independent normals of standard deviation proportional to $\delta$. Each pairing depends only on increments in its translated subinterval. Lower bounds on the smallest singular value of a tall Gaussian matrix, Bessel and Borel–Cantelli give eventually $\|\beta\|_1\lesssim m^2\|g\|_2$. The bound is uniform over coefficient choices for those fixed knots.

For absolute Brownian motion, $\Pr(\min_j|B(1-t_j)|<m^{-3})\lesssim m^{-3/2}$. The Brownian modulus of continuity then allows a common final window of length $m^{-8}$ eventually. The columns on that window differ from their signed counterparts by column signs, so the same singular-value event works without conditioning the Gaussian matrix on those signs. The resulting crude bound is $\|\beta\|_1\lesssim m^9\|g\|_2$.

At a sectorial Laplace zero of the generator the response of the translated part over the unit interval is exponentially small up to the coefficient norm, by subtracting the tail and using almost-sure polynomial growth. The functional of §9.2 kills a real intercept to exponential accuracy. Taking $m_j=\lfloor\exp(\Re z_j/20)\rfloor$ for $|B|$ suggests

$$
\limsup_m(\log m)^{3/2}E(1/2+x,V_m)>0.
$$

For the signed Brownian path use the real-zero pair and adjust constants. The extension to general fractional Brownian motion still needs covariance control for the contrast matrix. Integrating $|B|$ preserves the zeros through factors $z^{-r}$, but requires new vanishing-moment contrast details. These are companion results to audit, not prerequisites of the Cantor project.

### 13.3 Oracle loophole

Very close knots make individual coefficients unbounded at fixed $L^2$ norm. For signed Brownian translates the cumulative coefficients $A(t)=\sum_{t_j\le t}\beta_j$ are the natural object. For deterministic $A$,

$$
g(x)-a=\int_0^x A(x-s)\,dB(s),\qquad
\mathbb E\|g-a\|_2^2=\int_0^1(1-t)A(t)^2\,dt.
$$

The identity for deterministic coefficients does not give a uniform lower bound for path-adaptive coefficients. A possible route is to control $\Delta_\delta A$, a step function supported on a union of at most $m$ short intervals. Prove a uniform Gram estimate for normalized moving Brownian increments over arbitrary disjoint intervals at all small scales. For $|B|$ also locate a common sign-preserving observation window. This remains open in the handoff.


## 14. Local implementation and experiment plan

### 14.1 Suggested repository split

| Path in a future repo | Contents |
|---|---|
| README.md | Question, main claims and status ledger |
| notes/design.md | §§3–5, especially the proof audit of D |
| notes/duality.md | §§7–10 |
| notes/statistics.md | §§6 and 11 |
| notes/other-generators.md | §§12–13 |
| src/cantor.py | Vectorized CDF, cylinder moments and masses |
| src/design.py | Triadic, shared stratified, random and free-knot designs |
| src/project.py | Inner products and rank-revealing solvers |
| tests/ | Exact identities, scaling, endpoint cases and condition diagnostics |
| experiments/ | Approximation curves first, then MISE |

These are suggested paths. This handoff is a single document.

### 14.2 A compact reference implementation

The following Python needs NumPy. The loop for the integer coefficients is exact with Python integers.

```python
import numpy as np

def cantor(x, p=0.5, depth=36):
    """Midpoint approximation within the last unresolved cylinder."""
    u = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
    acc = np.zeros_like(u)
    mass = np.ones_like(u)
    for _ in range(depth):
        z = 3.0*u
        left, right = z < 1.0, z >= 2.0
        acc += np.where(left, 0.0, mass*p)
        mass = np.where(left, p*mass, np.where(right, (1-p)*mass, 0.0))
        u = np.where(left, z, np.where(right, z-2.0, 0.0))
    return acc + mass*np.where(u <= 0, 0.0, np.where(u >= 1, 1.0, 0.5))

def line_coefficients(J):
    """Return integer b. The actual coefficients are (2/3)**J times b."""
    b = [1]*(3**J)
    for j in range(J):
        lag = 2*3**j
        for i in range(lag, len(b)):
            b[i] -= b[i-lag]
    return b

def stratified_line(x, m, seed=157):
    rng = np.random.default_rng(seed)
    t = (np.arange(m) + rng.random(m))/m
    return 0.5 + sum(cantor(x-u)-cantor(u-x) for u in t)/m

def triadic_line(x, J):
    M = 3**J
    i = np.minimum(np.floor(M*x).astype(int), M-1)
    return (i + cantor(M*x-i))/M
```

The generic CDF algorithm has truncation error bounded by $\max(p,1-p)^{\text{depth}}$ in exact arithmetic. Binary floating-point selection of ternary digits near endpoints adds another error source. Use exact ternary words or rational arithmetic for identities. The coefficient loop divides truncated generating series by the factors $1+z^{2\cdot3^j}$. In particular only $O(MJ)$ integer operations are needed.

### 14.3 Exact checks and a numerical sanity check

The following values were calculated with the integer recurrence. They measure cancellation for the *interpolant of the line* in the forward fair grid.

| $J$ | $M=3^J$ | $\max_i\lvert b_i\rvert$ | $\sum_i\lvert b_i\rvert$ |
|---:|---:|---:|---:|
| 1 | 3 | 1 | 2 |
| 2 | 9 | 1 | 7 |
| 3 | 27 | 4 | 47 |
| 4 | 81 | 25 | 682 |
| 5 | 243 | 352 | 23,132 |
| 6 | 729 | 11,731 | 1,913,821 |
| 7 | 2,187 | 962,611 | 397,731,998 |
| 8 | 6,561 | 199,341,604 | 212,521,309,666 |
| 9 | 19,683 | 106,359,850,030 | 297,464,368,728,296 |
| 10 | 59,049 | 148,785,265,093,966 | 1,107,102,779,611,719,118 |

Multiply each coefficient by $(2/3)^J$ before interpreting it. For $J=1,2,3$ the exact truncated convolution reproduces the all-ones vector after normalization. A separate numerical check used 5,000 points in $[0,1]$ drawn with NumPy default_rng(157), offset $u=0.371$, and a 30-level fair CDF with linear interpolation inside unresolved cells. Both D4 identities and $C(x)+C(1-x)=1$ agreed to displayed machine precision for those inputs. This tests formulas, not rates or uniformity.

For the fair local interpolation basis, on a cell of width $h$ the two endpoint functions have Gram matrix

$$
h\begin{pmatrix}3/10&1/5\\1/5&3/10\end{pmatrix}.
$$

Each has integral $h/2$. Assemble a tridiagonal Gram matrix and trapezoid weights. The empirical right side uses two updates per observation. Nonnegativity is equivalent to nonnegative knot heights. This gives a sparse quadratic program with one linear equality. It is an excellent control experiment even if the scientific focus is the free-knot family.

### 14.4 Experiments in priority order

1. **Line, no sampling noise.** Compare exact triadic interpolation, exact triadic projection, regular $m$ including $3^J\pm1$, ordinary i.i.d. knots, one-per-stratum jitter, and the equal-weight paired construction in §4. Report both the prescribed formula and the refitted LS result on the same knots. Only the latter tests the power of the span.
2. **Circle quadrature.** Evaluate the §4.3 energy using $\widehat\mu(k)=(-1)^k\prod_{j\ge1}\cos(2\pi k/3^j)$. For total weight variation $A$, truncation at frequency $K$ costs at most $A^2/(2\pi^2 K)$ in squared error. Use the estimate as a warning when the true energy is tiny. Compare with spatial quadrature and increase both truncations.
3. **Deterministic offset search.** For each $k$, sample many one-per-stratum patterns. Score by the maximum prefix $L^2$ norm in D2. The increments can be integrated by CDF primitives, or high-accuracy reference quadrature during prototyping. Save the complete offset vectors, random seeds, resolution, and error estimates. Evaluate on fresh quadrature nodes.
4. **Multiscale witnesses.** Implement $Q_{h,k}$ directly using contracted columns and exact increments of $q_j$. For each level separately measure quadrature error, the sum of errors and the remaining smoothing tail. Test affine, quadratic, smooth periodic and sharply localized smooth targets. Verify the smoothed reference using the random-digit expansion or exact moments for polynomials. Confirm rank and span equality against original columns at small $m$ with high precision.
5. **Nonlinear optimization.** Start with a paired circle design and optimize weights conditional on locations. Try unconstrained forward/backward weights next. Variable projection is attractive but the dependence on translations is rough. Use multistart derivative-free moves or smooth finite-stage continuation. Report the best witness and its knot count. An optimizer's residual is an upper bound on the oracle error.
6. **Density simulations.** Include $1/2+x$, $6x(1-x)$, a smooth density bounded away from zero and a known Sobolev-scale sequence. Compare LS, constrained LS and full density projection. Separate grid randomness, sample randomness and numerical error. Keep sampling grids independent of the sample unless deliberately studying model selection.

Numerical pitfalls include forming normal equations from almost dependent columns, arbitrary rank truncation, generator depth that decreases relative to $m$, and evaluating on the fitting quadrature alone. Track coefficient norms, effective QR/SVD rank, tolerance, held-out integrated residual and multiprecision cross-checks. A plateau in double precision is not a lower bound. For the benchmark aligned space the height parameterization avoids the entire problem. In D4, stable contracted columns are an equivalent computational basis only if all required original shifts are included. Record the actual count of distinct shifts.

## 15. Corrections, unresolved claims and first tasks for a new session

### 15.1 Corrections to the exploratory conversation

- The identity is **$2C(x)-2C(x-2/3)=C(3x)$** on $[0,1]$. The earlier missing factor changed the plot and the formula. Direct recursion outside this interval needs care.
- The two-sided fair space on a triadic grid coincides with the forward space. On general knots, reflection supplies genuinely different possibilities. The line identity is a counterexample to transferring the one-sided fixed-line obstruction without further work.
- The fair Cantor local scaling exponent $d$ does not automatically give order $1+d$. Its triadic order is exactly one.
- A poor upper bound on an inverse is not a lower bound on approximation error. The random-design claims use both a transform obstruction and a coefficient restriction.
- The lower bound $\exp[-C\sqrt{\log m}]$ is smaller than every inverse power of $\log m$ and larger than every negative power of $m$. Comparisons of root errors and squared errors change constants in these exponents.
- Positivity of a generator does not imply that real linear combinations are densities. With reflected columns even nonnegative coefficients require a mass condition. Do not transfer unconstrained rates inside the density cone without a construction.
- The CDF of a probability measure supported on $[0,1]$ always has a constant extension on the right. In contrast, extending the *generator by zero on both sides* for a Laplace calculation would change the factorization. Titchmarsh on a bounded initial segment permits truncation.
- The claimed coprime-grid result and Brownian oracle result require further proof work. No assertion of novelty has been checked. Several claims discussed as possible theorems in conversation have been deliberately downgraded here.

### 15.2 What to do next

**First**, independently try to break D2–D5. Verify all variable changes, the support overlap, scaling of the local trace bound, the choice of a common pattern, the reflected left edge and budget accounting. A written disproof or a clean proof is more valuable than another example.

**Second**, ask whether the line can beat $m^{-s_*}$. The unrestricted line problem and its restricted circle-energy version are both small enough to state on a blackboard. Explore deterministic low-discrepancy designs that exploit the exceptional Fourier coefficients of Cantor measure. Look for a lower bound using many frequency bands at once. Geometric covering alone leaves room for order two.

**Third**, determine whether minimax $H^2$ performance is possible with the original unintegrated staircase. The target approximation exponent is 2 and the target MISE exponent is $4/5$. Either a constructive upper bound or an impossibility result strictly below 2 would clarify the problem. To rule out order 2 for the whole class it suffices to give a sufficiently strong obstruction on a single smooth target. A positive result for one line alone does not suffice.

**Fourth**, analyze the $H^s$ interval around $s_*$. The current deterministic proof uses an $H^2$ trace estimate. A possible route is a frequency decomposition or interpolation combined with adaptive allocation over scales. Do not infer sharp $H^s$ rates from $H^2$ by replacing 2 with $s$ in D3.

**Fifth**, resolve in-space positivity when the density has zeros. A positive local majorant of the approximation error may be cheaper than a global vertical shift. Treat the normalization separately.

**Later**, isolate the arithmetic-of-grids paper, biased-digit phase transition, integrated-space result and Brownian companion problem. Keeping one main problem in view should prevent a repo full of plausible claims with no completely checked theorem.

### 15.3 Suggested opening prompt for a local agent

> Read §§1–6 and §15 of this file. Independently audit candidate D for the deterministic two-sided fair Cantor dictionary on $[0,1]$. Either give a complete proof with explicit lemmas or identify the first invalid implication. Check contracted-shift cost and Sobolev extension at the boundaries. Implement the exact small-grid and shared-offset identity checks before large numerical experiments. Keep the unrestricted free-knot line problem separate from the paired periodic subclass. Do not change the dictionary by adding polynomials or integrated generators. Mark every conclusion proved, conditional, empirical, or open.

## 16. Reading list and search leads

These are background references. None is offered as a citation for the new Cantor rate claims in this document.

- Thomas Ransford, [A short complex-variable proof of the Titchmarsh convolution theorem](https://arxiv.org/abs/2011.05420). The support argument in §2.
- Espen Sande, Carla Manni and Hendrik Speleers, [Sharp error estimates for spline approximation](https://arxiv.org/abs/1810.13418), and [Explicit error estimates for spline approximation of arbitrary smoothness](https://arxiv.org/abs/1909.03559). Compare the integration argument and determine how much is already known.
- Michael Unser and Thierry Blu, [Fractional Splines and Wavelets](https://doi.org/10.1137/S0036144598349435). Uniform-grid fractional approximation.
- Narcowich, Ward and Wendland, [Sobolev bounds on functions with scattered zeros, with applications to radial basis function surface fitting](https://scispace.com/pdf/sobolev-bounds-on-functions-with-scattered-zeros-with-1xexqpm2rb.pdf). Check domains and fractional exponents before using the result.
- Davis and Hu, [The Hausdorff dimension of the intersection of two middle third Cantor sets](https://mat.uab.cat/pubmat/fitxers/download/FileType%3Apdf/FolderName%3Av39%281%29/FileName%3A39195_03.pdf). Background for the translated-support questions.
- [Bernoulli convolution measures and their Fourier transforms](https://math.biu.ac.il/en/node/1508). Product-form overview. Search separately for inhomogeneous and biased digits.
- Alexandre Tsybakov, [Introduction to Nonparametric Estimation](https://doi.org/10.1007/b13794), chapter 2. Statistical lower bounds.
- Mark Rudelson and Roman Vershynin, [Hanson–Wright inequality and sub-gaussian concentration](https://arxiv.org/abs/1306.2872). Possible ingredient for the Brownian oracle problem.
- Further terms to search include periodic discrepancy for singular measures, integration in translation-invariant RKHSs, quadrature for convolutions, nonlinear approximation by translates, refinable functions, measures with prescribed Fourier decay, and saturation of approximation schemes.

The most useful single result to take forward is the prospective common-design theorem in §5. The most useful single question is still how well one can approximate $x$ using just translates and reflections of a staircase that is flat almost everywhere.

