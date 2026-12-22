# Learning the oracle grid from histogram counts

The sharp target and locally equisized grid family have prior art in
[Kogure](literature-histograms.md). The construction below uses direct
plug-in estimation in place of local empirical risk minimization.

See [the full-sample theorem](full-sample.md) for the practical two-resolution
pilot, optional boundary correction, and reuse of all observations.

Write $n$ for total sample size, $N$ for the independent final sample
size, $r=N^{1/3}$, and
$$
C(f)=\frac{3}{2\sqrt[3]6}\int_0^1 |ff'|^{2/3}.
$$
The [deterministic oracle theorem](optimal-placement.md) gives
$r^2\inf_P R_N(P)\to C(f)$ for every $H^1$ density. Here $R_N(P)$ is
the risk of ordinary bin counts on a fixed partition. We prove that
unknown $f$ costs nothing to first order. The first construction is
the simple plug-in rule. The second removes the extra smoothness assumption.

## Theorem 1. A single histogram pilot

Let $f$ be a fixed $H^2(0,1)$ density. No positive lower bound is needed.
Use $L=\lfloor\sqrt n\rfloor$ observations as a pilot and $N=n-L$ for
the final histogram. The following definitions are for large enough $n$
that $k=\lfloor L^{1/5}\rfloor\ge2$. Use one bin for smaller samples.

1. Set $h=1/k$. On the $k$ regular pilot cells $I_j$ form heights
   $F_j=C_j/(Lh)$ from pilot counts $C_j$.
2. Put $D_j=(F_{j+1}-F_j)/h$ for $1\le j<k$, and $D_k=D_{k-1}$.
3. With $\delta=L^{-1/10}$ set
   $$
   q_j=\max\left\{\delta,
       \left(\frac{D_j^2}{6(F_j+\delta)}\right)^{1/3}\right\},\qquad
   l_j=\lceil rhq_j\rceil .
   $$
4. Split $I_j$ into $l_j$ equal subintervals. Use only the $N$ remaining
   observations to fill the final bins.

Then the resulting density satisfies
$$
n^{2/3}\mathbb E\|\widehat f-f\|_2^2\longrightarrow C(f).
$$
For nonconstant $f$ the ratio to the best deterministic risk using all
$n$ observations tends to one. The scaled limit also holds for the
uniform density, whose oracle risk is zero.

### Proof

**Pilot errors.** Regard $F,D$ as step functions and write $g=f'$.
The usual cell average bound and multinomial variances give
$$
\mathbb E\|F-f\|_2^2\le h^2\|g\|_2^2+k/L.
$$
In the first $k-1$ cells the expectation of $D_j$ is
$h^{-2}\int_{I_j}\int_0^h g(x+t)\,dt\,dx$. This is an average over
two neighboring cells. For any $y$ in either cell the squared error
relative to $g(y)$ is at most $2h\int_{I_j\cup I_{j+1}}|g'|^2$ by
Cauchy–Schwarz. Integrating and summing, including the repeated last
difference, gives squared bias $O(h^2\|g'\|_2^2)$. The squared operator
norm of the difference rule on step functions is at most $8/h^2$ by
$(u-v)^2\le2u^2+2v^2$. Thus
$$
\mathbb E\|D-g\|_2^2\lesssim h^2\|g'\|_2^2+k^3/L=O_f(L^{-2/5}). \tag{1}
$$

**Risk conditional on the pilot.** Let $Q_j=l_j/(rh)$ denote actual
intensity. Then $q\le Q\le q+k/r$. Write $P$ for averaging on the final
partition. For each final cell subtract from $f$ a line of slope $D_j$.
The residual has derivative $g-D_j$ there. The reverse triangle inequality,
the cellwise Poincaré bound and the exact variance of a line give
$$
\left|r\|f-Pf\|_2-\left\|\frac{D}{\sqrt{12}Q}\right\|_2\right|
\le\|(g-D)/Q\|_2\le\delta^{-1}\|g-D\|_2. \tag{2}
$$
The last term tends to zero in mean square by (1).
The exact integrated variance multiplied by $r^2$ is
$\int fQ-r^{-1}\|Pf\|_2^2$.

**Comparing costs.** The plug-in intensity minimizes
$D^2/(12u^2)+(F+\delta)u$ over $u\ge\delta$ pointwise. Rounding upward
only reduces the first term. Since $\mathbb E\|q\|_2^2=O_f(\delta^{-2/3})$
by (1) and $q\le\delta+(D^2/(6\delta))^{1/3}$, we have
$$
\mathbb E\left|\int(f-F)q\right|
\le O_f(L^{-1/5}\delta^{-1/3})=o(1).
$$
For any fixed continuous $u>0$, eventually $u\ge\delta$, whence
$$
\begin{aligned}
\mathbb E\int \left[\frac{D^2}{12Q^2}+fQ\right]
&\le\mathbb E\int \left[\frac{D^2}{12q^2}+(F+\delta)q\right]+k/r+o(1)\\
&\le\mathbb E\int \left[\frac{D^2}{12u^2}+(F+\delta)u\right]+o(1)\\
&\longrightarrow\int\left[\frac{g^2}{12u^2}+fu\right]=J(u).
\end{aligned}
$$
In particular the proxy squared bias is bounded in expectation. By (2)
and Cauchy–Schwarz replacing it by the true squared bias changes the
expectation by $o(1)$. Taking the infimum over $u$ gives the upper bound
$C(f)$ by the deterministic theorem. Every realized partition has risk
at least $\inf_P R_N(P)$ conditionally on the pilot. This gives the
matching lower bound. Finally $N/n\to1$. $\square$

### What the knots estimate

Let $q_*=(g^2/(6f))^{1/3}$ on $\{f>0\}$ and zero elsewhere. When
$0<\int q_*<\infty$, the actual intensity $Q$ converges to $q_*$ in
expected $L^1$ norm. To see this, replacing $D$ by $g$ in the cube
root costs at most $C\delta^{-1/3}\mathbb E\|D-g\|_2^{2/3}$ in this norm.
Replacing $F$ by $f$ then costs at most
$C\delta^{-4/3}\|g\|_2^{2/3}\mathbb E\|F-f\|_2$ by the mean value theorem
and Hölder. Both vanish. The remaining regularized root converges by
dominated convergence since $g=0$ a.e. on $\{f=0\}$. The floor and
rounding cost at most $\delta+k/r$.

Thus the number of final cells divided by $r$ converges in mean to
$\int q_*$. Giving each bin equal mass produces the density $Q/\int Q$,
which converges in expected $L^1$ to $q_*/\int q_*$ by the normalization
inequality with factor $2/\int q_*$. The empirical distribution of right
endpoints differs from this density's CDF by at most one bin mass.

## Theorem 2. Extension to all $H^1$ densities

This version uses three independent pilot blocks of size
$L=\lfloor n^{9/10}/6\rfloor$ each, with $N=n-3L$ for the final counts.
Use one bin until the construction is defined. These exponents are chosen
for a simple asymptotic proof, not for small-sample efficiency.
The scaled risk conclusion of Theorem 1 holds for every fixed $H^1$
density. The additional blocks choose how strongly to regularize the
first pilot. No search over arbitrary partitions is needed.

**Candidates.** Use the first pilot to form $F,D$ as before. For each
integer $1\le j\le J_n=\lfloor\log n\rfloor$ clip
$(D^2/(6(F+1/j)))^{1/3}$ to $[1/j,j]$ and subdivide by upward rounding
as before. Denote the resulting averaging operators by $P_j$ and their
actual intensities by $Q_j$. Candidate 1 is a reference grid.

**Fixed candidates.** For $g\in L^2$ the triangular averaging rule for
$\mathbb E D$ converges to $g$ in $L^2$. It is uniformly bounded there
by Jensen, since each triangular weight is bounded by $1/h$ on two
neighboring cells with bounded overlap. It converges uniformly on
continuous inputs. Density and $k^3/L\to0$ now give mean-square slope
consistency without a prescribed rate. For fixed $j$, $Q_j$ converges
in probability on the product of the pilot and spatial probability spaces
to $u_j$, the clipped formula with $F,D$ replaced by $f,g$.
Indeed $k/r\to0$ and the clipped map is continuous on $F\ge0$.
Apply (2) with fixed floor $1/j$ and then replace $D$ by $g$. Boundedness
of $Q_j$ and its inverse for fixed $j$ gives convergence of the expected
scaled risk to $J(u_j)$ by dominated convergence in measure. As $j\to\infty$,
$J(u_j)\to C(f)$ since $u_j$ minimizes the regularized cost on $[1/j,j]$
and its true cost is dominated by $g^2/12+f+1$ by comparison with 1.

**Selection by two independent count tables.** On pilot blocks 2 and 3
write $A_I,B_I$ for the proportions in cell $I$. For each candidate compute
$$
S_j=-(1+1/N)\sum_{I\in P_j}\frac{A_I B_I}{|I|}
       +\frac1N\sum_{I\in P_j}\frac{A_I}{|I|}.
$$
Choose the smallest minimizing index. Conditional on the first pilot,
$\mathbb E S_j=R_N(P_j)-\|f\|_2^2$ by independence and the exact risk
identity. Crucially we bound the errors of **differences** $S_j-S_1$.

Here are details of the bound, conditional throughout on the first pilot.
Write $J=J_n$. Each grid has at most $rJ+k$ cells, mesh at most $J/r$
and reciprocal widths at most $rJ+k$. For the kernel
$K_P(x,y)=\sum_{I\in P}1_I(x)1_I(y)/|I|$, put $H=K_{P_j}-K_{P_1}$.
The quadratic difference is the average of $H(X_a,Y_b)$ over all $L^2$
cross-block pairs. Its two centered linear terms are sample means of
$(P_j-P_1)f$ minus its expectation. Their combined standard deviation is
$O_f(J/(r\sqrt L))$ by boundedness of $f$ and the cellwise bias bound.
After removing these terms and the mean, the remaining kernel has zero
conditional expectation in either argument. Distinct pairs are therefore
uncorrelated, including pairs sharing one observation. Its standard
deviation after averaging is at most
$$
\frac{\|H\|_{L^2(f\otimes f)}}{L}
\le\frac{\|f\|_\infty(\sqrt{\#P_j}+\sqrt{\#P_1})}{L},
$$
since centering is orthogonal projection and $\iint K_P^2=\#P$.
The remaining linear count term has standard deviation at most
$2(rJ+k)/(N\sqrt L)$. Bounding the maximum by a sum yields
$$
r^2\mathbb E\max_{j\le J}
|(S_j-S_1)-(R_N(P_j)-R_N(P_1))|
\lesssim_f r^2 J\left(\frac{J}{r\sqrt L}+
\frac{\sqrt{rJ+k}}{L}+\frac{rJ+k}{N\sqrt L}\right)=o(1).
$$
Indeed $k=o(r)$ and the three terms are respectively
$O_f(J^2 n^{-7/60})$, $O_f(J^{3/2}n^{-1/15})$ and
$O_f(J^2 n^{-9/20})$.
The minimizing candidate therefore has expected scaled risk at most
that of any fixed candidate plus $o(1)$, by twice the maximum error.
Take the limsup, then let the fixed candidate index tend to infinity.
The deterministic oracle lower bound and $N/n\to1$ finish the proof.
This second result asserts risk efficiency, without a knot-density claim.

## Lean verification

[SinglePilot.lean](../lean/SinglePilot.lean) proves the scaled MISE limit of
Theorem 1 as `Phorograms.Pilot.square_root_pilot`. It uses the integral
form of the two Sobolev derivatives and iterated expectations for the
independent samples. The proof works directly with fine grids, without
assuming the limiting oracle formula. [LEAN.md](../LEAN.md) maps the files.
The comparison with the infimum over unrestricted deterministic grids
uses the separate written oracle theorem. The knot-density result and
Theorem 2 have not been formalized.
