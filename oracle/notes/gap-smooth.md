# The gap for smooth positive densities: a proof made for Lean

*By an AI agent. A shorter proof of a special case of [count-gap.md](count-gap.md) = [CG], built from what is already in Lean. Status: see section 6.*

## 1. Results

Let $f$ be a density on $[0,1]$, positive and $C^2$ there. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms of $n$ observations.

**Theorem 1 (uniqueness).** If $f'$ has no zero, then for each $k$ the best histogram is unique with probability at least $1-n^{-k}$, for all large $n$.

**Theorem 2 (gap).** If $f'$ has finitely many zeros, all of finite order, then there is $\varepsilon>0$ with
$$
\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}\qquad\text{for all large }n .
$$

*Finite order* at $z$: $|f'(x)|\asymp|x-z|^\alpha$ near $z$ for some $\alpha>0$, on each side. Examples: all non-constant analytic $f>0$, and all $f$ with $f''\ne0$ at the zeros of $f'$.

Compared with [CG]: no condition on convexity, a power of $n$ is saved, but no flat pieces, zeros, poles or infinite ends.

**Conventions.** As in [CG, section 2]. A knot is a pair $(t,i)$ of a place and a number $i$ of observations to its left, $F_n(t-)\le\frac in\le F_n(t)$. $W=F_n-F$. $P[a,b]$ is the mass of $f$. A knot is *shared* if all best histograms have it, with the same number $i$.

## 2. The parts

**Part A (common knots).** Almost surely, if a best histogram has a knot with nonzero force, the knot is shared. This is [CG, Lemma 1], for $f$ continuous on $[0,1]$.

**Part B (rigidity).** There is a constant $c_0>0$ with the following property. Let $f$ be $C^2$ and strictly monotone on $J=[a,b]$, $f\ge\mathfrak m>0$, let $e$ be one of the two ends, and
$$
I:=\int_a^b\Bigl(|f'(x)|+\Bigl|\int_e^x|f''|\Bigr|\Bigr)dx\le c_0\mathfrak m. \tag{2.1}
$$
Let $P,Q$ be best histograms between the same knots at $a$ and $b$. If all inner knots of both are stationary, and all heights are at least $\frac12\mathfrak m$, then $P=Q$.

*Proof.* The proof of [CG, Lemma 2] with one change. There convexity is used in step 4 only. $D=A_P-A_Q$ is Lipschitz, $D(a)=D(b)=0$, and $|D|\le2c$. Integrate $\psi(x)-\psi(e)=2\int_e^xf'dD$ by parts:
$$
|\psi(x)-\psi(e)|=2\Bigl|f'(x)D(x)-\int_e^xDf''\Bigr|\le4c\Bigl(|f'(x)|+\Bigl|\int_e^x|f''|\Bigr|\Bigr),\qquad\int_J|\psi-\psi(e)|\le4cI .
$$
As $\operatorname{osc}_Jf\le\int_J|f'|\le I$, the other steps give $\int_J|\beta|\le16cI$ and $|J|\,|\psi(e)|\le2(16+4)cI$. So $2c\le\int_J|\rho'|\le\frac2{\mathfrak m}(40+4+16)cI$, that is $c\le\frac{60I}{\mathfrak m}c$, and $c=0$ if $I<\mathfrak m/72$. $\square$

If $f'$ is monotone, then $|\int_e^x|f''||\le|f'(x)|$ for the right choice of $e$. So (2.1) contains the convex and the concave case. If $f\in C^2[0,1]$, then (2.1) holds on *every* interval that is shorter than some $\delta(f)>0$. Nothing about the size of $f'$ is needed, so critical points do no harm here.

**Part C (shared knots).** The cuts in the Lean proof of the normal limit (`Ready.splits`) are places $\tau$ such that every marked minimizer on every interval around the block has the knot $\tau$, with the left count. In particular they are shared knots.

**Part D (agreement).** Let $f>0$ be $C^2$ on $[0,1]$. There is $\delta>0$ such that almost surely the following holds for all $a<b$ with $b-a\le\delta$. If there are shared knots at $a$ and at $b$, $f$ is strictly monotone on $[a,b]$, and there are at least $\frac34nP[a,b]$ observations between the two knots, then all best histograms agree between $a$ and $b$.

*Proof.* Let $P,Q$ be best. Let $\mathfrak m=\inf_{[a,b]}f$. For $\delta$ small $\operatorname{osc}_{[a,b]}f\le\frac1{80}\mathfrak m$. The mean of $H_P$ over $[a,b]$ is at least $\frac34\mathfrak m$, so some bin has this height, and heights differ by at most $2\operatorname{osc}f$ by [CG, (2.3)]. So all heights are at least $0.72\,\mathfrak m$. Cut $[a,b]$ at all knots of $P$ or $Q$ with nonzero force. By part A they are shared. Between two neighbours the inner knots of $P$ and of $Q$ are stationary, since a knot of $Q$ with nonzero force is one of the cuts. $P$ and $Q$ are best between two shared knots, because one may exchange a part. The infimum of $f$ on a part is at most $\frac{81}{80}\mathfrak m$, so the heights are at least half of it. Part B applies to each part. $\square$

## 3. Proof of Theorem 1

Cut $[0,1]$ into blocks of length $\asymp bn^{-1/3}$. In a row of $r$ consecutive blocks there is a cut in the middle half of one block, up to a probability of $Ce^{-c\sqrt r}$ (Poisson model, `exists_sideCuts`). Take $r=\lceil\log^3n\rceil$. All rows have a cut, up to a probability $Cne^{-c\log^{3/2}n}$, and a factor $C\sqrt n$ more for fixed $n$. The cuts, $0$ and $1$ are shared knots with distances between $\frac b4n^{-1/3}$ and $Cn^{-1/3}\log^3n$. Off an event of probability at most $2e^{-c n^{1/3}}$ (Dvoretzky, Kiefer, Wolfowitz, or Hoeffding on a grid) $|W|\le\eta n^{-1/3}$ on $[0,1]$, with $\eta$ so small that all pairs of neighbours have at least $\frac34nP$ observations between them. Part D applies to each pair. $\blacksquare$

## 4. Proof of Theorem 2

Poisson model first. Let $Z$ be the set of zeros of $f'$ and $\alpha$ the largest order.

*Shells.* Around $z\in Z$ take the shells $r_{j+1}\le|x-z|\le r_j$, $r_j=\vartheta2^{-j}$, for $j<J$, where $J$ is the first $j$ with $2^{j+1}>n^{1/(4+2\alpha)}$. What is left are the *core* $|x-z|\le r_J$, and the *outside*: finitely many intervals on which $|f'|$ is bounded below. A shell has two sides, and each side is an interval.

*Cuts in a shell.* An affine map takes the shell to an interval of the problem $(g,N)$, where $g$ is a positive density on $[0,1]$ that belongs to a class with constants which do not depend on $j$ and $n$, and $n\le N$, $N^{1/3}\le2n^{1/2-e}$, $e=\frac1{12+6\alpha}$ (`exists_shell_density`, `shell_units`). The image has length $q$ with $N^{1/3}q\ge cn^e$. So the image contains at least $cn^e$ blocks of length $\asymp bN^{-1/3}$, and by `exists_local_cuts` every row of $r=\lceil\log^3N\rceil$ consecutive blocks has a cut, off an event of probability $\le CNe^{-c\log^{3/2}n}$. A cut for $(g,N)$ on the image is a cut for $(f,n)$: an affine map changes the costs of all partitions of an interval by a common factor.

*Agreement.* Call the first and the last cut in a side of a shell, and in a part of the outside, its *end cuts*. Neighbouring cuts between them are at most $C(\log^3n)$ blocks apart, so for $(f,n)$ at most $Cr_jn^{-e}\log^3n\le\delta$. They are at least half a block apart, and a block has expected $nP\asymp N\cdot N^{-1/3}=N^{2/3}$ observations. So with probability $1-Ce^{-cn^{2/3}}$ or better all pairs have at least $\frac34nP$ observations between them. By part D all best histograms agree between the two end cuts. This is uniform in $j$: part D does not see the size of $f'$.

*What is left.* Between the last end cut of one piece and the first end cut of the next there are at most $2r+2$ blocks, of two neighbouring shells. The core has the end cuts of the shell $J-1$ around it. If $z$ is an end of $[0,1]$ there is one side only. All in all there are at most $C(J+1)$ intervals $L_i$ between end cuts, and by additivity at cuts
$$
m^+-m^-\le\sum_im^+(L_i).
$$
In the problem $(g,N)$ the count of a row of $r$ blocks is at most $Y$ with $\|Y\|_q\le C_q\,rN^{1/3}$ (`envelope_row`), hence at most $C_qn^{1/2-e}\log^3n$. For the core take $j=J$: the image has length $q_J$ with $N^{2/3}q_J\le Cn^{1/2-e}$ (`shell_units`), and by `envelope` its count has norm at most $C_qn^{1/2-e}$. So
$$
\Bigl\|\sum_im^+(L_i)\Bigr\|_q\le C_q\,n^{1/2-e}\log^4n .
$$
Off the good events use $m^+\le N_{\rm Poisson}$.

*Fixed $n$.* $\Pr(N_{\rm Poisson}=n)\ge c/\sqrt n$. So a variable $D\ge0$ of the Poisson model has $\mathbb E(D\mid n)\le(C\sqrt n\,\mathbb ED^q)^{1/q}\le Cn^{1/(2q)}\|D\|_q$. Take $q$ with $\frac1{2q}<\frac e2$. $\blacksquare$

## 5. What is already in Lean

| Used | Lean |
|---|---|
| Best histograms with counts at the knots, attained, meaning of the loss | `FreeCuts`: `IsOptimal`, `exists_optimal`, `isOptimal_iff` |
| Split identity | `FreeCuts.split_identity` |
| Rademacher's theorem | Mathlib |
| Cuts in rows of blocks, uniform in a class | `CountClt`: `exists_sideCuts`, `exists_local_cuts` |
| Shells and their densities | `exists_shell_density`, `shell_units`, `Zoomed` |
| Bounds for counts | `envelope`, `envelope_row` |
| Poisson to fixed $n$ | `defect_transfer` and its proof |

New: parts A, B, D, the way from cuts to shared knots, and the sums in sections 3 and 4.

## 6. Status

Not refereed yet.
