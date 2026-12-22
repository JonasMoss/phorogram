# Referee report B on `variance-tails.md`, section 6

Scope: the proof of Theorem 1 in section 6. Lemmas 1 to 6 and Proposition 7 are taken as given (the other referee). I checked that they are used within their hypotheses.
[V] = variance-general.md, which I refereed in part. No computation was run for this report.

## Verdict

**Theorem 1 is correct, given sections 1 to 5 and [V].** No fatal error and no gap. All issues are minor: definitions to adapt and lines to add.

| Claim | Verdict |
|---|---|
| Sections 4 to 7 of [V] apply to a list $\mathcal L_T$ that does not cover $\{f>0\}$ | **Correct**, once $Z$ is redefined (issue 1) |
| Decomposition of $m$, blocks that contain $T$ | Correct (issues 1, 2) |
| $\limsup_n\operatorname{Var}m_{E_T}/n\le C(a,b)P(E_T)$, constant free of $T$ | Correct |
| Order of limits with $T$ last | Correct (issue 3) |
| One-sided problem with a forced knot at $x_0$ | Correct. The reason given is not the needed one (issue 4) |
| Agreement $m_{E_T}=Y^R$ and conditioning on $N=n$ | Correct (issue 5) |
| Limit law and variance together, Poisson and fixed $n$ | Correct |
| Centering at $\mathbb Em$ for fixed $n$ | Correct (issue 6) |
| Two regular ends at once | Correct, but not written (issue 7) |

## Issues

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Poisson model, first paragraph | minor | $Z$ of [V, Lemma 9] would contain $m_{E_T}$ |
| 2 | "$O(\text{two blocks})$" | minor | Not treated for fixed $n$ |
| 3 | "As $v\sum p_k\to v(1-p)$" | minor | For fixed $T$ the limit is $v(1-p-P(E_T))$ |
| 4 | Fixed $n$, "part of $K$ remains" | minor | Not needed, and it hides the simple reason |
| 5 | Fixed $n$, "between $x_0$ and $T$" | minor | Blocks start only at the outer end of $K$ |
| 6 | Fixed $n$, centering | minor | One line for the new term |
| 7 | Whole section | minor | Two ends need their own $K$, $x_0$, $T$ |
| 8 | Definition of $\mathcal L_T$ | minor | (C)-pieces may overlap an end |
| 9 | Section 8, status of [V] | cosmetic | The repairs in [V], sections 6 and 7, have been reread since |

**1.** [V, Lemma 9] defines $Z$ as the count of bins with first observation outside $\mathcal J$ and outside the flat pieces. For $\mathcal L_T$ this includes $E_T$, where the lemma is false in general.
*Repair:* let $Z$ count the bins with first observation in a sloping piece of $\mathcal L_T$ but not in $\mathcal J$. The proof of Lemma 9 bounds exactly this, piece by piece. Observations outside all pieces, $E_T$ and the blocks at $T$ have probability zero.

**2.** The missing part is the bins with first observation between $T$ and the end of the block that contains $T$. For fixed $T$ and large $n$ it is an A-block with $y\asymp n^{2/3}$, so the envelope gives $L^2$ norm $O_T(n^{1/3})$.
*Add:* the envelope uses data of probability $o(1)$, so the same bound holds given $N=n$.

**3.** Write the limits in two steps. For fixed $T$, letting $n\to\infty$, $r\to\infty$, $k_0\to\infty$ gives the main part with normal variance $v(1-p-P(E_T))$, and an error of variance at most $C(a,b)P(E_T)$. Then let $T\to\infty$. There are no flat pieces in an end, so $p$ and the Rayleigh terms do not depend on $T$.

**4.** In the problem on $[x_0,\infty)$ every bin starts at $x_0$ or later, so **no bin contains $K$ and every bin lies in the end**. (At a pole, on $(-\infty,x_0]$, a bin may cross $z$. Lemmas 2 and 4 treat this.) Then Lemmas 2 and 4 apply without any exceptional event, and [V, Lemma 5] is not used.
The guards refer to a smaller range of $l$, so they are only weaker. The piece "outside the outer part" in Efron–Stein is now $[x_0,\text{outer end of }K]$.

**5.** Say "between $K$ and $T$, for $T$ beyond $K$". There $\lambda\ge c_Tn$, so there are at least $c_Tn^{1/3}$ blocks for $n\ge n(T)$. This is enough, because $n\to\infty$ comes first.

**6.** *Add:* $\mathbb E[(m_{E_T}-\mathbb Em_{E_T})^2\mid N=n]\le C(x_0,a,b)(nP(E_T)+1)+o(1)$, where $\mathbb Em_{E_T}=\mathbb EY^R+o(1)$ in the Poisson model. So this term moves the conditional mean by at most $C\sqrt{nP(E_T)}+o(\sqrt n)$, which vanishes on the scale $\sqrt n$ as $T\to\infty$.

**7.** *Add:* take $K_i$, $x_0^{(i)}$, $T_i$ and the constants $a,b$ for each end, and $m_{E_T}=m_1+m_2$. In Proposition 7 for one end the other end lies in the single piece "everything outside the outer part", about which nothing is assumed. Then $\operatorname{Var}(m_1+m_2)\le2\operatorname{Var}m_1+2\operatorname{Var}m_2$.
For fixed $n$ condition $Y^{R,1}$ and $Y^{R,2}$ **separately**. Each uses data of probability at most $1-c(x_0^{(i)})$. Together they may use almost all data, but only $(s+t)^2\le2s^2+2t^2$ is needed.

**8.** If a piece of (C) lies in an end, drop it. If it straddles $r_0$, cut it there. At most two pieces per end are cut, each remainder has a finite term in (C), so the sum stays finite.

## What I rederived

**The list $\mathcal L_T$.** I went through [V] and looked for every use of the assumption that the pieces cover $\{f>0\}$.

* *Lemma 5.* Uses (5) for all intervals and $f$ on $S_k$ only. The three cases for an outer part allow any density there, a pole or a heavy tail included.
* *Lemmas 6, 7.* Shapes and guards stay inside $S_k$.
* *Proposition 8.* A gap is one independent piece, whatever it contains. The end $E_T$, together with the piece between it and the last inner block, is one gap. Only counts in $\mathcal J$ are compared.
* *(4) and the envelope.* Local: the comparison is between the first and last knot in $J$.
* *Lemma 9.* With $Z$ as in issue 1, a sum over listed pieces. (C) for $\mathcal L_T$ holds with a sum depending on $T$. That is harmless, since $T$ is fixed while $n\to\infty$.
* *Section 6.* Half-line problems and windows use Lemmas 5 to 7 only. The normal limit and the variance of $U_r$ concern finitely many pieces.
* *Flat pieces.* Lemma 10 of [V] needs that $f$ is not constant near the ends of $S$, that $W/\sqrt n$ has a continuous limit, and optimality. All hold here. The strips use the envelope on $S$.
* *Fixed $n$.* The weight involves $N(Q^c)$, which includes the count in $E_T$. That count is independent of $U'$ and of the flat paths in the Poisson model. The joint normal limit of $(U_r,N)$ and the bound for the restricted problems do not see what $E_T$ is.
  There is always a sloping $S_1$: if (C) supplies none, $\mathcal L_T$ contains pieces of the ends. It may depend on $T$, because all limits but the last are taken for fixed $T$.

**The constant.** The block grid starts at $K$, not at $T$, so it is the same for all $T$. $\mathcal T$ is the set of full blocks beyond $T$ with the end piece. It is a run of consecutive blocks, as Proposition 7 requires, and $\sum_{\mathcal T}y_j\le nP(E_T)$. The threshold $n_0(f)$ comes from $K$ alone.
So the bound holds for all $T$ beyond $K$ with one constant.

**The one-sided problem.** Full and one-sided problem have the same data beyond $x_0$. At a decoupling block between $K$ and $T$ both have the forced knot, in the full problem off an event of probability $Cn^{-9}$. Beyond this knot both solve the same problem, with the same tie rule. So $m_{E_T}=Y^R$. One such block is enough.
By Lemma 6 none exists with probability at most $Ce^{-c_Tn^{1/6}}$. Given $N=n$ the exceptional part contributes at most $n^2\cdot C\sqrt n\,(e^{-c_Tn^{1/6}}+n^{-9})\to0$ to second moments.

**Conditioning.** The density of the data on $[x_0,\infty)$ given $N=n$, relative to the Poisson model, is $\Pr(N(-\infty,x_0)=n-k)/\Pr(N=n)\le C\,c(x_0)^{-1/2}$, with $c(x_0)=P(X<x_0)>0$ because $x_0$ is inside the end. It does not depend on $T$, so the fixed $x_0$ is a good choice.

**Law and variance.** Write $m-\mathbb Em=\xi_{n}+\zeta_{n}$ with $\xi_n$ the main part for given $T,k_0,r$ (and $\theta$ for fixed $n$). $\xi_n/\sqrt n$ converges in law with uniformly integrable squares, and $\limsup_n\mathbb E\zeta_n^2/n\to0$ in the stated order. This gives convergence in law and of the variance at once. $m_{E_T}$ is not independent of the other terms, and independence is not used.

**A borderline case.** For the tail $1/(x\log x(\log\log x)^2)$ the region $\lambda\le1$ holds about $n/\log n$ observations, and $\mathbb Em$ there is of the same order. Its Poisson variance is of the same order, $o(n)$. This agrees with Proposition 7 and shows that a mean far above $\sqrt n$ does no harm.

## Taken on trust

* Lemmas 1 to 6 and Proposition 7 of the note, with constants depending on $a,b$ only, for the full problem and for the problem with a forced knot at $x_0$.
* [V]: Lemmas 1 to 7, Proposition 8, Lemma 9 (refereed by others). Its sections 6 and 7 I refereed myself. The window limit and $v>0$ from variance-clt.md.
* Not checked: the table and the remark on (T) in section 1, sections 7 and 8, the numerical checks.

## Second pass

Recheck of the rewritten section 6 only. No computation.

**Verdict: section 6 is correct. Issues 1 to 9 are resolved.** One sentence is worth adding, for two ends that overlap (a), and one phrase needs a mirror image (b).

**Correction to issue 8.** The author is right. The pieces of (C) are disjoint, so at most one of them contains $r_0$ in its interior. My "at most two pieces per end are cut" was not sharp. Nothing depended on it.

| Item | Verdict |
|---|---|
| Definition of $Z$ | Correct. Together with $U_r,D_j,Y$, the flat pieces, $m_{E_T}$ and $m_\partial$ every bin is counted once, almost surely |
| Separate $K_i,x_0^{(i)},T_i$ | Correct, with (a) for overlapping ends |
| Main variance $v(1-p-P(E_T))$ and order of limits | Correct |
| Why Proposition 7 holds for the one-sided problem | Correct |
| Blocks between $K_i$ and $T_i$, agreement | Correct |
| $m_\partial$ for fixed $n$ | Correct, wording (b) |
| Separate conditioning | Correct |
| Centering of $m_{E_T}$ | Correct |
| (C)-pieces that overlap an end | Correct |

**What I checked.**

* *Cut pieces.* A piece with $r_0$ in its interior contains points of the end, where $f'\ne0$, so it is not flat. After the cut $f$ and $|f'|$ still vary by at most a factor 2, and the length is positive. So $q>0$ and the term in (C) is finite. Flat pieces are untouched, so $p$ does not change.
* *Limits.* For fixed $T$ the listed sloping pieces have total probability $1-p-P(E_T)$. All of the errors except $m_{E_T}$ vanish on the scale $\sqrt n$ in the limits $n,r,k_0$. The bound for $m_{E_T}$ has a constant free of $T$, since the grid and $x_0^{(i)}$ are fixed. The part of the error that is left is $C\,P(E_T)$, also for fixed $n$.
* *One-sided problem.* $x_0^{(i)}$ is an inner point of $K_i$, so no bin on one side of it contains $K_i$, and all bins lie in the end or cross the pole. The proofs of Lemmas 2 and 4 use nothing else about $K$. Efron–Stein has the pieces of Proposition 7, with the data between $x_0^{(i)}$ and the first block as the last piece. At a pole this includes the incomplete block next to $K_i$.
* *Agreement.* One common decoupling block is enough. $n^2\cdot C\sqrt n\,(e^{-c_Tn^{1/6}}+n^{-9})\to0$.
* *Conditioning.* The factor is at most $Cc_i^{-1/2}$. The two ends are bounded one at a time and added in $L^2$. $C'$ depends on $c_i,a_i,b_i$ only.
* *Centering.* $|\mathbb E[m_{E_T}\mid N=n]-\mathbb Em_{E_T}|\le(C'nP(E_T)+C'+o(1))^{1/2}$ by Jensen's inequality.

**Wording.**

* (a) *Overlapping ends.* A pole at 0 and a tail at $+\infty$ may satisfy (R) on $(0,r_0]$ and $[r_0',\infty)$ with $r_0'<r_0$. Then "between $r_0$ and $T_i$" lists some points twice, and the pieces are not disjoint. *Add:* if the two ends overlap, shrink them first so that they share at most one point. (R) stays true.
* (b) *$m_\partial$ at a pole.* The part of the block at $T_i$ that is meant lies on the side of $z$, that is between the **left** end of the block and $T_i$. "Between $T_i$ and the end of the block" fits only the end at $+\infty$. Say "the part beyond $T_i$ of the block that contains $T_i$".
