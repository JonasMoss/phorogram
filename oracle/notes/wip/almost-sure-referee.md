# Referee report on `oracle/notes/almost-sure-lean.md`
  
  ## Overall
  
  I tried to break every step and found no fatal gap. The proof is correct after small repairs. All repairs are local; none changes an exponent, a constant that matters, or the architecture. The dangerous places (Lemma 5, Lemma 7, order of constants in Lemma 11) are right. The most useful findings for the formalization are R1 to R5 (missing hypothesis or wrong literal statement) and S1 (a simplification of Lemma 11).
  
  ## Verdicts
  
  | Item | Verdict |
  |---|---|
  | (3.1), full bins, completion | correct |
  | (A1), (A2) for all counts of section 9 | correct, but a measurability axiom is missing (R1) |
  | Definition of a state, $J=1$, $J=K$, $q=1$ | correct after repair (R2) |
  | Lemma 1 | correct with R2 |
  | Lemma 2 | correct after repair (R1) |
  | Lemma 3, (4.2), Lemma 4 | correct |
  | Lemma 5, Corollary 6 | correct |
  | Lemma 7 | correct (small misquote, R7) |
  | Lemma 8, (6.2) | correct |
  | Lemma 9, Theorem 3 (a) | correct |
  | Lemma 10.1 | correct |
  | Lemma 10.2 | correct after repair (R3, R4) |
  | Lemma 11 | correct (two steps too short, R5, S1) |
  | Theorem U | correct |
  | Theorem 3 (b), Theorem 1 | correct |
  | Claim on windows, Theorem 2 | correct after repair of constants and hypotheses (R3, R6, R8) |
  
  ## Problems, by severity
  
  **R1. Missing hypothesis (A3): measurability of $\mathcal A_J$ (section 3, Lemma 2).** (A1) and (A2) do not imply that $W_J^\eta$ is measurable. "For fixed break points everything is a measurable function" is false for a general $\mathcal A_J$. Example: $\mathcal A_J(P)=\#P\cdot\mathbf 1\{\text{the smallest observation in }I_J\text{ lies in }E\}$ with $E$ not measurable. It satisfies (A1) and (A2). Repair: add
  
  * (A3) for each $n$ and each fixed finite $P$ with rational ends (or ends $z_J$), the map configuration $\mapsto\mathcal A_J(P)$ is measurable for $\sigma(N(S):S\subset I_J\text{ Borel})$. It is defined for configurations of every size and with ties, and (A1), (A2) hold for these too.
  
  The last part matters because Lemma 9 evaluates $Y_J$ on Poisson samples, whose size is not $n$. With ties a full bin can fail to have exactly one up-crossing. So define $a(b)$ as the indicator that *some* observation in $b$ is an up-crossing of the given kind. All counts of section 9 satisfy (A3) if $Z$, $D_n$, $G$, $\omega_j$ are Borel. For $\{x_{(j)}\in D\}$ write the order statistic as $\inf\{q\in\mathbb Q:N[l,q)\ge j\}$. In `independent_regions` the index type $\kappa$ is arbitrary, so one may use all Borel subsets of $I_J$.
  
  **R2. Definition of a state for $J=1$, $q=1$ (and $J=K$).** "If $J=1$ the first cell is a bin" contradicts "if $q=1$ the single cell may be free". The first reading breaks Lemma 1: a bin $[0,r)$ of $B$ with $r>z_1$ restricts to the single cell $[0,z_1)$, which must be free. Repair: a cell may be free iff its left end is $z_{J-1}$ and $J>1$, or its right end is $z_J$ and $J<K$. Lemma 5 works with this: every free cell touches an interior block end, so it is shortened or dropped.
  
  **R3. `exists_good` does not say that the intervals of $K_0$, or those of $G$, are disjoint.** The Lean statement gives only $0\le q_1<q_2\le1$ and $f>0$ for $q\in K_0$, and $p\subset q$ for $p\in G$. The note uses disjointness silently in three places.
  
  * Lemma 10.2, $\sum(wT)^3\le40\Lambda T/c^2$. Without disjointness insert the factor $|G|$. Harmless, since $\varrho$ is chosen after $G$.
  * (9.1), where $\sum_{q\in K_0}$ `badUps` is written as one count over $K_0$. Apply Theorem U to each $q$ separately with $\varepsilon/|K_0|$.
  * The windows $\omega_j\subset K_0$. Do them for each $q$, or for the union with $|K_0|$ uses of `few_windows_loss`.
  
  Alternative: re-export disjointness. The proof has it (`Family.sep`, up to common end points).
  
  **R4. Lemma 10.2, arithmetic and symbols.** From $\mathbb EV\le\frac{\varepsilon\delta}{40}T^2$, Markov's inequality gives $\mathbb P(V>\frac\varepsilon{10}T^2)\le\delta/4$, not $\delta/8$. Use $\frac{\varepsilon\delta}{80}$. Also the $\Lambda$ inside the proof of part 2 is not the $\Lambda$ of the statement. It is $M+1$ with $M$ from `budget_tight` at level $\delta/8$, and one needs $e_1\le1$. The correct order is: $\Lambda$; $K_0$ and lo from `exists_good`; $\delta_0$ from `sample_small`; $\rho\le\delta_0/32$; $G,a,c,C_1$; $e_1$; $\varsigma$; $\varrho$; $n$. It is not circular. The number of parts must be counted as well as their length: short parts meet at most $4K|G|(\sup f\,\varrho+2)=o(T)$ windows, long ones at most $(\sup f+2/\varrho)\sum wT$.
  
  **R5. Lemma 11, step 2: "full bins of $B$ are bins of $B'$" is not in `exists_completion`.** The Lean statement gives equal histograms, `occupied C = ups B` and the bound on sizes, but nothing on knots. The fact is true and follows from what Lean has:
  
  * Refinement is the last clause of `exists_noContact`.
  * If $[l,r)$ is a full occupied bin of $B$ and $[l',r')$ is the occupied bin of $C$ holding one of its observations, then $Y(l)=Y(r)=Y(l')=Y(r')=0$. No zero lies inside either bin, so $l=l'$ and $r=r'$.
  
  State this as a lemma: two partitions with the same histogram, $C$ without contacts. Then each occupied bin of $C$ lies in a bin of $B$, and each full occupied bin of $B$ is a bin of $C$.
  
  **R6. Hypotheses of Theorem 2.** `bad_pieces` needs $W_n(X,\cdot)$ measurable and nonnegative, $r_n$ integrable, and $g_n$ in $L^2$ and absolutely continuous on the path. Add this to (D). Also, the set $D_n$ depends on $r_n$, so the exceptional null set depends on the sequence $(r_n)$. The sentence "the exceptional set does not depend on the pilot, except through its conditions" should say this. One null set serves all pilots with the same $(r_n)$, not all pilots at once.
  
  **R7. Misquote in Lemma 7, step 1.** `thin_majorant` takes its constants from `cell_charge` (in `Window.lean`), not from `general_charge_moments`. `cell_charge` also has all moments, uniformly in $f$ and $n$, so nothing is lost. The proof of `thin_majorant` does bound $\sum w_i$ (times the moment bound $M$) by its bracket, as claimed. The $p$-th moment version needs $M_p$ and $M_{4p}$.
  
  **R8. Constants that do not add up as written.**
  
  * Claim on windows: the total is $2\varsigma\lambda T^2+2\varepsilon T^2+\varepsilon T^2+K\le(5\varepsilon+o(1))T^2$ for $\varsigma=\varepsilon/\lambda$. Rescale $\varepsilon$.
  * $Z_n$ there has up to $K|K_0|$ components, not $K$ or $2K$. Still $o(T)$.
  * In section 9 the $\le K$ bins that cross block ends enter the *hypothesis* of Theorem U too. So take $s=-c_f+\varepsilon$ and so on.
  * The bound $p\ge155$ is only needed for failure probability $n^{-2}$. Summability needs $KT^{-p\varpi}\le T^{-3-\epsilon}$, so $p\ge81$ is enough. Theorem 3 (a) uses $\eta=0$, hence no $p$ at all.
  
  ## What I recomputed
  
  **(A1), (A2).** For a move of the ends by $\delta_l,\delta_r\ge0$,
  $$\frac{x-l+\delta_l}{w+\delta_l-\delta_r}-\frac{x-l}w=\frac{\delta_l(r-x)+\delta_r(x-l)}{w(w+\delta_l-\delta_r)}\ge0 .$$
  So $Y$ falls weakly at each observation, for unequal shifts and also if one end is fixed at $z_J$. The points $l+kw/N=l(1-\frac kN)+r\frac kN$ move left. Conditions $Y\in(\alpha,\beta]$ survive. The sets $[-\beta,0]$ of `weakUps` do not, so the change to $(-2\beta,0]$ is really needed. It is fine because `sample_robust` holds for all $\beta\le\beta_0$. State (A2) with shifts $\ge0$, zero allowed. The window count $\sum_j(S_j-\lambda T)^+$ satisfies (A1), since $x\mapsto(x-\lambda T)^+$ is 1-Lipschitz and each bin has one up-crossing.
  
  **Lemma 5.** All cases hold.
  
  * $x$ exists since $z_{J-1}\le z_J-1/T$.
  * A cell cut at both ends keeps length $\ge\frac1K-\frac4T$.
  * If the left and right choices are different cells, then $y\le x$.
  * $b_{J-1}<a_J$ once $K<T/6$.
  * Empty bins and small counts play no role, since only (4.2) is used.
  * A free single cell is cut twice and becomes one bin.
  * Additional cost $\le3KT^\varpi+36T\int_{\mathcal W}f'^2$, with $KT^\varpi\le T^{0.24}$.
  
  **Lemma 7.** All steps hold.
  
  * The mass is affine in $\gamma$, so no intermediate value argument is needed:
  $$\gamma=\frac{1-\int_{I_J}f-\frac{f(z_{J-1})+f(z_J)}{8K}}{1-\frac5{4K}}\to1\quad\text{uniformly in }J .$$
  * $\tilde f\in H^1$, $\sup\tilde f\le\sup f+4$, $|\tilde f'|\le4K(\sup f+4)$ next to $I$.
  * The mass between $I$ and a point at distance $y\le\frac1{4K}$ is at least $2K\gamma y^2\ge Ky^2/2$. So $\varrho=\sqrt{2/(KT)}$ works if $T\ge32K$. Zeros of $f$ inside $I$ or at its ends do no harm.
  * $T^{7/4}\le T^2/K$ needs $K\le T^{1/4}$. $T\varrho K^2\le CT/K$ needs $K^{5/2}\le CT^{1/2}$, that is $K\le CT^{1/5}$, and is sharp there.
  * The constant $C$ in the event does not depend on $p$. `thin_majorant` is uniform in the density, so $\tilde f$ may depend on $n$ and $J$. No "for large $n$ depending on $f$" theorem is applied to $\tilde f$.
  * $J=1,K$ cause no problem, since the block is moved to $\frac12$.
  
  **Lemma 8, (6.2), Lemma 9.** $Y_J\le\frac{2\eta}TU_J+48\eta W_J^0$ and $-Y_J\le\frac\eta TU_J+24\eta W_J^0$, so the stated bound holds for $\eta\le\frac1{48}$. Bad blocks: $T^{1+\varpi}K^{-1/2}=T^{0.94}$. Good blocks: $T^{1.88}+T^{1.9}$. Hoeffding's exponent is $\varepsilon^2T^2/(2\sum R_J^2)\ge c\varepsilon^2T^{0.1}$, and the factor $C\sqrt n$ is absorbed. $c_n$ does not depend on $\varepsilon$. `iid_transfer` is for measurable events in `Batch` with Poisson mean $n$, as used. For Theorem 3 (a) one needs $nq_n=o(T)$, which holds.
  
  **Lemma 11, Theorem U.** Not circular. $C',C'',\Lambda_2$ depend on $f$ only and are uniform in $\eta\le\frac1{400}$ ($72\eta\le0.18$). Then $e_1(\varepsilon,\delta)$, then $\eta$ with $2C''\eta\le\min(e,e_1)$, then $n$. Probabilities: $\frac12$ minus a total of $\frac14$ for the other events, then $\frac14+\frac78>1$. Losses in step 2: $\frac\varepsilon4+(\frac\varepsilon4+o(1))\le\frac{3\varepsilon}4$. The final inequality holds with $4\varepsilon+o(1)\le5\varepsilon$.
  
  **(9.1).** It matches `contacts_card` with $S=\emptyset$. For $g=f$, $r=0$, minimal length $2/(nM)$, `exists_slope_set` gives $\int_P|f'-a|\le\frac c8|P|$ off $D_n$. So a bad piece always lies in $D_n$. `card_gain` is uniform over samples, pilots and partitions, which Theorem 2 needs. $n^3\tau_n=T^2\cdot n^{7/3}\tau_n=o(T^2)$.
  
  **Numerical check.** An exact rational test (a script that is not kept) passed. It covered 21123 completed bins (many observations exactly on knots) for fullness, counts, a single up-crossing and shift invariance of $(-1,0]$, $(-\frac15,0]$, $(-1,-\frac45]$. It also covered 20000 random pastes with 2 to 4 blocks for the structure claims of Lemma 5.
  
  ## Remarks for the formalization
  
  **S1. Simplify step 1 of Lemma 11.** Drop $B_1,B_2$ as defined. Let $B_{\rm even}$ keep *all* bins of $\pi_J$ for even $J$ and use regular bins in the odd blocks. Let $B_{\rm odd}$ be the reverse. Join the ends exactly as in step 3 of Lemma 7. Then
  $$m\le S(B_{\rm even})+S(B_{\rm odd}),\qquad nL(B_\bullet)\le c+\Lambda_0T+o(T),$$
  with no cut bins and no use of Lemma 5. The bins of $\pi_J$ inside $\mathcal W$ are bounded by $S(B_{\rm even};\mathcal W)+S(B_{\rm odd};\mathcal W)$. One extension lemma ("a state extends to a partition that keeps its bins") then serves both Lemma 7 and Lemma 11.
  
  **S2. The regular partition.** Its loss bound $\Lambda_0T$ does not follow from $\Omega_n$, which gives only $T^{1+\varpi}$. It needs the mean bound $\sum_b\mathbb E(N(b)-nF(b))^2/(nw)\le\sup f\cdot\lfloor T\rfloor$ and Markov's inequality. `Dens.cheap` is not enough as stated: it gives *some* partition $C$, and its proof uses $\lceil T\rceil$ bins, which are shorter than $1/T$. Only the joining bins need length $\ge1/T$, but the mesh must be known. State a new lemma for the explicit grid.
  
  **S3. Completion inside a block.** Lemma 4 needs the completion of a partition of $I_J$, while Lean has it for $[0,1)$ and for $n$ equal to the sample size. Extend by the bins $[0,z_{J-1})$ and $[z_J,1)$, use `exists_noContact`, and restrict.
  
  **S4. Measurability of $U_J$.** Use the same shift argument as Lemma 2, or work with outer measure. For $J=1,K$ define $U_J$ with free cells allowed at both ends. That only enlarges it, and one lemma serves all $J$.
  
  **S5. Equality of laws.** Use $\varphi:\mathbb R\to\mathbb R$, $\varphi(x)=x-z_{J-1}$ on $I_J$ and $-1$ elsewhere. Show that the images of `densLaw f` and `densLaw f̃` agree, then take the product measure.
  
  **S6. Quantifiers.** `ups_limit`, `completed_borel`, `ups_lower`, `few_windows_loss`, `sample_robust`, `sample_small`, `exists_good`, `exists_slope_set`, `bad_pieces`, `budget_tight`, `PilotNear.attain`, `iid_transfer`, `independent_regions` and `sharp_oracle_risk` are quoted correctly, apart from R3 and R5. `completed_borel` applies to a full $B$ with $C=B$. The Mathlib names `measure_sum_ge_le_of_iIndepFun`, `infinitePi_map_restrict` and `ae_eventually_notMem` exist.
  
  **S7.** I agree with the first milestone (Theorem 3 (a) with $\eta=0$). Fix R1 and R2 in the definitions before S2 and S3 are written, since everything depends on them.
  
  ## Not checked
  
  * The proofs inside the Lean library. I read statements, plus the proofs of `thin_majorant`, `exists_good` and the completion lemmas. I ran no Lean, so I did not confirm that the statement in section 1 elaborates.
  * Section 10 and an older note, now deleted, `attainment.md`, the rejected routes, and the remarks on cross-validation beyond the existence of `cvSpline_risk`.
  * The line estimates in section 11.
  
  