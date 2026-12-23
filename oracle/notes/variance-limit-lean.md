# The limit of the variance in Lean (M5)

This is the plan for the last milestone of `clt-lean.md`, the theorem `count_clt`. The paper proof is section 10 of that note. [S] = `sharp-count-lean.md`.

Done: Lemma 11 (`rigid_window`, `LimitRigid.lean`), the definitions (`LimitDefs.lean`), `exists_winFit` (`LimitFit.lean`), `winFit_count` (`LimitCount.lean`), all in `oracle/lean/CountClt/`. So are `winFit_cost` and `winFit_chain` (`LimitStep.lean`, `LimitMesh.lean`, `LimitChain.lean`); section 4 has the full proof.

## 1. Result of the second reading of section 10

I found no gap. The statements below differ from section 10 in six places. Each change makes the proof shorter, or fits it to the Lean files as they are now.

1. **Lemma 11 needs no events.** For one path let $\pi,\pi'$ attain $V_{-\eta},V_\eta$, and let $z=\eta L/a$. With $\sigma=\sum_e\frac{\mathcal D_e+2z}{2t}+2\sqrt{r(V_0+z)}$ we have $|I_\pi-I_{\pi'}|\le\sigma$ on $[0,L]$, and $\omega\le2\sqrt{zL}+2\sigma$. So
$$0\le A^-_\eta-A^+_\eta\le\frac L{a^2}\bigl(3\sigma+2\sqrt{zL}\bigr).$$
   This is linear in $\mathcal D_e$. Since $2\sqrt{V_0+z}\le1+V_0+z$ and $\mathbb EV_0\le1+\frac{L^3}{12}$, the mean is for $z\le1$ at most
$$\frac L{a^2}\Bigl(\frac{6L}r\Bigl(\frac{C_1t}2+\frac zt\Bigr)+3\sqrt r\Bigl(\frac{L^3}{12}+3\Bigr)+2\sqrt{zL}\Bigr).$$
   Choose $r$, then $t$, then $\eta_0$. The numbers $\nu$ and $\varrho$ of 10.2 are not needed.
2. **Lemma 12 is only needed in probability.** Let $X\ge0$ be the scaled count, $A\ge0$ the function of the mesh and $M\ge1$. If $\mathbb P(|X-A|>\vartheta)\le\vartheta$ then $\mathbb E|\min(X,M)-\min(A,M)|\le\vartheta(1+M)$. The step in 10.4 uses nothing else about $X-A$, because $\mathbb EX^4\le C_L$. So the energy of $B$ can be bounded by a constant $\Lambda(L,\vartheta)$ first. The existing lemmas on up-crossings (`sum_cells`, `dens_tube`) are for a fixed bound of the energy, so they fit better.
3. **One factor for all cells.** Divide the centred counts of the $k$ cells of $I_n$ by the common number $\sqrt{n\int_{I_n}f/k}$, and not by their own standard deviations. The limit law is the same, and then the path of the mesh model is the sample path up to a factor $1+o(1)$ that does not depend on the cell. Put the sign of $f'$ in the same place. Then the function $A$ is the same for increasing and decreasing densities, and no separate argument for $f'<0$ is needed.
4. **The mean $a_L$ is not needed** for `count_clt`. The limit of $\mathbb Em$ is not part of a statement.
5. **Equal probabilities in place of equal $H$ length.** `window_clt` allows windows with probabilities between $\frac cK$ and $\frac CK$, as 10.5 says. But the transfer to fixed $n$ in `exists_approx` cuts at the median, and the grid of 10.5 does not have the median as a knot. That can be repaired, but the existing `HalfGrid` can stay, by this argument.
   * For $f_0(x)=\frac1{(2-x)\log2}$ we have $f_0'=\log2\cdot f_0^2$, so $f_0\ell$ does not depend on $x$. Windows of equal probability then have equal length in local units. Hence $w\to\frac{v_{L'}}{L'}$ with $L'=cL$, and (8.4) for this one density shows that $\frac{v_L}L$ converges as $L\to\infty$. This defines $v$, and $v>0$ by `count_normal` for $f_0$.
   * For a general $f$ the windows of the `HalfGrid` have lengths $L(x)$ in local units between $L_1$ and $CL_1$, and $\sum_aN_0(z_a)L(z_a)=n(1+o(1))$. If $|\frac{v_L}L-v|\le\vartheta$ for $L\ge L_1$, then $|V-v|\le2\vartheta$ for large $n$. The uniformity over the windows follows by contradiction: take a window for each $n$, and a subsequence on which $L(z_a)$ converges. No continuity of $L\mapsto v_L$ is needed.
6. **Step 1 of 10.3.** `contact_gain` is applied to one contact at a time, in its bin of $B$. The partition without contacts is not needed. The identity "up-crossings = occupied bins + contacts" for a window follows from `ups_eq` for the scaled sample `unitSample`, which has any size.

Points that I checked on paper and that are correct as written: the order of the constants in 10.3 has no circle, and $k$ does not depend on $f$; $\Lambda$ depends only on $L,\vartheta$, since the cost of $B$ is at most $\frac{(\Delta W)^2}L+\frac{L^3}{12}+1+o(1)$; the constant $C_f$ in (8.4) does not depend on $L$ (`defect_variance` has one $C$ for all $K$ and all windows); the high bins of step 1 have at most $\text{cost}(B)$ contacts in all; $\mathbb E\,[A\sum g_i]=0$ also for the truncated $A$; `window_tv` applies to $m$, $m^2$ and $m\cdot(\nu-\mathbb E\nu)$.

The riskiest line was 4 (`winFit_chain`), which is done. Its proof is written out in section 4. The statement is the short one of the referee ([window-near-referee.md](../reviews/window-near-referee.md), section 3). It does not mention a mesh chain.

## 2. Table

The sizes are guesses. They include a factor of about 1.4 on my first guess. The last five lines of the main target took 2.1 times their guess, so 5000 lines in all are possible.

| | Statement | From | Lines | Risk | Needs |
|---|---|---|---:|---|---|
| 1 | `rigid_window` (Lemma 11) | `slope_compare`, `second_mean`, `inner_knot`, `bump_close`, `Mesh.cell_tube` | **done, 311** | | |
| 2a | `exists_winFit` | `winCounts`, `PartOn` | **done, 144** | | |
| 2b | `winFit_count` (10.3, step 1) | `exists_index`, `contact_piece`, `contact_gain` | **done, 365** | | |
| 3 | `winFit_tube` (step 2) | `cell_bounds`, `SampleCell.cell_tube`, `cell_robust`, `unit_tube`, `unit_robust`; a version of `sum_cells` for one window | 500 | medium | |
| 4 | `winFit_cost`, `winFit_chain` (step 3) | `split_square`, `charge_round`, `bias_near`, `window_pairs`; the pattern of `point_close` and `from_knot` | **done, 1565** | | |
| 5 | `winNoise_tendsto` | `charFun_row`, the pattern of `cellVec_tendsto` | 250 | low | |
| 6 | `window_near` (Lemma 12) | `best_tilt_le`, `gapOf_eq` | 250 | medium | 1 to 5 |
| 7 | `tiltUp_const`, `tiltUp_sum` | `slope_average`, `gaussLaw_fin` | 120 | low | |
| 8 | `window_var` (Proposition 12) | `window_tv`, `envelope` | 350 | medium | 5, 6, 7 |
| 9a | `flat_density` | | 60 | low | |
| 9b | `grid_var`, `grid_cov` | `HalfGrid`, `moments_field` | 350 | medium | |
| 9c | `exists_grid_approx` | the proof of `exists_approx` | 60 | low | |
| 10 | `count_clt` | `Approx.dev_sub`, `Approx.var`, `count_normal` | 200 | low | 8, 9 |

Open lines in all, without lines 1, 2 and 4: about 2150 by the guesses of the table. Lines 3, 5, 7 and 9 do not depend on each other. In 9c only the first lines of the proof of `exists_approx` change: $L$ is now any number above the present value, and the grid is part of the statement. It is best done in `Normal.lean` itself.

## 3. Statements

The code elaborates with `sorry` as the only warning. It needs `CountClt.LimitRigid`, `CountClt.DefectVar`, `CountClt.Normal`, `SharpCount.SharpCountMain`, `SharpCount.SampleTube` and `SharpRisk.Weak`, and it is in the namespace `OracleCount.CLT` with `GeneralPilot`, `SharpRisk`, `SharpCount`, `SharpCount.Mesh` and `OracleCount.AlmostSure` open.

Units: `unitLen` is $\ell(x)$, `unitMass` is $N_0(x)$. $n\int_{I_n}(\hat f_B-f)^2$ divided by $f(x_n)$ is the cost in local units. `tiltUp` is $A^+_\eta$, and `gapOf`$/\eta$ is $A^-_\eta-A^+_\eta$. `winNoise` is the vector $\hat g$ with the common factor of point 3.

```lean
/-- Line 1, in `CountClt/LimitRigid.lean`, namespace `OracleCount.SharpCount.Mesh`. -/
theorem rigid_window {L a ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hϑ : 0 < ϑ) : ∃ η₀ δ₀ : ℝ,
    0 < η₀ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (k : ℕ), 0 < δ → δ ≤ δ₀ → k*δ = L → ∀ η, 0 < η → η ≤ η₀ →
      Integrable (fun g => gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k) gaussLaw ∧
      ∫ g, gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k ∂gaussLaw ≤ ϑ*η

structure Smooth (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  sloped : Sloped f
  deriv_cont : Continuous g
  prim : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ z in (0:ℝ)..x, g z

def unitLen (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (f x/(n*g x^2))^(1/3:ℝ)
def unitMass (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n*f x*unitLen f g n x

structure WinSeq (f g : ℝ → ℝ) (L : ℝ) (u v : ℕ → ℝ) : Prop where
  low : ∀ n, 0 ≤ u n
  lt : ∀ n, u n < v n
  high : ∀ n, v n ≤ 1
  len : Tendsto (fun n => (v n - u n)/unitLen f g n (u n)) atTop (𝓝 L)

def tiltUp (a η δ : ℝ) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  (best (til a δ η (path δ g)) 0 k - best (cst δ (path δ g)) 0 k)/η

def winNoise (f g : ℝ → ℝ) (n : ℕ) (u v : ℝ) (k : ℕ) (w : Batch) (i : ℕ) : ℝ :=
  SignType.sign (g u) * (cnt w (u+i*((v-u)/k)) (u+(i+1)*((v-u)/k)) -
    n*∫ x in (u+i*((v-u)/k))..(u+(i+1)*((v-u)/k)), f x)/√(n*(∫ x in u..v, f x)/k)

structure WinFit (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (u v e : ℝ) (B : Bins) : Prop where
  part : FreePartition B
  left : SharpRisk.IsKnot B u
  right : SharpRisk.IsKnot B v
  near : ∀ Q, PartOn u v Q → n*sqErr f X B u v ≤ winCost f n (draw n X) Q + e

def occIn {n : ℕ} (X : Fin n → ℝ) (u v : ℝ) (B : Bins) : ℕ :=
  (B.filter fun e => u ≤ e.1 ∧ e.2 ≤ v ∧ 0 < sampleMass X e.1 e.2).card

variable {f g : ℝ → ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

theorem exists_winFit (hf : Continuous f) (hw : IsWin win) {n : ℕ} (hn : 0 < n) {u v e : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (he : 0 < e) (X : Fin n → ℝ) :
    ∃ B, WinFit f X u v e B ∧ (occIn X u v B : ℝ) = win f n u v (draw n X) := sorry

theorem winFit_count (h : Smooth f g) {β L : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {u v : ℕ → ℝ}
    (hs : WinSeq f g L u v) : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B,
      WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + 2*(n*sqErr f X B (u n) (v n))/f (u n) := sorry

theorem winFit_tube {L Λ ϑ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hϑ : 0 < ϑ) : ∃ a₀ β₀ : ℝ, 0 < a₀ ∧
    0 < β₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v →
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, FreePartition B →
        n*sqErr f X B (u n) (v n) ≤ Λ*f (u n) →
        |(ups X B (Ico (u n) (v n)) : ℝ)/√(unitMass f g n (u n)) -
          (∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/unitLen f g n (u n)| ≤ ϑ ∧
        (weakUps β₀ X B (Ico (u n) (v n)) : ℝ) ≤ ϑ*√(unitMass f g n (u n)) := sorry

theorem winFit_cost {L ϑ : ℝ} (hL : 0 < L) (hϑ : 0 < ϑ) : ∃ Λ : ℝ, 0 < Λ ∧
    ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v → ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real
        {X | Λ*f (u n) < binCost f n (draw n X) (u n, v n)} ≤ ϑ := sorry

theorem winFit_chain {L a η z ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hz : 0 < z)
    (hϑ : 0 < ϑ) : ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B → ∀ η', |η'| ≤ η →
        let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
        best (til a (L/k) η' W) 0 k ≤ best (cst (L/k) W) 0 k + η'*
          ((∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/unitLen f g n (u n)) +
          z := sorry

theorem winNoise_tendsto {L : ℝ} (hL : 0 < L) (h : Smooth f g) {u v : ℕ → ℝ}
    (hs : WinSeq f g L u v) {k : ℕ} (hk : 0 < k) {φ : (ℕ → ℝ) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C, ∀ x, |φ x| ≤ C) (hd : ∀ x y, (∀ i < k, x i = y i) → φ x = φ y) :
    Tendsto (fun n : ℕ => ∫ X, φ (winNoise f g n (u n) (v n) k (draw n X)) ∂iidLaw (densLaw f) n)
      atTop (𝓝 (∫ x, φ x ∂gaussLaw)) := sorry

theorem window_near {L ϑ : ℝ} (hL : 0 < L) (hϑ : 0 < ϑ) : ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
    ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v →
    ∀ win, IsWin win → ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real {X | ϑ < |win f n (u n) (v n) (draw n X)/√(unitMass f g n (u n)) -
        tiltUp a η (L/k) k (winNoise f g n (u n) (v n) k (draw n X))|} ≤ ϑ := sorry

theorem tiltUp_const {a η δ : ℝ} (hδ : 0 < δ) (k : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    tiltUp a η δ k (fun i => g i + c) = tiltUp a η δ k g := sorry

theorem tiltUp_sum {a η δ M : ℝ} (ha : 0 < a) (hη : 0 < η) (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    ∫ g, min (tiltUp a η δ k g) M * ∑ i ∈ Finset.range k, g i ∂gaussLaw = 0 := sorry

theorem window_var {L : ℝ} (hL : 0 < L) : ∃ V : ℝ, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ win, IsWin win →
    Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 V) ∧
    Tendsto (fun n : ℕ => cov[win f n (u n) (v n), fun w => (w.1:ℝ); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 0) := sorry

theorem flat_density : ∃ f g, Smooth f g ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0:ℝ) 1, g x = c*f x^2 := sorry

theorem grid_var (V : ℝ → ℝ) (hV : ∀ L, 0 < L → ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ win, IsWin win →
    Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 (V L))) {v ϑ L₁ : ℝ} (hL₁ : 0 < L₁) (hϑ : 0 < ϑ)
    (hv : ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (h : Smooth f g) (hw : IsWin win) {q : ℝ} {k : ℕ → ℕ}
    {p : ℕ → ℕ → ℝ} (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/C ≤ k n ∧ ∀ x ∈ Icc (0:ℝ) 1,
      2*L₁*(2*k n)*(f x*unitLen f g n x) ≤ 1) :
    ∀ᶠ n : ℕ in atTop, |varP (densLaw f) n (HalfGrid.centred win f n (p n) (2*k n)) - v| ≤ 2*ϑ := sorry

theorem grid_cov (hV : ∀ L, 0 < L → ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ win, IsWin win → Tendsto (fun n : ℕ =>
      cov[win f n (u n) (v n), fun w => (w.1:ℝ); poissonSample (densLaw f) n]/unitMass f g n (u n))
      atTop (𝓝 0)) (h : Smooth f g) (hw : IsWin win) {q : ℝ} {k : ℕ → ℕ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/C ≤ k n ∧ (k n : ℝ) ≤ C*(n:ℝ)^(1/3:ℝ)) :
    Tendsto (fun n => covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*k n))) atTop (𝓝 0) := sorry

theorem exists_grid_approx (h : Sloped f) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hw : IsWin win) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → ∃ q, ∃ p : ℕ → ℕ → ℝ,
      let k (n : ℕ) := ⌊(n:ℝ)^(1/3:ℝ)/(2*L)⌋₊
      let Y (n : ℕ) := HalfGrid.centred win f n (p n) (2*k n)
      (∀ᶠ n : ℕ in atTop, HalfGrid f q (k n) (p n)) ∧
      Approx (fun n => iidLaw (densLaw f) n) (fun n x => win f n 0 1 (draw n x))
        (fun n x => total (Y n) (draw n x)) (fun n => sigP (densLaw f) n (Y n)) ε := sorry

theorem count_clt : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f → ContDiff ℝ 1 f → ∀ count, IsExtreme count →
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n] / n) atTop (𝓝 v) := sorry
```

## 4. Proof of `winFit_chain` in full

Fix $n$ and write $u,v$ for $u_n,v_n$. Let $f_0=f(u)$, $g_0=f'(u)$, $s_0=\operatorname{sign}g_0$, $\ell=\ell(u)$, $N_0=nf_0\ell$, $D=\frac{v-u}k$, $p_i=u+iD$, $\delta=\frac Lk$ and $L'=\frac{v-u}\ell$. Then $n\ell^3g_0^2=f_0$. Let $m(y,z)=n\,\mathrm{massErr}(y,z)$ and $W$ = `path δ (winNoise ...)`, so $W_i=s_0\sqrt{\frac L{n\int_u^vf}}\,m(u,p_i)$. The knots of $B$ contain $u$ and $v$. Let
$$K(s,t)=n\int_s^t(\hat f_B-f)^2,\qquad \Phi(s,t)=\frac1\ell\int_s^t\mathrm{tri}_a\Bigl(\frac{\mathrm{gap}_B}{\sqrt{N_0}}\Bigr).$$

All errors are controlled by one number $\tau\in(0,\frac14]$, with
$$\theta=\tau,\qquad \rho=\tau\ell,\qquad \mu=\tau^2\sqrt{N_0}.$$
We assume $D\le\tau\rho$ and $\rho\le v-u$.

### 4.1 The event

Let $\Lambda$ be the constant of `winFit_cost` for $(L,\frac\vartheta2)$. $X$ is in the event if

* $0<X_i<1$ for all $i$;
* the cost of the single bin $[u,v)$ is at most $\Lambda f_0$;
* $|m(p_i,y)|\le\mu$ for all $i<k$ and $y\in[p_i,p_{i+1}]$.

*Cost.* The bias part of the cost of $[u,v)$, divided by $f_0$, tends to $\frac{L^3}{12}$, so it is at most $\frac{L^3}6$ for large $n$. The noise part is $\frac{m(u,v)^2}{n(v-u)f_0}$. By `window_pairs`, $\mathbb E\max m^4\le M(nF(I)+1)^2$ on an interval $I$, with $M$ not depending on $f$. So the noise part is above $R$ with probability at most $\frac{M(nF(I_n)+1)^2}{R^2(n(v-u)f_0)^2}\le\frac{9M}{R^2}$ for large $n$. Choose $R$ with $\frac{9M}{R^2}\le\vartheta$ and $\Lambda=R+\frac{L^3}6$. This is `winFit_cost`.

*Cells.* The probability that the last condition fails is at most $\sum_{i<k}\frac{M(nF(I_{n,i})+1)^2}{\mu^4}$. For fixed $k$ and large $n$ this is at most $\frac{9kM(L_1/k)^2}{\tau^8}=\frac{9ML_1^2}{k\tau^8}$ with $L_1=L+1$. So it is at most $\frac\vartheta2$ if $k$ is large, for all $f$, and then $n$ is large.

On the event, a nearly optimal $B$ has $K(u,v)\le\Lambda f_0+n^{-3}\le(\Lambda+1)f_0$, by comparison with one bin.

### 4.2 Steps

Let $c(i,j)$ be any step cost. Suppose that there are functions $\Psi$ of a real number and $\Gamma$ of an index with
$$c(i,j)\le\Psi(t)-\Psi(s)+\Gamma(j)-\Gamma(i)\tag{4.1}$$
for all knots $s,t$ of $B$ in $[u,v]$ and all $i<j\le k$ such that $s\in[p_i,p_{i+1})$, $t\in[p_j,p_{j+1})$, $s+\rho\le t$, and
$$\text{no knot of }B\text{ lies in }(s+\rho,t-\rho).\tag{4.2}$$
**Claim.** The cheapest chain from $0$ to $k$ costs at most $\Psi(v)-\Psi(u)+\Gamma(k)-\Gamma(0)$.

*Proof.* Show by induction on the number of knots after $s$: if $s\in[p_i,p_{i+1})$ is a knot with $s+\rho\le v$, then the cheapest chain to $k$ costs at most the cheapest chain to $i$ plus $\Psi(v)-\Psi(s)+\Gamma(k)-\Gamma(i)$. Let $t$ be the first knot $\ge s+\rho$. It exists, since $v$ is a knot.
If $t+\rho\le v$, the pair $(s,t)$ satisfies (4.2), since there is no knot in $(s+\rho,t)$. The indices satisfy $i<j$, since $D<\rho$. Use (4.1) and the claim for $t$.
If $t+\rho>v$, use the pair $(s,v)$ with $j=k$. A knot in $(s+\rho,v-\rho)$ would lie before $t$, which is impossible. So (4.2) holds, and one step finishes the proof.
Start with $s=u$, $i=0$. $\square$

### 4.3 Cost of a step

Let $s,t,i,j$ be as in 4.2 and $h=t-s\ge\rho$. Suppose $|f'|\le G$ on $[u,v]$.

*Middle piece.* Let $p=\min(s+\rho,p_j)$ and $q=\max(p,t-\rho)$. Then $s\le p\le q\le p_j\le t$, because $t-\rho<p_j$. On $[p,q)$ the histogram is constant by (4.2). The mean of $\hat f_B-f$ on $[s,t]$ is $\frac{\mathrm{massErr}(s,t)}h$, since $s$ and $t$ are knots. `split_square` gives
$$\frac{\mathrm{massErr}(s,t)^2}h+\mathrm{bias}(p,q)\le\int_s^t(\hat f_B-f)^2.$$

*Bias.* For $[p,q]\subset[l,r]$ we have
$$\mathrm{bias}(l,r)\le\mathrm{bias}(p,q)+\bigl((p-l)+(r-q)\bigr)(r-l)\int_l^rf'^2 .$$
Take $y\in[p,q]$ with $f(y)$ equal to the mean of $f$ on $[p,q]$, compare with the constant $f(y)$ on $[l,r]$, and use $(f(y)-f(x))^2\le(r-l)\int_l^rf'^2$ outside $[p,q]$. Here $p-p_i\le\rho+D$ and $p_j-q\le\rho$. So the loss is at most $3\rho G^2(p_j-p_i)^2\le3\rho G^2(v-u)(p_j-p_i)$.

*Noise.* $m(p_i,p_j)=m(s,t)+m(p_i,s)-m(p_j,t)$, and the last two terms are at most $\mu$. The length $p_j-p_i$ is at least $h-D\ge(1-\theta)h$. `charge_round` gives
$$\frac{m(p_i,p_j)^2}{n(p_j-p_i)}\le(1+3\theta)\frac{m(s,t)^2}{nh}+\frac{8\mu^2}{\theta nh},\qquad\frac1h\le\frac h{\rho^2}.$$

Together, with `cellCost` $=n\cdot$ loss of the bin $[p_i,p_j)$:
$$\mathrm{cellCost}(i,j)\le(1+3\theta)K(s,t)+\frac{8\mu^2}{\theta n\rho^2}(t-s)+3n\rho G^2(v-u)(p_j-p_i).\tag{4.3}$$
All three terms have the form of (4.1). With $G=2|g_0|$, the sum over all steps of the last two terms, divided by $f_0$, is $8\tau L'+12\tau L'^2$.

### 4.4 Tube mass of a step

Let $K(p_i,t)\le E$ and $\mathrm{cellCost}(i,j)\le E$, and let $n(\rho+D)\le r$. Let $x\in[p_l,p_{l+1}]$ with $i\le l<j$. Then
$$\Bigl|n\Bigl(\hat F(p_i,p_l)-\frac{p_l-p_i}{p_j-p_i}\hat F(p_i,p_j)\Bigr)-\mathrm{gap}_B(x)\Bigr|\le2\mu+3\sqrt{rE},\tag{4.4}$$
where $\hat F(y,z)$ is the empirical mass of $[y,z)$.

*Proof.* Let $U(y)$ be the integral of $\hat f_B-f$ over $[0,y]$. Let $V(y)$ be the same for the bin $[p_i,p_j)$, that is, $V(p_i)=\hat F(0,p_i)-F(p_i)$ and $V'$ is the mean of the bin minus $f$. By the inequality of Cauchy and Schwarz, $U$ and $V$ change by at most $\frac1n\sqrt{rE}$ over a length of at most $\rho+D$. At the knots $s,t$ the value of $U$ is $\hat F-F$, and at $p_i,p_j$ the value of $V$ is $\hat F-F$.
*Near $s$,* for $p_i\le y\le s+\rho$: go from $y$ to $s$ with $U$, from $s$ to $p_i$ with $\hat F-F$, and from $p_i$ to $y$ with $V$. So $n|U-V|\le\mu+2\sqrt{rE}$.
*Near $t$,* for $t-\rho\le y\le p_j$: the same bound, by $t$ and $p_j$.
*Between.* On $[s+\rho,t-\rho]$ the function $U-V$ is affine by (4.2), so the bound holds there too. If $t-\rho<s+\rho$, all $y$ are near $s$ or near $t$.
The change from $x$ to $p_l$ costs $\mu$ for $\hat F-F$ and $\sqrt{rE}$ for $V$. $\square$

### 4.5 The model

*Cost.* The noise term of `stepOf (cst δ W)` is $\frac{(W_j-W_i)^2}{(j-i)\delta}=\frac{m(p_i,p_j)^2}{n(j-i)D}\cdot\frac{v-u}{\int_u^vf}$. The noise term of `cellCost`$/f_0$ is $\frac{m(p_i,p_j)^2}{n(j-i)D}\cdot\frac1{f_0}$. The ratio of the two is $\frac{f_0(v-u)}{\int_u^vf}\to1$. If $|f'-g_0|\le\varepsilon|g_0|$ on $[u,v]$, then $f$ is within $\varepsilon|g_0|(r-l)$ of a line of slope $g_0$ on $[l,r]$. `bias_near` gives $|\mathrm{bias}(l,r)-\frac{g_0^2(r-l)^3}{12}|\le(4\varepsilon+4\varepsilon^2)g_0^2(r-l)^3$. In local units the main term is $\frac{((j-i)\delta)^3}{12}\bigl(\frac{L'}L\bigr)^3$. So for large $n$, for all $X$ and all $i<j\le k$,
$$\mathrm{stepOf}(\mathrm{cst})\le(1+\tau)\frac{\mathrm{cellCost}}{f_0},\qquad\frac{\mathrm{cellCost}}{f_0}\le(1+\tau)\,\mathrm{stepOf}(\mathrm{cst}).\tag{4.5}$$

*Tube.* Let $T$ be the first number in (4.4) divided by $\sqrt{N_0}$ and $M_l$ the argument of `tri` in `tub`. $T$ is the sum of a part from $\hat F-F$ and a part from $F$. The first part is $W_l-\mathrm{itp}$ times $s_0\sqrt{\frac{n\int_u^vf}{LN_0}}$, a factor that tends to $s_0$. As $|m(u,p_l)|\le k\mu$, the error is at most $2k\tau^2$ times a null sequence. The second part is minus the distance of $F$ to its chord. By `chord_near` it is $-\frac{ng_0(p_l-p_i)(p_j-p_l)}{2\sqrt{N_0}}(1+O(\varepsilon))$, and $\frac{n|g_0|\ell^2}{\sqrt{N_0}}=1$. So it is $-s_0\frac{\delta^2(l-i)(j-l)}2$ up to a null sequence, for fixed $k$. For large $n$ we get $|s_0T-M_l|\le\tau$. As `tri` is even with Lipschitz constant $a^{-2}$ and maximum $\frac1a$, (4.4) gives for each cell $l$ of the step
$$\Bigl|\mathrm{tub}(l)-\Phi(p_l,p_{l+1})\Bigr|\le\frac{|\delta-D/\ell|}a+\frac D\ell\cdot\frac1{a^2}\Bigl(\frac{2\mu+3\sqrt{rE}}{\sqrt{N_0}}+\tau\Bigr).\tag{4.6}$$

### 4.6 Sum

Let $V_0$ = `best (cst δ W) 0 k`. The best mesh chain is a partition of $[u,v)$, so by (4.5) and the hypothesis on $B$
$$\frac{K(u,v)}{f_0}\le(1+\tau)V_0+\tau,\qquad V_0\le(1+\tau)\Lambda\le2\Lambda,$$
for $n$ with $n^{-3}\le\tau f_0$. By (4.3) each `cellCost` of a step is at most $Ef_0$ with $E=2(\Lambda+1)+8L_1+12L_1^2$, where $L_1=L+1\ge L'$. With $r=2n\rho$ the root in (4.6) is $\sqrt{2n\tau\ell Ef_0}=\sqrt{N_0}\sqrt{2\tau E}$.

Apply 4.2 to $c=$ `stepOf (til a δ η' W)`. By (4.5), (4.3), (4.6) the cost of a step has the form (4.1), and
$$\mathrm{best}(\mathrm{til})\le(1+\tau)\Bigl[(1+3\tau)\bigl((1+\tau)V_0+\tau\bigr)+8\tau L_1+12\tau L_1^2\Bigr]+\eta'\Phi(u,v)+\eta\Bigl[\frac{|L-L'|}a+\frac{L_1}{a^2}\bigl(2\tau^2+3\sqrt{2\tau E}+\tau\bigr)\Bigr].$$
For $|L-L'|\le\tau$ and $V_0\le2\Lambda$ the right side is at most $V_0+\eta'\Phi(u,v)+R(\tau)$, where $R$ does not depend on $f,n,k$, and $R(\tau)\to0$ as $\tau\to0$. Choose $\tau$ with $R(\tau)\le z$.

*Order of the choices.* $\Lambda$ from $L,\vartheta$. Then $\tau$ from $L,a,\eta,z,\Lambda$. Then $k$ with $\frac{L_1}k\le\tau^2$ and $\frac{9ML_1^2}{k\tau^8}\le\frac\vartheta2$. Then $f$ and the windows, then $n$. $\blacksquare$

*Use in `window_near`.* For $\eta'=\pm\eta$ the statement gives $A^+_\eta-\frac z\eta\le\Phi(u,v)\le A^-_\eta+\frac z\eta$.
