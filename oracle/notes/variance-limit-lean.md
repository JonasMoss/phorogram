# The limit of the variance in Lean (M5)

This is the plan for the last milestone of `clt-lean.md`, the theorem `count_clt`. The paper proof is section 10 of that note. [S] = `sharp-count-lean.md`.

Done: Lemma 11 (`rigid_window`), in `oracle/lean/CountClt/LimitRigid.lean`, 311 lines. The rest is open.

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

The riskiest line is 4 (`winFit_chain`). It is new in Lean, and its bookkeeping at the two ends of a step is the part of section 10 with the least detail.

## 2. Table

The sizes are guesses. They include a factor of about 1.4 on my first guess. The last five lines of the main target took 2.1 times their guess, so 5000 lines in all are possible.

| | Statement | From | Lines | Risk | Needs |
|---|---|---|---:|---|---|
| 1 | `rigid_window` (Lemma 11) | `slope_compare`, `second_mean`, `inner_knot`, `bump_close`, `Mesh.cell_tube` | **done, 311** | | |
| 2a | `exists_winFit` | `winCounts`, `PartOn` | 200 | low | |
| 2b | `winFit_count` (10.3, step 1) | `ups_eq`, `contact_gain`, `unitSample` | 350 | medium | |
| 3 | `winFit_tube` (step 2) | `cell_bounds`, `SampleCell.cell_tube`, `cell_robust`, `unit_tube`, `unit_robust`; a version of `sum_cells` for one window | 500 | medium | |
| 4 | `winFit_chain` (step 3) | `Itp`, `bump_close`, `tri_lip`, `cellCost`; the pattern of `step_tube` | 700 | **high** | 5 |
| 5 | `winNoise_tendsto` | `charFun_row`, the pattern of `cellVec_tendsto` | 250 | low | |
| 6 | `window_near` (Lemma 12) | `best_tilt_le`, `gapOf_eq` | 250 | medium | 1 to 5 |
| 7 | `tiltUp_const`, `tiltUp_sum` | `slope_average`, `gaussLaw_fin` | 120 | low | |
| 8 | `window_var` (Proposition 12) | `window_tv`, `envelope` | 350 | medium | 5, 6, 7 |
| 9a | `flat_density` | | 60 | low | |
| 9b | `grid_var`, `grid_cov` | `HalfGrid`, `moments_field` | 350 | medium | |
| 9c | `exists_grid_approx` | the proof of `exists_approx` | 60 | low | |
| 10 | `count_clt` | `Approx.dev_sub`, `Approx.var`, `count_normal` | 200 | low | 8, 9 |

Open lines in all: about 3400. Lines 2, 3, 5, 7 and 9 do not depend on each other. In 9c only the first lines of the proof of `exists_approx` change: $L$ is now any number above the present value, and the grid is part of the statement. It is best done in `Normal.lean` itself.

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
  left : IsKnot B u
  right : IsKnot B v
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

theorem winFit_chain {L a z ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hz : 0 < z) (hϑ : 0 < ϑ) :
    ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v →
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B → ∃ π : Finset ℕ, 0 ∈ π ∧ k ∈ π ∧
        let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
        tot (cst (L/k) W) π 0 k ≤ best (cst (L/k) W) 0 k + z ∧
        |(∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/unitLen f g n (u n) -
          tot (tub a (L/k) W) π 0 k| ≤ ϑ := sorry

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
    {p : ℕ → ℕ → ℝ} (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) {C : ℝ}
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
