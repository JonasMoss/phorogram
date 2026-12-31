import CountCurve.WideRegime
import CountCurve.Settle
import ShortBins.Main
import HoldOut.Merge

/-! # At widths of order n^(-1/3) the least loss is stable in the sample size -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve Penalised

/-- The mean of the least of finitely many losses, when the losses with z i ≥ δ settle at numbers D i
and all others are large. -/
theorem near_min {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite ι]
    {L : ι → Ω → ℝ} {Y : Ω → ℝ} {z D : ι → ℝ} {A M V δ e t : ℝ} {U : Set Ω} {i₀ j : ι} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (he : 0 < e) (he2 : e ≤ 1/2) (ht : 0 < t) (hL : ∀ i X, 0 ≤ L i X) (iV : Integrable (fun X => ⨅ i, L i X) μ)
    (iY : Integrable Y μ) (iY2 : Integrable (fun X => Y X^2) μ) (Y1 : ∀ X, 1 ≤ Y X) (hY : ∫ X, Y X ∂μ ≤ V)
    (hY2 : ∫ X, Y X^2 ∂μ ≤ V) (top : ∀ᵐ X ∂μ, ∀ i, δ ≤ z i → L i X ≤ M*Y X) (hj : δ ≤ z j)
    (hjA : ∀ᵐ X ∂μ, L j X ≤ A*Y X) (few : ∀ i, z i < δ → ∀ X, 2*A*V+2 ≤ L i X) (hUm : MeasurableSet U)
    (hU : μ.real U ≤ e) (near : ∀ X ∉ U, ∀ i, δ ≤ z i → |L i X - D i| ≤ e) (h0 : δ ≤ z i₀)
    (hmin : ∀ i, δ ≤ z i → D i₀ ≤ D i) :
    |∫ X, ⨅ i, L i X ∂μ - D i₀| ≤ e + M*(t*V + e/t) + (2*A*V+2)*e := by
  have V1 : 1 ≤ V := by
    have := integral_mono (integrable_const (1:ℝ)) iY Y1
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this.trans hY
  have hAV : 0 ≤ A*V := mul_nonneg hA (zero_le_one.trans V1)
  -- the size of D i₀
  have d1 : D i₀ ≤ 2*A*V+2 := by
    by_contra! hlt
    have h1 : ∀ᵐ X ∂μ, D i₀*Uᶜ.indicator (fun _ => (1:ℝ)) X ≤ A*Y X + e := by
      filter_upwards [hjA] with X hX
      have y0 := mul_nonneg hA (zero_le_one.trans (Y1 X))
      by_cases hXU : X ∈ U
      · rw [indicator_of_notMem (by simpa using hXU)]; linarith
      · rw [indicator_of_mem (by simpa using hXU)]
        have := (abs_le.mp (near X hXU j hj)).1
        linarith [hmin j hj]
    have h2 := integral_mono_ae (((integrable_const (1:ℝ)).indicator hUm.compl).const_mul (D i₀))
      ((iY.const_mul A).add (integrable_const e)) h1
    simp only [Pi.add_apply] at h2
    rw [integral_const_mul, integral_indicator_const (1:ℝ) hUm.compl, integral_add (iY.const_mul A) (integrable_const e),
      integral_const_mul, probReal_compl_eq_one_sub hUm] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h2
    have h3 : A*∫ X, Y X ∂μ ≤ A*V := by gcongr
    have h4 : D i₀*(1/2) ≤ D i₀*(1-μ.real U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have d2 : |D i₀| ≤ 2*A*V+2 := by
    rw [abs_le]; refine ⟨?_, d1⟩
    obtain ⟨X, hX⟩ : ∃ X, X ∉ U := by
      by_contra! hall
      have : U = univ := eq_univ_of_forall hall
      rw [this, probReal_univ] at hU; linarith
    have := (abs_le.mp (near X hX i₀ h0)).2
    linarith [hL i₀ X]
  have hpt : ∀ᵐ X ∂μ, |(⨅ i, L i X) - D i₀| ≤ e + (M*U.indicator Y X + (2*A*V+2)*U.indicator (fun _ => (1:ℝ)) X) := by
    filter_upwards [top] with X hX
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun i => L i X)
    have b1 : ⨅ i, L i X ≤ L i₀ X := ciInf_le ⟨0, forall_mem_range.mpr fun i => hL i X⟩ i₀
    by_cases hXU : X ∈ U
    · rw [indicator_of_mem hXU, indicator_of_mem hXU, mul_one]
      have b2 := hX i₀ h0
      have b3 := hL o X
      have b4 := abs_le.mp d2
      rw [abs_le]
      constructor <;> linarith [b4.1, b4.2]
    · rw [indicator_of_notMem hXU, indicator_of_notMem hXU, mul_zero, mul_zero, add_zero, add_zero]
      have b2 := abs_le.mp (near X hXU i₀ h0)
      rw [abs_le]
      refine ⟨?_, by linarith [b2.2]⟩
      rw [← ho]
      rcases lt_or_ge (z o) δ with h | h
      · linarith [few o h X]
      · linarith [(abs_le.mp (near X hXU o h)).1, hmin o h]
  have i1 : Integrable (U.indicator Y) μ := iY.indicator hUm
  have i2 : Integrable (U.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator hUm
  have h1 := norm_integral_le_of_norm_le (f := fun X => (⨅ i, L i X) - D i₀) ((integrable_const (μ := μ) e).add
    ((i1.const_mul M).add (i2.const_mul (2*A*V+2)))) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_sub iV (integrable_const _), integral_add (integrable_const _) (by fun_prop),
    integral_add (i1.const_mul M) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_const (1:ℝ) hUm] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1
  have h2 := cut_mean hUm iY2 ht iY
  have h3 : ∫ X, U.indicator Y X ∂μ ≤ t*V + e/t := h2.trans (by gcongr)
  have h4 : M*∫ X, U.indicator Y X ∂μ ≤ M*(t*V + e/t) := by gcongr
  have h5 : (2*A*V+2)*μ.real U ≤ (2*A*V+2)*e := by gcongr
  exact h1.trans (by linarith)

variable {f : ℝ → ℝ}

/-- **The limit of the least loss.** The number D(k₀ w) depends on the width, but not on the sample size. -/
theorem middle_value (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {α : ℝ} (hα : 0 < α)
    {u : ℕ → ℝ} (hu : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*u n) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ → ℝ, ∃ κ > 0, ∃ δ : ℝ, δ ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ x, x = u n → ∀ (τ : ℝ)
      (c : ∀ k : Numbers x, (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits x τ c → 0 ≤ τ → n*x*τ ≤ κ →
      ∀ k₀ : Numbers x, δ ≤ k₀*x → (∀ k : Numbers x, δ ≤ k*x → D (k₀*x) ≤ D (k*x)) →
        |n*x*meanHindsight f c - D (k₀*x)| ≤ ε := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  let Λ := α^3+1
  have hΛ : 0 < Λ := by positivity
  let l₀ := α^3/2
  have hl₀ : 0 < l₀ := by positivity
  let A := C + 4*C*Λ
  have hA : 0 < A := by positivity
  let V := 2*C+2
  have hV : 0 < V := by positivity
  let A₀ := 2*A*V+2
  have hA₀ : 0 < A₀ := by positivity
  let δ := min (1/2) √(a*l₀/A₀)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδ2 : A₀ ≤ a*l₀/δ^2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hA₀]
    exact (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  let M := C + C*Λ/δ^2
  have hM : 0 < M := by positivity
  let t := ε/(4*M*V)
  have ht : 0 < t := by positivity
  let e := min (1/2) (min (ε/4) (min (ε*t/(4*M)) (ε/(4*A₀))))
  have he : 0 < e := by positivity
  have e1 : e ≤ 1/2 := min_le_left _ _
  have e2 : e ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ ε*t/(4*M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ ε/(4*A₀) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, S, κ, ρ, hκ, hρ, -, hset⟩ := settle_near h hne hα (ι := Unit) (w := fun _ => u) (fun _ => hu) hδ he
  refine ⟨D, min κ 1, lt_min hκ one_pos, δ, hδ1, ?_⟩
  filter_upwards [hset (), width_window hα (show 0 < min w₀ (1/2) by positivity) hu,
    (cube_limit hu).eventually (gt_mem_nhds (show α^3 < Λ from lt_add_one _)),
    (cube_limit hu).eventually (lt_mem_nhds (show l₀ < α^3 by simp only [l₀]; linarith [show 0 < α^3 by positivity])),
    eventually_ge_atTop 2] with n g1 g2 g3 g4 g5
  intro x hx
  revert g1 g2 g3 g4
  rw [← hx]
  intro g1 g2 g3 g4 τ c hc hτ hκτ k₀ hk₀ hmin
  obtain ⟨n2, hpos, hle, hone, -⟩ := g2
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨t1, t2⟩ := le_min_iff.mp hκτ
  have e0 : (n:ℝ)*x*x^2 = n*x^3 := by ring
  have hs : Scale n x τ Λ := ⟨hpos, w2, hone, hτ, t2, by rw [e0]; exact g3.le⟩
  obtain ⟨R, Z, H⟩ := hctl n n2 x hpos w1 hone
  have := sampleLaw_prob h.h1 n
  have := numbers_finite hpos
  obtain ⟨i1, i2, v1, v2⟩ := env_moments H h.h1 hC hs
  have hs0 : 0 < n*x := zero_lt_one.trans_le hone
  -- the loss of a fit whose number of bins is a fraction of the largest
  have bound : ∀ r : ℝ, 0 < r → ∀ᵐ X ∂sampleLaw f n, ∀ k : Numbers x, r ≤ k*x →
      n*x*listLoss f c k X ≤ (C + C*Λ/r^2)*env x Z X := fun r hr => by
    filter_upwards [H.loss_le h.h1 hpos hC hc] with X hX k hk
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h3 : n*x*(1/((k:ℕ):ℝ)^2) ≤ Λ/r^2 := by
      have h4 : 1/((k:ℕ):ℝ)^2 ≤ x^2/r^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc r^2 ≤ (k*x)^2 := pow_le_pow_left₀ hr.le hk 2
          _ = _ := by ring
      calc _ ≤ n*x*(x^2/r^2) := by gcongr
        _ = n*x*x^2/r^2 := by ring
        _ ≤ _ := by gcongr; exact hs.bound
    have h5 := mul_le_mul_of_nonneg_left (hX k) hs0.le
    have h6 : n*x*(C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) ≤ C*env x Z X + C*Λ/r^2 := by
      calc _ = C*(n*x*τ + n*x*Z X + n*x*(1/((k:ℕ):ℝ)^2)) := by ring
        _ ≤ C*(1 + n*x*Z X + Λ/r^2) := by gcongr
        _ = _ := by unfold env; ring
    have h7 := mul_le_mul_of_nonneg_left (env_ge H hs X) (show 0 ≤ C*Λ/r^2 by positivity)
    linarith
  -- a fit with many bins
  have hx1 : x ≤ 1 := by linarith
  let j : Numbers x := ⟨⌊1/x⌋₊, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hpos]; linarith), by
    rw [← le_div_iff₀ hpos]; exact Nat.floor_le (by positivity)⟩
  have hj : 1/2 ≤ ((j:ℕ):ℝ)*x := by
    have h1 : 1/x < ((j:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hpos] at h1; linarith
  let W : Set (Fin n → ℝ) := {X | ∃ k : Numbers x, δ ≤ k*x ∧ e < |n*x*listLoss f c k X - D (k*x)|}
  have hWm : MeasurableSet W := by
    have e5 : W = ⋃ k : Numbers x, {X | δ ≤ k*x ∧ e < |n*x*listLoss f c k X - D (k*x)|} := by
      ext X; simp [W]
    rw [e5]
    exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (((hc.loss_meas hpos h.h1 k).const_mul _).sub_const _)))
  have hW : (sampleLaw f n).real W ≤ e := by
    obtain ⟨Ω, _, μ, _, T, r, hT, hbad⟩ := g1 τ c hc hτ t1
    have h1 : (sampleLaw f n).real W = μ.real (T ⁻¹' W) := by
      rw [measureReal_def, measureReal_def, hT.measure_preimage hWm.nullMeasurableSet]
    rw [h1]
    refine (measureReal_mono ?_).trans hbad
    intro ω hω hN
    obtain ⟨k, hk, hk'⟩ := hω
    exact absurd (hN k hk (k*x) (by simp [hρ.le])).1 (not_le.mpr hk')
  have hH := ShortBins.hind_int h.h1 hpos hx1 hc
  have eI : ∀ X, ⨅ k, n*x*listLoss f c k X = n*x*hindsight f c X := fun X =>
    (Real.mul_iInf_of_nonneg hs0.le _).symm
  have main := near_min (μ := sampleLaw f n) (L := fun k X => n*x*listLoss f c k X) (Y := env x Z)
    (z := fun k : Numbers x => k*x) (D := fun k => D (k*x)) (V := V) (i₀ := k₀) (j := j) (U := W) hA.le hM.le he e1 ht
    (fun k X => mul_nonneg hs0.le (histLoss_nonneg _ _ _)) (by simp_rw [eI]; exact hH.const_mul _) i1 i2
    (env_ge H hs) v1 v2 (bound δ hδ) (hδ1.trans hj) ?_ ?_ hWm hW ?_ hk₀ hmin
  · simp_rw [eI] at main
    rw [integral_const_mul] at main
    refine main.trans ?_
    have m1 : M*(t*V) = ε/4 := by simp only [t]; field_simp
    have m2 : M*(e/t) ≤ ε/4 := by
      calc _ ≤ M*((ε*t/(4*M))/t) := by gcongr
        _ = ε/4 := by field_simp
    have m3 : A₀*e ≤ ε/4 := by
      calc _ ≤ A₀*(ε/(4*A₀)) := by gcongr
        _ = ε/4 := by field_simp
    change e + M*(t*V + e/t) + A₀*e ≤ ε
    linarith
  · filter_upwards [bound (1/2) (by norm_num)] with X hX
    refine (hX j hj).trans_eq ?_
    simp only [A]; ring
  · intro k hk X
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h3 := H.low X k (c k X) ((hc.near k X).wide.cuts hpos)
    have h4 : x^2/δ^2 ≤ 1/((k:ℕ):ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ = ((k:ℕ)*x)^2 := by ring
        _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) hk.le 2
    calc A₀ ≤ a*l₀/δ^2 := hδ2
      _ ≤ a*(n*x*x^2)/δ^2 := by rw [e0]; gcongr
      _ = n*x*a*(x^2/δ^2) := by ring
      _ ≤ n*x*a*(1/((k:ℕ):ℝ)^2) := by gcongr
      _ = n*x*(a/((k:ℕ):ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hs0.le
  · intro X hX k hk
    by_contra hlt
    exact hX ⟨k, hk, not_le.mp hlt⟩

/-- **Stability at widths of order n^(-1/3).** -/
theorem middle_sizes (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {b : ℕ → ℕ} {w τ : ℕ → ℝ}
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ} (hb : Close b)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {α : ℝ} (hα : 0 < α) (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 α)) :
    Tendsto (fun i => meanHindsight f (a (φ i))/meanHindsight f (c (φ i))) atTop (𝓝 1) := by
  refine reduce (q := fun n => meanHindsight f (a n)/meanHindsight f (c n)) hφ hb fun ψ hψ s1 s2 => ?_
  have hN : StrictMono fun i => φ (ψ i) := hφ.comp hψ
  have tN := hN.tendsto_atTop
  have tB : Tendsto (fun i => b (φ (ψ i))) atTop atTop := hb.top.comp tN
  have tr : Tendsto (fun i => (b (φ (ψ i)):ℝ)/φ (ψ i)) atTop (𝓝 1) := hb.ratio.comp tN
  obtain ⟨u, hu, hG⟩ := merge (φ := fun i => φ (ψ i)) s1 s2 w (fun m => α*(m:ℝ)^(-(1/3):ℝ))
  have n1 : Tendsto (fun i => (φ (ψ i):ℝ)^(1/3:ℝ)*w (φ (ψ i))) atTop (𝓝 α) := hlim.comp hψ.tendsto_atTop
  have n2 : Tendsto (fun i => (b (φ (ψ i)):ℝ)^(1/3:ℝ)*w (φ (ψ i))) atTop (𝓝 α) := by
    have := (tr.rpow_const (p := 1/3) (Or.inl one_ne_zero)).mul n1
    rw [Real.one_rpow, one_mul] at this
    refine this.congr' ?_
    filter_upwards [tN.eventually_gt_atTop 0] with i hi
    have hi' : (0:ℝ) < φ (ψ i) := by exact_mod_cast hi
    rw [Real.div_rpow (Nat.cast_nonneg _) hi'.le]; field_simp
  have n3 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(α*(n:ℝ)^(-(1/3):ℝ))) atTop (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg hn'.le]; field_simp
  have hU := hG (fun m x => (m:ℝ)^(1/3:ℝ)*x) _ n1 n2 n3
  obtain ⟨C, a₀, w₀, hC, ha₀, hw₀, hctl⟩ := control h hne
  have key : Tendsto (fun i => (b (φ (ψ i))*w (φ (ψ i))*meanHindsight f (a (φ (ψ i))))/
      (φ (ψ i)*w (φ (ψ i))*meanHindsight f (c (φ (ψ i))))) atTop (𝓝 1) := by
    refine ratio_one (m := a₀*(α^3/2)) (by positivity) ?_ fun ε hε => ?_
    · have hcub : Tendsto (fun i => (φ (ψ i):ℝ)*w (φ (ψ i))^3) atTop (𝓝 (α^3)) :=
        ((cube_limit hU).comp tN).congr fun i => by simp only [Function.comp, (hu i).1]
      filter_upwards [tN.eventually (width_window hα (show 0 < min w₀ 1 by positivity) hU),
        hcub.eventually (lt_mem_nhds (show α^3/2 < α^3 by linarith [show 0 < α^3 by positivity]))] with i g1 g2
      rw [(hu i).1] at g1
      obtain ⟨n2, hpos, hle, hone, -⟩ := g1
      obtain ⟨w1, w2⟩ := le_min_iff.mp hle
      obtain ⟨R, Z, H⟩ := hctl _ n2 _ hpos w1 hone
      have hprob := sampleLaw_prob h.h1 (φ (ψ i))
      have g3 : a₀*w (φ (ψ i))^2 ≤ meanHindsight f (c (φ (ψ i))) := by
        have := integral_mono_ae (integrable_const (a₀*w (φ (ψ i))^2)) (ShortBins.hind_int h.h1 hpos w2 (hc _))
          ((H.width_le h.h1 hpos hC ha₀ (hc _)).mono fun X hX => by
            obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c (φ (ψ i))) hpos X ⟨1, le_rfl, by simpa using w2⟩
            have := hX o
            rw [← ho]
            rw [le_div_iff₀ ha₀] at this; linarith)
        simpa [meanHindsight] using this
      calc a₀*(α^3/2) ≤ a₀*(φ (ψ i)*w (φ (ψ i))^3) := by gcongr
        _ = φ (ψ i)*w (φ (ψ i))*(a₀*w (φ (ψ i))^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by linarith)
    · obtain ⟨D, κ, hκ, δ, hδ, hev⟩ := middle_value h hne hα hU (half_pos hε)
      filter_upwards [tN.eventually hev, tB.eventually hev, tN.eventually (hw0.eventually (gt_mem_nhds
        (show (0:ℝ) < 1/2 by norm_num))), tN.eventually (hτ0.eventually (gt_mem_nhds hκ))] with i g1 g2 g3 g4
      have hpos := hw (φ (ψ i))
      have := numbers_finite hpos
      have ht := hτ (φ (ψ i))
      have hBN : (b (φ (ψ i)):ℝ) ≤ φ (ψ i) := Nat.cast_le.mpr (s1 i).le
      -- the best number of bins for D
      let G : Set (Numbers (w (φ (ψ i)))) := {k | δ ≤ k*w (φ (ψ i))}
      have hG0 : G.Nonempty := by
        refine ⟨⟨⌊1/w (φ (ψ i))⌋₊, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hpos]; linarith), by
          rw [← le_div_iff₀ hpos]; exact Nat.floor_le (by positivity)⟩, ?_⟩
        have h1 : 1/w (φ (ψ i)) < ((⌊1/w (φ (ψ i))⌋₊:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hpos] at h1
        change δ ≤ ((⌊1/w (φ (ψ i))⌋₊:ℕ):ℝ)*w (φ (ψ i))
        linarith
      obtain ⟨k₀, hk₀, hmin⟩ := Set.exists_min_image G (fun k => D (k*w (φ (ψ i)))) (Set.toFinite _) hG0
      have b1 := abs_le.mp (g1 _ (hu i).1.symm _ _ (hc _) ht g4.le k₀ hk₀ hmin)
      have b2 := abs_le.mp (g2 _ (hu i).2.symm _ _ (ha _) ht ((by gcongr : _ ≤ _).trans g4.le) k₀ hk₀ hmin)
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h2 := key.div tr one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [tN.eventually_gt_atTop 0, tB.eventually_gt_atTop 0] with i a1 a2
  have a3 : (φ (ψ i):ℝ) ≠ 0 := by positivity
  have a4 : (b (φ (ψ i)):ℝ) ≠ 0 := by positivity
  have a5 := (hw (φ (ψ i))).ne'
  simp only [Pi.div_apply]
  by_cases h0 : meanHindsight f (c (φ (ψ i))) = 0
  · simp [h0]
  · field_simp

end OracleCount.HoldOut
