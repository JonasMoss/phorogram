module

public import JumpRisk.Weights.Mixture

/-! # The risk of the likelihood mixture

`mixture_bound` is Lemma 1 of `oracle/notes/practical-first-estimate.md`, for the prior restricted to
a set A. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : Ω → ℝ → ℝ} {f g : ℝ → ℝ} {θ c M l C α a e : ℝ} {n : ℕ} {A : Set Ω}

/-- A jointly measurable family of densities on (0,1], almost all of which are bounded by C and
bounded away from zero. -/
structure Fam (μ : Measure Ω) (G : Ω → ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable (Function.uncurry G)
  model : ∀ᵐ ω ∂μ, ∃ l, Model l C (G ω)

/-- The squared Hellinger distance is convex. -/
theorem sqrt_mean {v : Ω → ℝ} (hv : Measurable v) (hb : ∀ᵐ ω ∂μ, 0 ≤ v ω ∧ v ω ≤ C) {b : ℝ}
    (h0 : 0 ≤ b) : (√(∫ ω, v ω ∂μ) - √b) ^ 2 ≤ ∫ ω, (√(v ω) - √b) ^ 2 ∂μ := by
  have i1 : Integrable v μ := .of_bound hv.aestronglyMeasurable C (hb.mono fun ω h => by
    rw [Real.norm_of_nonneg h.1]; exact h.2)
  have i2 : Integrable (fun ω => √(v ω)) μ := .of_bound hv.sqrt.aestronglyMeasurable (√C)
    (hb.mono fun ω h => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt h.2)
  have hm : 0 ≤ ∫ ω, v ω ∂μ := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have key : ∀ q : ℝ, ∫ ω, (√(v ω) - q) ^ 2 ∂μ =
      (∫ ω, v ω ∂μ) - 2 * q * (∫ ω, √(v ω) ∂μ) + q ^ 2 := fun q => by
    have e1 : ∫ ω, (√(v ω) - q) ^ 2 ∂μ = ∫ ω, (v ω - 2 * q * √(v ω) + q ^ 2) ∂μ :=
      integral_congr_ae (hb.mono fun ω h => by
        have := Real.sq_sqrt h.1
        simp only; nlinarith)
    have e2 := integral_add (i1.sub (i2.const_mul (2*q))) (integrable_const (μ := μ) (q^2))
    have e3 := integral_sub i1 (i2.const_mul (2*q))
    simp only [Pi.sub_apply] at e2 e3
    rw [e1, e2, e3, integral_const_mul]; simp
  have h1 : ∫ ω, √(v ω) ∂μ ≤ √(∫ ω, v ω ∂μ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : 0 ≤ ∫ ω, (√(v ω) - ∫ ω, √(v ω) ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [key] at h2; nlinarith
  rw [key, sub_sq, Real.sq_sqrt hm, Real.sq_sqrt h0]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg b)]

theorem hell_pt_le {p q P Q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ P) (h2 : 0 ≤ q) (h3 : q ≤ Q) :
    (√p - √q) ^ 2 ≤ P + Q := by
  have := Real.sq_sqrt h0
  have := Real.sq_sqrt h2
  nlinarith [mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]

theorem hell_nonneg (g h : ℝ → ℝ) : 0 ≤ hell g h :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem hell_le {P Q : ℝ} {g h : ℝ → ℝ} (hg : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ P)
    (hh : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ Q) (mg : Measurable g) (mh : Measurable h) :
    hell g h ≤ P + Q := by
  have h1 : ∀ x ∈ Ioc (0:ℝ) 1, (√(g x) - √(h x)) ^ 2 ≤ P + Q := fun x hx =>
    hell_pt_le (hg x hx).1 (hg x hx).2 (hh x hx).1 (hh x hx).2
  rw [hell, interval_eq]
  refine (unit_mono (unit_int (B := P + Q) ((mg.sqrt.sub mh.sqrt).pow_const 2) fun x hx => ?_)
    (integrable_const (P + Q)) h1).trans_eq (by simp)
  rw [abs_of_nonneg (sq_nonneg _)]; exact h1 x hx

theorem measurable_hell {Ω' : Type*} [MeasurableSpace Ω'] {F : Ω' → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable fun ω => hell (F ω) h := by
  simp only [hell, interval_eq]
  exact measurable_int unitVol ((hF.sqrt.sub (hh.comp measurable_snd).sqrt).pow_const 2)

theorem measurable_ratio (hG : Measurable (Function.uncurry G)) (s : Setup f θ c M) (α : ℝ) :
    Measurable fun p : (Fin n → ℝ) × Ω => ratio α θ f (G p.2) p.1 :=
  measurable_lik (G := fun ω x => (G ω x / mixed θ f x) ^ α)
    ((hG.div (s.mixed_meas.comp measurable_snd)).pow_const α) θ

/-- The mixture is a mean of the models, and its distance is at most the mean distance. -/
theorem mix_hell (s : Setup f θ c M) (hF : Fam μ G C) (h0 : 0 < α) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioc (0:ℝ) 1) :
    (∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ mix μ G α θ X x ∧ mix μ G α θ X x ≤ C) ∧
    hell (mix μ G α θ X) (mixed θ f) ≤
      ∫ ω, hell (G ω) (mixed θ f) ∂post μ fun ω => ratio α θ f (G ω) X := by
  set R : Ω → ℝ := fun ω => ratio α θ f (G ω) X with hR'
  have hR : Measurable R := (measurable_ratio hF.meas s α).comp (measurable_const.prodMk measurable_id)
  have hb : ∀ᵐ ω ∂μ, 0 < R ω ∧ R ω ≤ cap0 n α θ c C :=
    hF.model.mono fun ω ⟨l, h⟩ => ratio_bound s h h0 hX
  have hp := post_prob hR hb
  have hac : post μ R ≪ μ := withDensity_absolutelyContinuous _ _
  have hG : ∀ᵐ ω ∂post μ R, ∃ l, Model l C (G ω) := hac.ae_le hF.model
  have hL : lik θ X (mixed θ f) ^ α ≠ 0 := (Real.rpow_pos_of_pos (lik_pos fun i =>
    s.c0.trans_le (s.low _ (hX i))) _).ne'
  have e (x : ℝ) : mix μ G α θ X x = ∫ ω, G ω x ∂post μ R := by
    rw [post_integral hR hb, mix]
    have e1 : ∫ ω, G ω x * lik θ X (G ω) ^ α ∂μ =
        lik θ X (mixed θ f) ^ α * ∫ ω, G ω x * R ω ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hF.model.mono fun ω ⟨l, h⟩ => ?_)
      simp only; rw [lik_ratio s h hX]; ring
    have e2 : ∫ ω, lik θ X (G ω) ^ α ∂μ = lik θ X (mixed θ f) ^ α * ∫ ω, R ω ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hF.model.mono fun ω ⟨l, h⟩ => lik_ratio s h hX)
    rw [e1, e2, mul_div_mul_left _ _ hL]
  have mx (x : ℝ) : Measurable fun ω => G ω x := hF.meas.comp (measurable_id.prodMk measurable_const)
  have bx (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : ∀ᵐ ω ∂post μ R, 0 ≤ G ω x ∧ G ω x ≤ C :=
    hG.mono fun ω ⟨l, h⟩ => ⟨h.pos.le.trans (h.low x hx), h.up x hx⟩
  have mj : Measurable fun p : Ω × ℝ => (√(G p.1 p.2) - √(mixed θ f p.2)) ^ 2 :=
    (hF.meas.sqrt.sub (s.mixed_meas.comp measurable_snd).sqrt).pow_const 2
  have hc : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ mix μ G α θ X x ∧ mix μ G α θ X x ≤ C := fun x hx => by
    rw [e]
    refine ⟨integral_nonneg_of_ae ((bx x hx).mono fun _ h => h.1), ?_⟩
    have := integral_mono_ae (.of_bound (mx x).aestronglyMeasurable C ((bx x hx).mono fun ω h => by
      rw [Real.norm_of_nonneg h.1]; exact h.2)) (integrable_const C) ((bx x hx).mono fun _ h => h.2)
    simpa using this
  refine ⟨hc, ?_⟩
  have ij : Integrable (Function.uncurry fun (ω : Ω) (x : ℝ) => (√(G ω x) - √(mixed θ f x)) ^ 2)
      ((post μ R).prod unitVol) := by
    refine .of_bound mj.aestronglyMeasurable (C + (M+1)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG,
      Measure.quasiMeasurePreserving_snd.ae unit_ae] with p ⟨l, h⟩ hx
    rw [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _)]
    exact hell_pt_le (h.pos.le.trans (h.low _ hx)) (h.up _ hx) (s.mixed_nonneg _) (s.mixed_le _)
  simp only [hell, interval_eq]
  rw [integral_integral_swap ij]
  refine unit_mono (unit_int (B := C + (M+1)) ?_ fun x hx => ?_) ij.integral_prod_right fun x hx => ?_
  · exact (((measurable_mix hF.meas α θ).comp (measurable_const.prodMk measurable_id)).sqrt.sub
      s.mixed_meas.sqrt).pow_const 2
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact hell_pt_le (hc x hx).1 (hc x hx).2 (s.mixed_nonneg _) (s.mixed_le _)
  · rw [e]; exact sqrt_mean (mx x) (bx x hx) (s.mixed_nonneg x)

/-- **The risk of the mixture.** -/
theorem mixture_bound (s : Setup f θ c M) (hF : Fam μ G C) (h0 : 0 < α) (h1 : α < 1) (n : ℕ)
    (hA : 0 < μ.real A) (ha : 0 < a) (hGa : ∀ ω ∈ A, ∀ x ∈ Ioc (0:ℝ) 1, a ≤ G ω x)
    (hAm : MeasurableSet A) (he : ∀ ω ∈ A, ∫ x, (G ω x - mixed θ f x) ^ 2 ∂unitVol ≤ e) :
    Integrable (fun X => hell (mix μ G α θ X) (mixed θ f)) (sampleLaw f n) ∧
    min α (1-α) * (n / (1-θ)) * ∫ X, hell (mix μ G α θ X) (mixed θ f) ∂sampleLaw f n ≤
      α * (n / (1-θ)) * (e / a) + Real.log (1 / μ.real A) := by
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have := s.law_prob
  set k := min α (1-α) * (n / (1-θ)) with hk
  have hκ : 0 < min α (1-α) := lt_min h0 (sub_pos.2 h1)
  have hk0 : 0 ≤ k := by positivity
  have mr := measurable_ratio (n := n) hF.meas s α
  have mu : Measurable fun ω => k * hell (G ω) (mixed θ f) :=
    (measurable_hell hF.meas s.mixed_meas).const_mul k
  have hU : ∀ᵐ ω ∂μ, 0 ≤ k * hell (G ω) (mixed θ f) ∧
      k * hell (G ω) (mixed θ f) ≤ k * (C + (M+1)) := hF.model.mono fun ω ⟨l, h⟩ =>
    ⟨mul_nonneg hk0 (hell_nonneg _ _), mul_le_mul_of_nonneg_left (hell_le (fun x hx =>
      ⟨h.pos.le.trans (h.low x hx), h.up x hx⟩) (fun x _ => ⟨s.mixed_nonneg x, s.mixed_le x⟩)
      h.meas s.mixed_meas) hk0⟩
  have i0 : Integrable (fun X => hell (mix μ G α θ X) (mixed θ f)) (sampleLaw f n) := by
    refine .of_bound (measurable_hell (measurable_mix hF.meas α θ) s.mixed_meas).aestronglyMeasurable
      (C + (M+1)) (s.sample_ae.mono fun X hX => ?_)
    rw [Real.norm_of_nonneg (hell_nonneg _ _)]
    exact hell_le (mix_hell s hF h0 hX).1 (fun x _ => ⟨s.mixed_nonneg x, s.mixed_le x⟩)
      ((measurable_mix hF.meas α θ).comp (measurable_const.prodMk measurable_id)) s.mixed_meas
  refine ⟨i0, ?_⟩
  -- the two double integrals
  have hAE : ∀ᵐ p ∂(sampleLaw f n).prod μ, (∀ i, p.1 i ∈ Ioc (0:ℝ) 1) ∧
      ∃ l, Model l C (G p.2) :=
    (Measure.quasiMeasurePreserving_fst.ae s.sample_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hF.model)
  have jY : Integrable (Function.uncurry fun (X : Fin n → ℝ) (ω : Ω) => ratio α θ f (G ω) X *
      Real.exp (k * hell (G ω) (mixed θ f))) ((sampleLaw f n).prod μ) := by
    refine .of_bound (mr.mul (Real.measurable_exp.comp (mu.comp measurable_snd))).aestronglyMeasurable
      (cap0 n α θ c C * Real.exp (k * (C + (M+1)))) ?_
    filter_upwards [hAE, Measure.quasiMeasurePreserving_snd.ae hU] with p ⟨hX, l, h⟩ hu
    have hr := ratio_bound s h h0 hX
    rw [Function.uncurry, Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.exp_pos _).le)]
    exact mul_le_mul hr.2 (Real.exp_le_exp.2 hu.2) (Real.exp_pos _).le (hr.1.le.trans hr.2)
  set Λ := Real.log (cap0 n α θ c C)
  set Λ₀ := Real.log (((a / (M+1)) ^ α) ^ n *
    Real.exp (n * θ / (1-θ) * Real.log ((a / (M+1)) ^ α)))
  have hM : 0 < M + 1 := s.c0.trans_le ((s.low 1 (by simp)).trans (s.mixed_le 1))
  have hθ0 := s.θ0
  have mA : ∀ {l : ℝ} {ω : Ω}, Model l C (G ω) → ω ∈ A → Model a C (G ω) := fun h hω =>
    ⟨h.meas, ha, hGa _ hω, h.up, h.mass⟩
  have hlog : ∀ (X : Fin n → ℝ) (ω : Ω), (∀ i, X i ∈ Ioc (0:ℝ) 1) → (∃ l, Model l C (G ω)) → ω ∈ A →
      |Real.log (ratio α θ f (G ω) X)| ≤ |Λ| + |Λ₀| := fun X ω hX ⟨l, h⟩ hω => by
    have h2 := mA h hω
    have hr := ratio_bound s h2 h0 hX
    have hpt := ratio_pt s h2 h0
    have hq : 0 < (a / (M+1)) ^ α := Real.rpow_pos_of_pos (div_pos ha hM) _
    have hlow : ((a / (M+1)) ^ α) ^ n * Real.exp (n * θ / (1-θ) * Real.log ((a / (M+1)) ^ α)) ≤
        ratio α θ f (G ω) X := by
      obtain ⟨-, hi, -⟩ := log_jensen ((h2.meas.div s.mixed_meas).pow_const α) hq hpt
      have h4 : Real.log ((a / (M+1)) ^ α) ≤
          ∫ x, Real.log ((G ω x / mixed θ f x) ^ α) ∂unitVol := by
        have := unit_mono (integrable_const (Real.log ((a / (M+1)) ^ α))) hi fun x hx =>
          Real.log_le_log hq (hpt x hx).1
        simpa using this
      have h5 : ((a / (M+1)) ^ α) ^ n ≤ ∏ i, (G ω (X i) / mixed θ f (X i)) ^ α := by
        refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hq.le)
          fun i _ => (hpt _ (hX i)).1)
        simp
      rw [ratio, lik, interval_eq]
      exact mul_le_mul h5 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 (by positivity)))
        (Real.exp_pos _).le ((pow_pos hq n).le.trans h5)
    have h6 := Real.log_le_log (by positivity) hlow
    have h7 := Real.log_le_log hr.1 hr.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le Λ₀, le_abs_self Λ, abs_nonneg Λ₀, abs_nonneg Λ]
  have jL : Integrable (Function.uncurry fun (X : Fin n → ℝ) (ω : Ω) =>
      Real.log (ratio α θ f (G ω) X)) ((sampleLaw f n).prod (μ.restrict A)) := by
    refine .of_bound (Real.measurable_log.comp mr).aestronglyMeasurable (|Λ| + |Λ₀|) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae s.sample_ae,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (s := A) hF.model),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hAm)] with p hX h hω
    exact hlog _ _ hX h hω
  -- the bound for one sample
  have hpt : ∀ᵐ X ∂sampleLaw f n, k * hell (mix μ G α θ X) (mixed θ f) ≤
      (∫ ω, ratio α θ f (G ω) X * Real.exp (k * hell (G ω) (mixed θ f)) ∂μ) +
        (Real.log (1 / μ.real A) - 1) -
        (∫ ω in A, Real.log (ratio α θ f (G ω) X) ∂μ) / μ.real A := by
    refine s.sample_ae.mono fun X hX => ?_
    have hR : Measurable fun ω => ratio α θ f (G ω) X :=
      mr.comp (measurable_const.prodMk measurable_id)
    have h2 := post_gibbs (u := fun ω => k * hell (G ω) (mixed θ f)) hR
      (hF.model.mono fun ω ⟨l, h⟩ => ratio_bound s h h0 hX) mu hU hA
      (.of_bound (Real.measurable_log.comp hR).aestronglyMeasurable (|Λ| + |Λ₀|) (by
        filter_upwards [ae_restrict_of_ae (s := A) hF.model, ae_restrict_mem hAm] with ω h hω
        exact hlog X ω hX h hω))
    rw [integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (mix_hell s hF h0 hX).2 hk0
    linarith
  have h2 := integral_mono_ae (i0.const_mul k)
    ((jY.integral_prod_left.add (integrable_const _)).sub (jL.integral_prod_left.div_const _)) hpt
  have e1 := integral_sub (jY.integral_prod_left.add (integrable_const (μ := sampleLaw f n)
    (Real.log (1 / μ.real A) - 1))) (jL.integral_prod_left.div_const (μ.real A))
  have e2 := integral_add jY.integral_prod_left (integrable_const (μ := sampleLaw f n)
    (Real.log (1 / μ.real A) - 1))
  simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry] at h2 e1 e2
  rw [e1, e2, integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at h2
  have h3 : ∫ X, ∫ ω, ratio α θ f (G ω) X * Real.exp (k * hell (G ω) (mixed θ f)) ∂μ ∂sampleLaw f n
      ≤ 1 := by
    rw [integral_integral_swap jY]
    have h4 := integral_mono_ae jY.integral_prod_right (integrable_const (μ := μ) (1:ℝ))
      (hF.model.mono fun ω ⟨l, h⟩ => by
        simp only [Function.uncurry]
        rw [integral_mul_const]
        have h5 := mul_le_mul_of_nonneg_right (ratio_mean s h h0 h1 n)
          (Real.exp_pos (k * hell (G ω) (mixed θ f))).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5)
    simpa using h4
  have h4 : -(α * (n / (1-θ)) * (e / a)) * μ.real A ≤
      ∫ X, ∫ ω in A, Real.log (ratio α θ f (G ω) X) ∂μ ∂sampleLaw f n := by
    rw [integral_integral_swap jL]
    have h5 := integral_mono_ae (integrable_const (μ := μ.restrict A) (-(α * (n / (1-θ)) * (e / a))))
      jL.integral_prod_right (by
        filter_upwards [ae_restrict_of_ae (s := A) hF.model, ae_restrict_mem hAm] with ω ⟨l, h⟩ hω
        exact log_mean_ge s (mA h hω) h0 ha (hGa ω hω) (he ω hω) n)
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at h5
    exact h5
  have h5 := (le_div_iff₀ hA).2 h4
  linarith

end OracleCount.JumpRisk.Weights
