module

public import JumpRisk.Weights.Power
public import JumpRisk.Weights.Gibbs
public import JumpRisk.Tree.Clip

/-! # The risk of a mean weighted by a power of the likelihood

`mix μ G α θ X` is the mean of the densities G ω under the prior μ, with the weights
lik(G ω)^α. `mixture_bound`: let A be a set of positive prior probability on which G ω ≥ a and the
squared distance to h = (1-θ)f+θ is at most e. With N = n/(1-θ) and κ = min(α,1-α)

  κ N E H²(mix, h) ≤ α N e/a + log 1/μ(A). -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : Ω → ℝ → ℝ} {f g : ℝ → ℝ} {θ c M l C α a e : ℝ} {n : ℕ} {A : Set Ω}

/-- **The mean of the models** G ω with the weights lik(G ω)^α. -/
def mix (μ : Measure Ω) (G : Ω → ℝ → ℝ) (α θ : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∫ ω, G ω x * lik θ X (G ω) ^ α ∂μ) / ∫ ω, lik θ X (G ω) ^ α ∂μ

theorem measurable_lik (hG : Measurable (Function.uncurry G)) (θ : ℝ) :
    Measurable fun p : (Fin n → ℝ) × Ω => lik θ p.1 (G p.2) := by
  have h1 (i : Fin n) : Measurable fun p : (Fin n → ℝ) × Ω => G p.2 (p.1 i) :=
    hG.comp (f := fun p : (Fin n → ℝ) × Ω => (p.2, p.1 i)) (by fun_prop)
  have h2 := measurable_int (G := fun ω x => Real.log (G ω x)) unitVol
    (Real.measurable_log.comp hG)
  unfold lik
  simp only [interval_eq]
  exact (Finset.measurable_prod _ fun i _ => h1 i).mul
    (Real.measurable_exp.comp ((h2.comp measurable_snd).const_mul _))

theorem measurable_mix (hG : Measurable (Function.uncurry G)) (α θ : ℝ) :
    Measurable (Function.uncurry (mix (n := n) μ G α θ)) := by
  have h := (measurable_lik (n := n) hG θ).pow_const α
  have h1 : Measurable fun p : ((Fin n → ℝ) × ℝ) × Ω => G p.2 p.1.2 * lik θ p.1.1 (G p.2) ^ α :=
    (hG.comp (f := fun p : ((Fin n → ℝ) × ℝ) × Ω => (p.2, p.1.2)) (by fun_prop)).mul
      (h.comp (f := fun p : ((Fin n → ℝ) × ℝ) × Ω => (p.1.1, p.2)) (by fun_prop))
  have h2 : Measurable fun X : Fin n → ℝ => ∫ ω, lik θ X (G ω) ^ α ∂μ :=
    h.stronglyMeasurable.integral_prod_right.measurable
  exact h1.stronglyMeasurable.integral_prod_right.measurable.div (h2.comp measurable_fst)

theorem lik_pos {X : Fin n → ℝ} (h : ∀ i, 0 < g (X i)) : 0 < lik θ X g :=
  mul_pos (Finset.prod_pos fun i _ => h i) (Real.exp_pos _)

theorem Model.log_int (hg : Model l C g) : Integrable (fun x => Real.log (g x)) unitVol :=
  (log_jensen hg.meas hg.pos fun x hx => ⟨hg.low x hx, hg.up x hx⟩).2.1

theorem Setup.model (s : Setup f θ c M) : Model c (M+1) (mixed θ f) :=
  ⟨s.mixed_meas, s.c0, s.low, fun x _ => s.mixed_le x, s.mixed_mass⟩

theorem lik_ratio (s : Setup f θ c M) (hg : Model l C g) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioc (0:ℝ) 1) :
    lik θ X g ^ α = lik θ X (mixed θ f) ^ α * ratio α θ f g X := by
  have h1 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < g x := hg.pos.trans_le (hg.low x hx)
  have h2 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < mixed θ f x := s.c0.trans_le (s.low x hx)
  have p1 := Finset.prod_pos (s := Finset.univ) fun i _ => h1 _ (hX i)
  have p2 := Finset.prod_pos (s := Finset.univ) fun i _ => h2 _ (hX i)
  have e1 : ∏ i, (g (X i) / mixed θ f (X i)) ^ α =
      (∏ i, g (X i)) ^ α / (∏ i, mixed θ f (X i)) ^ α := by
    rw [Real.finsetProd_rpow _ _ fun i _ => (div_pos (h1 _ (hX i)) (h2 _ (hX i))).le,
      Finset.prod_div_distrib, Real.div_rpow p1.le p2.le]
  have e2 : ∫ x, Real.log ((g x / mixed θ f x) ^ α) ∂unitVol =
      α * ((∫ x, Real.log (g x) ∂unitVol) - ∫ x, Real.log (mixed θ f x) ∂unitVol) := by
    rw [← integral_sub hg.log_int s.model.log_int, ← integral_const_mul]
    refine integral_congr_ae (unit_ae.mono fun x hx => ?_)
    simp only
    rw [Real.log_rpow (div_pos (h1 x hx) (h2 x hx)), Real.log_div (h1 x hx).ne' (h2 x hx).ne']
  have p3 := Real.rpow_pos_of_pos p2 α
  simp only [ratio, lik, interval_eq]
  rw [e1, e2, Real.mul_rpow p1.le (Real.exp_pos _).le, Real.mul_rpow p2.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have e3 : ∀ a b d q : ℝ, b ≠ 0 → b * Real.exp d * (a / b * Real.exp q) = a * Real.exp (d + q) :=
    fun a b d q hb => by rw [Real.exp_add]; field_simp
  rw [e3 _ _ _ _ p3.ne']
  congr 2; ring

/-- A bound for the likelihood ratio. -/
def cap0 (n : ℕ) (α θ c C : ℝ) : ℝ :=
  ((C / c) ^ α) ^ n * Real.exp (n * θ / (1-θ) * Real.log ((C / c) ^ α))

theorem ratio_bound (s : Setup f θ c M) (hg : Model l C g) (h0 : 0 < α) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioc (0:ℝ) 1) : 0 < ratio α θ f g X ∧ ratio α θ f g X ≤ cap0 n α θ c C := by
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have hθ0 := s.θ0
  have hM : 0 < M + 1 := s.c0.trans_le ((s.low 1 (by simp)).trans (s.mixed_le 1))
  have hb := ratio_pt s hg h0
  have ha : 0 < (l / (M+1)) ^ α := Real.rpow_pos_of_pos (div_pos hg.pos hM) _
  have hr : ∀ x ∈ Ioc (0:ℝ) 1, 0 < (g x / mixed θ f x) ^ α := fun x hx => ha.trans_le (hb x hx).1
  refine ⟨lik_pos fun i => hr _ (hX i), ?_⟩
  obtain ⟨hv, hi, hj⟩ := log_jensen ((hg.meas.div s.mixed_meas).pow_const α) ha hb
  have h1 : ∫ x, Real.log ((g x / mixed θ f x) ^ α) ∂unitVol ≤ Real.log ((C / c) ^ α) := by
    have := unit_mono hi (integrable_const (Real.log ((C/c)^α))) fun x hx =>
      Real.log_le_log (hr x hx) (hb x hx).2
    simpa using this
  have h2 : ∏ i, (g (X i) / mixed θ f (X i)) ^ α ≤ ((C / c) ^ α) ^ n := by
    refine (Finset.prod_le_prod₀ (fun i _ => (hr _ (hX i)).le) fun i _ => (hb _ (hX i)).2).trans_eq ?_
    simp
  rw [ratio, lik, cap0, interval_eq]
  exact mul_le_mul h2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by positivity)))
    (Real.exp_pos _).le ((Finset.prod_nonneg fun i _ => (hr _ (hX i)).le).trans h2)

/-- The log likelihood ratio at one point. -/
def lr (θ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := Real.log (g x / mixed θ f x)

theorem log_ratio (s : Setup f θ c M) (hg : Model l C g) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioc (0:ℝ) 1) : Real.log (ratio α θ f g X) =
      α * ((∑ i, lr θ f g (X i)) + n * θ / (1-θ) * ∫ x, lr θ f g x ∂unitVol) := by
  have h1 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < g x / mixed θ f x :=
    div_pos (hg.pos.trans_le (hg.low x hx)) (s.c0.trans_le (s.low x hx))
  have e2 : ∫ x, Real.log ((g x / mixed θ f x) ^ α) ∂unitVol = α * ∫ x, lr θ f g x ∂unitVol := by
    rw [← integral_const_mul]
    exact integral_congr_ae (unit_ae.mono fun x hx => Real.log_rpow (h1 x hx) α)
  rw [ratio, lik, interval_eq, e2, Real.log_mul (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (h1 _ (hX i)) _).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (h1 _ (hX i)) _).ne']
  simp only [Real.log_rpow (h1 _ (hX _)), ← Finset.mul_sum, lr]
  ring

/-- **The mean of the log likelihood ratio** is at least -αNe/a. -/
theorem log_mean_ge (s : Setup f θ c M) (hg : Model l C g) (h0 : 0 < α) (ha : 0 < a)
    (hga : ∀ x ∈ Ioc (0:ℝ) 1, a ≤ g x) (he : ∫ x, (g x - mixed θ f x) ^ 2 ∂unitVol ≤ e) (n : ℕ) :
    -(α * (n / (1-θ)) * (e / a)) ≤ ∫ X, Real.log (ratio α θ f g X) ∂sampleLaw f n := by
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have := s.law_prob
  have h1 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < g x := ha.trans_le (hga x hx)
  have h2 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < mixed θ f x := s.c0.trans_le (s.low x hx)
  have hm : Measurable (lr θ f g) := Real.measurable_log.comp (hg.meas.div s.mixed_meas)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∀ x ∈ Ioc (0:ℝ) 1, |lr θ f g x| ≤ Λ := by
    refine ⟨|Real.log (l / (M+1))| + |Real.log (C / c)|, fun x hx => ?_⟩
    have h3 := ratio_pt s hg one_pos x hx
    simp only [Real.rpow_one] at h3
    have h4 := Real.log_le_log (div_pos hg.pos ((h2 x hx).trans_le (s.mixed_le x))) h3.1
    have h5 := Real.log_le_log (div_pos (h1 x hx) (h2 x hx)) h3.2
    rw [lr, abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (l / (M+1))), le_abs_self (Real.log (C / c)),
        abs_nonneg (Real.log (l / (M+1))), abs_nonneg (Real.log (C / c))]
  have i1 : Integrable (lr θ f g) (densLaw f) := by
    refine .of_bound hm.aestronglyMeasurable Λ ?_
    have h : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 := withDensity_absolutelyContinuous _ _ unit_ae
    exact h.mono hΛ
  have i2 (i : Fin n) : Integrable (fun X => lr θ f g (X i)) (sampleLaw f n) :=
    integrable_comp_eval (i := i) i1
  have e1 : ∫ X, Real.log (ratio α θ f g X) ∂sampleLaw f n =
      α * (n / (1-θ)) * ∫ x, mixed θ f x * lr θ f g x ∂unitVol := by
    rw [integral_congr_ae (s.sample_ae.mono fun X hX => log_ratio s hg hX), integral_const_mul,
      integral_add (integrable_finsetSum _ fun i _ => i2 i) (integrable_const _),
      integral_finsetSum _ fun i _ => i2 i]
    have h6 (i : Fin n) : ∫ X, lr θ f g (X i) ∂sampleLaw f n = ∫ x, f x * lr θ f g x ∂unitVol := by
      rw [← s.law_integral]
      exact integral_comp_eval (μ := fun _ : Fin n => densLaw f) (i := i) hm.aestronglyMeasurable
    simp only [h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul]
    rw [s.mixed_integral hm hΛ]
    field_simp
  have ig : Integrable g unitVol := unit_int hg.meas fun x hx => by
    rw [abs_of_pos (h1 x hx)]; exact hg.up x hx
  have im : Integrable (mixed θ f) unitVol := unit_int s.mixed_meas fun x _ => by
    rw [abs_of_nonneg (s.mixed_nonneg x)]; exact s.mixed_le x
  have iq : Integrable (fun x => (g x - mixed θ f x) ^ 2) unitVol :=
    unit_int (B := (C + (M+1)) ^ 2) ((hg.meas.sub s.mixed_meas).pow_const 2) fun x hx => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;>
        linarith [h1 x hx, h2 x hx, hg.up x hx, s.mixed_le x]
  have h7 := unit_mono ((ig.sub im).sub (iq.div_const a))
    (im.mul_bdd (c := Λ) hm.aestronglyMeasurable (unit_ae.mono hΛ)) fun x hx => by
      have p1 := h1 x hx
      have p2 := h2 x hx
      have h8 := Real.log_le_sub_one_of_pos (div_pos p2 p1)
      have h9 : lr θ f g x = -Real.log (mixed θ f x / g x) := by
        rw [lr, ← Real.log_inv, inv_div]
      have h10 : (g x - mixed θ f x) ^ 2 / g x ≤ (g x - mixed θ f x) ^ 2 / a :=
        div_le_div_of_nonneg_left (sq_nonneg _) ha (hga x hx)
      have h11 : mixed θ f x * (mixed θ f x / g x - 1) =
          (g x - mixed θ f x) ^ 2 / g x - (g x - mixed θ f x) := by field_simp; ring
      have h12 := mul_le_mul_of_nonneg_left h8 p2.le
      simp only [Pi.sub_apply]
      rw [h9]; linarith
  have e2 := integral_sub (ig.sub im) (iq.div_const a)
  have e3 := integral_sub ig im
  simp only [Pi.sub_apply] at e2 e3 h7
  rw [e2, e3, hg.mass, s.mixed_mass, integral_div] at h7
  rw [e1, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := div_le_div_of_nonneg_right he ha.le
  linarith

end OracleCount.JumpRisk.Weights
