module

public import JumpRisk.Measurable
public import GeneralPilot.Loss

/-! # The mean of a power of the likelihood ratio

The data have the density f on (0,1]. The likelihood has nθ/(1-θ) extra observations in the mean,
spread evenly over (0,1] (`lik`), so it belongs to h = (1-θ)f+θ. For a density g let R be the
likelihood ratio of g and h to the power α. `ratio_mean`: the mean of R is at most
exp(-κ N H²(g,h)), where κ = min(α,1-α), N = n/(1-θ) and H² is the Hellinger distance `hell`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

/-- **The likelihood** of g at the sample X, with nθ/(1-θ) even pseudo-observations. -/
def lik {n : ℕ} (θ : ℝ) (X : Fin n → ℝ) (g : ℝ → ℝ) : ℝ :=
  (∏ i, g (X i)) * Real.exp (n * θ / (1 - θ) * ∫ x in (0:ℝ)..1, Real.log (g x))

/-- The squared Hellinger distance on (0,1]. -/
def hell (g h : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (√(g x) - √(h x)) ^ 2

/-- The density f, mixed with the uniform density. -/
def mixed (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (1 - θ) * f x + θ

/-- f is a density on (0,1] with values in [0,M], and the mixture is at least c. -/
structure Setup (f : ℝ → ℝ) (θ c M : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  mass : ∫ x, f x ∂unitVol = 1
  θ0 : 0 ≤ θ
  θ1 : θ < 1
  c0 : 0 < c
  low : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ mixed θ f x

/-- g is a density with values in [l,C] on (0,1]. -/
structure Model (l C : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  pos : 0 < l
  low : ∀ x ∈ Ioc (0:ℝ) 1, l ≤ g x
  up : ∀ x ∈ Ioc (0:ℝ) 1, g x ≤ C
  mass : ∫ x, g x ∂unitVol = 1

instance : IsProbabilityMeasure unitVol := unitVol_isProb

theorem unit_ae : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

/-- Bounded functions on (0,1] are integrable. -/
theorem unit_int {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (h : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) :
    Integrable u unitVol :=
  .of_bound hu.aestronglyMeasurable B (unit_ae.mono h)

theorem unit_mono {u v : ℝ → ℝ} (hu : Integrable u unitVol) (hv : Integrable v unitVol)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, u x ≤ v x) : ∫ x, u x ∂unitVol ≤ ∫ x, v x ∂unitVol :=
  integral_mono_ae hu hv (unit_ae.mono h)

theorem interval_eq (u : ℝ → ℝ) : ∫ x in (0:ℝ)..1, u x = ∫ x, u x ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

/-- **The inequality for the exponent α**, point by point. -/
theorem hell_pt {g h α : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (h0 : 0 < α) (h1 : α < 1) :
    g ^ α * h ^ (1-α) ≤ α * g + (1-α) * h - min α (1-α) * (√g - √h) ^ 2 := by
  have eg := Real.sq_sqrt hg
  have eh := Real.sq_sqrt hh
  have key : ∀ {a b β : ℝ}, 0 ≤ a → 0 ≤ b → 1/2 ≤ β → β < 1 →
      a ^ β * b ^ (1-β) ≤ (2*β-1) * a + (2-2*β) * (√a * √b) := fun {a b β} ha hb h2 h3 => by
    have h4 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2*β-1) (w₂ := 2-2*β) (by linarith)
      (by linarith) ha (Real.sqrt_nonneg (a*b)) (by ring)
    rw [Real.sqrt_mul ha] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← mul_assoc,
      ← Real.rpow_add_of_nonneg ha (by linarith) (by linarith)]
    congr 2 <;> ring
  rcases le_total (1/2) α with h2 | h2
  · have := key hg hh h2 h1
    rw [min_eq_right (by linarith)]
    nlinarith
  · have := key hh hg (by linarith : 1/2 ≤ 1-α) (by linarith)
    rw [min_eq_left (by linarith), mul_comm]
    rw [sub_sub_cancel] at this
    nlinarith

variable {f g : ℝ → ℝ} {θ c M l C α : ℝ} {n : ℕ}

namespace Setup
variable (s : Setup f θ c M)
include s

theorem mixed_meas : Measurable (mixed θ f) := (s.meas.const_mul _).add_const _

theorem mixed_le (x : ℝ) : mixed θ f x ≤ M + 1 := by
  have := s.le x; have := s.nonneg x; have := s.θ0; have := s.θ1
  unfold mixed; nlinarith

theorem mixed_nonneg (x : ℝ) : 0 ≤ mixed θ f x := by
  have := s.nonneg x; have := s.θ0; have := s.θ1
  unfold mixed; nlinarith

theorem f_int : Integrable f unitVol :=
  unit_int s.meas fun x _ => by rw [abs_of_nonneg (s.nonneg x)]; exact s.le x

/-- Means under the mixture. -/
theorem mixed_integral {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) : ∫ x, mixed θ f x * u x ∂unitVol =
      (1-θ) * (∫ x, f x * u x ∂unitVol) + θ * ∫ x, u x ∂unitVol := by
  have i1 : Integrable (fun x => f x * u x) unitVol :=
    s.f_int.mul_bdd (c := B) hu.aestronglyMeasurable (unit_ae.mono hB)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    ((unit_int hu hB).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [mixed]; ring)

theorem mixed_mass : ∫ x, mixed θ f x ∂unitVol = 1 := by
  have := s.mixed_integral (u := fun _ => 1) measurable_const (B := 1) (by simp)
  simp only [mul_one, s.mass, integral_const, probReal_univ, smul_eq_mul] at this
  rw [this]; ring

/-- Means under the law of one observation. -/
theorem law_integral (u : ℝ → ℝ) : ∫ x, u x ∂densLaw f = ∫ x, f x * u x ∂unitVol := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul s.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (s.nonneg _), smul_eq_mul]; rfl

theorem law_prob : IsProbabilityMeasure (densLaw f) where
  measure_univ := by
    rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ, ← unitVol,
      ← ofReal_integral_eq_lintegral_ofReal s.f_int (ae_of_all _ s.nonneg), s.mass,
      ENNReal.ofReal_one]

/-- All observations lie in (0,1]. -/
theorem sample_ae : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ioc (0:ℝ) 1 := by
  have := s.law_prob
  have h : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 := withDensity_absolutelyContinuous _ _ unit_ae
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval _ i).ae h

end Setup

/-- The likelihood ratio of g and the mixture, to the power α. -/
def ratio (α θ : ℝ) (f g : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  lik θ X fun x => (g x / mixed θ f x) ^ α

/-- Jensen's inequality for the logarithm. -/
theorem log_jensen {u : ℝ → ℝ} (hu : Measurable u) {a B : ℝ} (ha : 0 < a)
    (hB : ∀ x ∈ Ioc (0:ℝ) 1, a ≤ u x ∧ u x ≤ B) :
    0 < ∫ x, u x ∂unitVol ∧ Integrable (fun x => Real.log (u x)) unitVol ∧
      ∫ x, Real.log (u x) ∂unitVol ≤ Real.log (∫ x, u x ∂unitVol) := by
  have i1 : Integrable u unitVol := unit_int hu fun x hx => by
    rw [abs_of_pos (ha.trans_le (hB x hx).1)]; exact (hB x hx).2
  have hv : 0 < ∫ x, u x ∂unitVol := by
    have := unit_mono (integrable_const a) i1 fun x hx => (hB x hx).1
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  have i2 : Integrable (fun x => Real.log (u x)) unitVol :=
    unit_int (B := |Real.log a| + |Real.log B|) (Real.measurable_log.comp hu) fun x hx => by
      have h1 := Real.log_le_log ha (hB x hx).1
      have h2 := Real.log_le_log (ha.trans_le (hB x hx).1) (hB x hx).2
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log B),
        abs_nonneg (Real.log a), abs_nonneg (Real.log B)]
  refine ⟨hv, i2, ?_⟩
  set v := ∫ x, u x ∂unitVol
  have := unit_mono i2 ((i1.div_const v).add (integrable_const (Real.log v - 1))) fun x hx => by
    have h1 := ha.trans_le (hB x hx).1
    have h2 := Real.log_le_sub_one_of_pos (div_pos h1 hv)
    rw [Real.log_div h1.ne' hv.ne'] at h2
    simp only [Pi.add_apply]; linarith
  have e := integral_add (i1.div_const v) (integrable_const (μ := unitVol) (Real.log v - 1))
  simp only [Pi.add_apply] at this e
  rw [e, integral_div, integral_const, div_self hv.ne'] at this
  simpa using this

/-- The bounds of the ratio at one point. -/
theorem ratio_pt (s : Setup f θ c M) (hg : Model l C g) (h0 : 0 < α) :
    ∀ x ∈ Ioc (0:ℝ) 1, (l / (M+1)) ^ α ≤ (g x / mixed θ f x) ^ α ∧
      (g x / mixed θ f x) ^ α ≤ (C / c) ^ α := fun x hx => by
  have h1 := s.low x hx
  have h2 := s.mixed_le x
  have h3 := s.c0
  have h4 := hg.pos
  have h5 := hg.low x hx
  have h6 := hg.up x hx
  exact ⟨Real.rpow_le_rpow (div_nonneg h4.le (by linarith))
      (div_le_div₀ (by linarith) h5 (by linarith) h2) h0.le,
    Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
      (div_le_div₀ (by linarith) h6 (by linarith) h1) h0.le⟩

/-- **The mean of the ratio.** -/
theorem ratio_mean (s : Setup f θ c M) (hg : Model l C g) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∫ X, ratio α θ f g X ∂sampleLaw f n ≤
      Real.exp (-(min α (1-α) * (n / (1-θ)) * hell g (mixed θ f))) := by
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have hθ0 := s.θ0
  have hM : 0 < M + 1 := s.c0.trans_le ((s.low 1 (by simp)).trans (s.mixed_le 1))
  set r : ℝ → ℝ := fun x => (g x / mixed θ f x) ^ α with hr
  have hrm : Measurable r := (hg.meas.div s.mixed_meas).pow_const _
  have hb := ratio_pt s hg h0
  have ha : 0 < (l / (M+1)) ^ α := Real.rpow_pos_of_pos (div_pos hg.pos hM) _
  obtain ⟨hv, -, hj⟩ := log_jensen hrm ha hb
  have hr0 : ∀ x ∈ Ioc (0:ℝ) 1, 0 < r x := fun x hx => ha.trans_le (hb x hx).1
  have hrb : ∀ x ∈ Ioc (0:ℝ) 1, |r x| ≤ (C / c) ^ α := fun x hx => by
    rw [abs_of_pos (hr0 x hx)]; exact (hb x hx).2
  set v := ∫ x, r x ∂unitVol
  set u := ∫ x, f x * r x ∂unitVol with hu
  have hu0 : 0 ≤ u := integral_nonneg_of_ae (unit_ae.mono fun x hx =>
    mul_nonneg (s.nonneg x) (hr0 x hx).le)
  have := s.law_prob
  have e1 : ∫ X, ratio α θ f g X ∂sampleLaw f n =
      u ^ n * Real.exp (n * θ / (1-θ) * ∫ x, Real.log (r x) ∂unitVol) := by
    simp only [ratio, lik, integral_mul_const, interval_eq]
    congr 1
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := densLaw f) r
    rw [Fintype.card_fin, s.law_integral] at this
    exact this
  have e2 : Real.exp (n * θ / (1-θ) * ∫ x, Real.log (r x) ∂unitVol) ≤ v ^ (n * θ / (1-θ)) := by
    rw [Real.rpow_def_of_pos hv, mul_comm (Real.log v)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hj (by positivity))
  have e3 : u ^ n * v ^ (n * θ / (1-θ)) = (u ^ (1-θ) * v ^ θ) ^ (n / (1-θ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu0, ← Real.rpow_mul hv.le,
      mul_div_cancel₀ _ hθ.ne', Real.rpow_natCast]
    congr 2; ring
  have e4 : u ^ (1-θ) * v ^ θ ≤ ∫ x, mixed θ f x * r x ∂unitVol := by
    rw [s.mixed_integral hrm hrb]
    exact Real.geom_mean_le_arith_mean2_weighted hθ.le hθ0 hu0 hv.le (by ring)
  have hg0 : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ g x := fun x hx => hg.pos.le.trans (hg.low x hx)
  have ig : Integrable g unitVol := unit_int hg.meas fun x hx => by
    rw [abs_of_nonneg (hg0 x hx)]; exact hg.up x hx
  have im : Integrable (mixed θ f) unitVol := unit_int s.mixed_meas fun x _ => by
    rw [abs_of_nonneg (s.mixed_nonneg x)]; exact s.mixed_le x
  have iH : Integrable (fun x => (√(g x) - √(mixed θ f x)) ^ 2) unitVol :=
    unit_int (B := C + (M + 1)) ((hg.meas.sqrt.sub s.mixed_meas.sqrt).pow_const 2) fun x hx => by
      have a1 := Real.sq_sqrt (hg0 x hx)
      have a2 := Real.sq_sqrt (s.mixed_nonneg x)
      have a3 := mul_nonneg (Real.sqrt_nonneg (g x)) (Real.sqrt_nonneg (mixed θ f x))
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hg.up x hx, s.mixed_le x]
  have e5 : ∫ x, mixed θ f x * r x ∂unitVol ≤
      Real.exp (-(min α (1-α) * hell g (mixed θ f))) := by
    have a1 := unit_mono (u := fun x => mixed θ f x * r x)
      (v := fun x => α * g x + (1-α) * mixed θ f x -
        min α (1-α) * (√(g x) - √(mixed θ f x)) ^ 2)
      (im.mul_bdd (c := (C/c)^α) hrm.aestronglyMeasurable (unit_ae.mono hrb))
      (((ig.const_mul _).add (im.const_mul _)).sub (iH.const_mul _)) fun x hx => by
        refine le_trans (le_of_eq ?_) (hell_pt (hg0 x hx) (s.mixed_nonneg x) h0 h1)
        have hm := s.c0.trans_le (s.low x hx)
        simp only [hr]
        rw [Real.div_rpow (hg0 x hx) hm.le, Real.rpow_sub hm, Real.rpow_one]
        field_simp
    have a2 := integral_sub ((ig.const_mul α).add (im.const_mul (1-α)))
      (iH.const_mul (min α (1-α)))
    have a3 := integral_add (ig.const_mul α) (im.const_mul (1-α))
    simp only [Pi.add_apply] at a2 a3
    rw [a2, a3, integral_const_mul, integral_const_mul, integral_const_mul, hg.mass,
      s.mixed_mass] at a1
    have a4 := Real.add_one_le_exp (-(min α (1-α) * hell g (mixed θ f)))
    unfold hell at a4 ⊢
    rw [interval_eq] at a4 ⊢
    linarith
  rw [e1]
  calc _ ≤ u ^ n * v ^ (n * θ / (1-θ)) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ (Real.exp (-(min α (1-α) * hell g (mixed θ f)))) ^ (n / (1-θ)) := by
        rw [e3]
        exact Real.rpow_le_rpow (by positivity) (e4.trans e5) (by positivity)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

end OracleCount.JumpRisk.Weights
