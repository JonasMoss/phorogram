import LocalMinimax.Average
import NoUniform.Ratio

/-! # The mean loss at a fixed sample size depends continuously on the density

For an estimator with values in [0,2] and densities with values in [0,2], the mean losses at f and g differ by at most a
constant times ∫|f - g|. The constant depends on the sample size. So a later change of the density that is small in this
sense does not undo an earlier lower bound. -/

open Set MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace OracleCount.RuleFails
open GeneralPilot LocalMinimax NoUniform

variable {n : ℕ} {f g : ℝ → ℝ}

theorem prod_close {ι : Type} (s : Finset ι) {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ 2^s.card * ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have p0 : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i _ => (hu i).1
    have p1 : ∏ i ∈ s, u i ≤ 2^s.card := by
      simpa using Finset.prod_le_prod₀ (s := s) (fun i _ => (hu i).1) fun i _ => (hu i).2
    have s0 : 0 ≤ ∑ i ∈ s, |u i - v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e : u j * ∏ i ∈ s, u i - v j * ∏ i ∈ s, v i =
      (u j - v j) * ∏ i ∈ s, u i + v j * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (hv j).1, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left p1 (abs_nonneg (u j - v j))
    have h2 := mul_le_mul (hv j).2 ih (abs_nonneg _) zero_le_two
    have h3 : 0 ≤ |u j - v j| * 2^s.card := by positivity
    linarith

theorem risk_eq (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h2 : ∀ x, f x ≤ 2) {est : (Fin n → ℝ) → ℝ → ℝ}
    (hest : Measurable (uncurry est)) : risk est f =
      ∫⁻ X, (∫⁻ x, ENNReal.ofReal (dens f X * (est X x - f x)^2) ∂unif) ∂Measure.pi fun _ => unif := by
  have hl : Measurable fun X => ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal ((est X x - f x)^2) :=
    ((hest.sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have e : sampleLaw f n = (Measure.pi fun _ => unif).withDensity fun X => ENNReal.ofReal (dens f X) :=
    iid_density (μ := unif) hf h0 h2
  rw [risk, e, lintegral_withDensity_eq_lintegral_mul _ (dens_meas hf).ennreal_ofReal hl]
  refine lintegral_congr fun X => ?_
  rw [Pi.mul_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (dens_nonneg h0 X)).symm

theorem point_close (f0 : ∀ x, 0 ≤ f x ∧ f x ≤ 2) (g0 : ∀ x, 0 ≤ g x ∧ g x ≤ 2) (X : Fin n → ℝ) {x e : ℝ}
    (he : 0 ≤ e ∧ e ≤ 2) : dens g X * (e - g x)^2 ≤
      dens f X * (e - f x)^2 + 4*2^n * (|g x - f x| + ∑ i, |g (X i) - f (X i)|) := by
  set w : ℝ → ℝ := fun x => |g x - f x| with hw
  have w0 (x) : 0 ≤ w x := abs_nonneg _
  have a1 := prod_close Finset.univ (fun i => g0 (X i)) fun i => f0 (X i)
  rw [Finset.card_univ, Fintype.card_fin] at a1
  have a2 : dens g X ≤ 2^n := by
    simpa [dens] using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (g0 (X i)).1) fun i _ => (g0 (X i)).2
  have a0 := dens_nonneg (fun x => (g0 x).1) X
  have a3 : (e - g x)^2 - (e - f x)^2 ≤ 4 * w x := by
    obtain ⟨b3, b4⟩ := he
    obtain ⟨b5, b6⟩ := f0 x
    obtain ⟨b7, b8⟩ := g0 x
    have c : (e - g x)^2 - (e - f x)^2 = (f x - g x) * (2*e - f x - g x) := by ring
    rw [c]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm (f x), mul_comm]
    have : |2*e - f x - g x| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right this (w0 x)
  have a4 : (e - f x)^2 ≤ 4 := by nlinarith [he, f0 x]
  have a5 : dens g X - dens f X ≤ 2^n * ∑ i, w (X i) := (le_abs_self _).trans a1
  have s0 : 0 ≤ ∑ i, w (X i) := Finset.sum_nonneg fun i _ => w0 _
  have a6 : dens g X * ((e - g x)^2 - (e - f x)^2) ≤ 2^n * (4 * w x) :=
    (mul_le_mul_of_nonneg_left a3 a0).trans (mul_le_mul_of_nonneg_right a2 (by linarith [w0 x]))
  have a7 : (dens g X - dens f X) * (e - f x)^2 ≤ (2^n * ∑ i, w (X i)) * 4 :=
    (mul_le_mul_of_nonneg_right a5 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left a4 (by positivity))
  linarith

theorem noise_int {w : ℝ → ℝ} (wm : Measurable w) (w0 : ∀ x, 0 ≤ w x) (wi : Integrable w unif) :
    ∫⁻ X, (∫⁻ x, ENNReal.ofReal (w x + ∑ i : Fin n, w (X i)) ∂unif) ∂(Measure.pi fun _ : Fin n => unif) =
      ENNReal.ofReal ((n+1) * ∫ x, w x ∂unif) := by
  have hs (X : Fin n → ℝ) : ∫⁻ x, ENNReal.ofReal (w x + ∑ i, w (X i)) ∂unif =
      (∫⁻ x, ENNReal.ofReal (w x) ∂unif) + ∑ i, ENNReal.ofReal (w (X i)) := by
    have h (x) : ENNReal.ofReal (w x + ∑ i, w (X i)) = ENNReal.ofReal (w x) + ∑ i, ENNReal.ofReal (w (X i)) := by
      rw [ENNReal.ofReal_add (w0 x) (Finset.sum_nonneg fun i _ => w0 (X i)), ENNReal.ofReal_sum_of_nonneg fun i _ => w0 (X i)]
    simp only [h]
    rw [lintegral_add_left wm.ennreal_ofReal, lintegral_const, measure_univ, mul_one]
  have hi (i : Fin n) : ∫⁻ X, ENNReal.ofReal (w (X i)) ∂Measure.pi (fun _ : Fin n => unif) =
      ∫⁻ x, ENNReal.ofReal (w x) ∂unif :=
    (measurePreserving_eval (fun _ : Fin n => unif) i).lintegral_comp wm.ennreal_ofReal
  have m3 (i : Fin n) : Measurable fun X : Fin n → ℝ => ENNReal.ofReal (w (X i)) :=
    wm.ennreal_ofReal.comp (measurable_pi_apply i)
  simp only [hs]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_finsetSum _ fun i _ => m3 i]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal wi (ae_of_all _ w0),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  ring

/-- **The mean losses at two near densities are near.** -/
theorem risk_close (hf : Measurable f) (hg : Measurable g) (f0 : ∀ x, 0 ≤ f x ∧ f x ≤ 2) (g0 : ∀ x, 0 ≤ g x ∧ g x ≤ 2)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) (he : ∀ X x, 0 ≤ est X x ∧ est X x ≤ 2) :
    risk est g ≤ risk est f + ENNReal.ofReal (4*2^n*((n+1) * ∫ x, |g x - f x| ∂unif)) := by
  have wm : Measurable fun x => |g x - f x| := (hg.sub hf).abs
  have wi : Integrable (fun x => |g x - f x|) unif :=
    (integrable_const (2:ℝ)).mono' wm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      constructor <;> linarith [(f0 x).1, (f0 x).2, (g0 x).1, (g0 x).2])
  have m1 : Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal (dens f z.1 * (est z.1 z.2 - f z.2)^2) :=
    (((dens_meas hf).comp measurable_fst).mul ((hest.sub (hf.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have m2 (X : Fin n → ℝ) : Measurable fun x => ENNReal.ofReal (dens f X * (est X x - f x)^2) :=
    (measurable_const.mul (((hest.comp (measurable_const.prodMk measurable_id)).sub hf).pow_const 2)).ennreal_ofReal
  have m4 : Measurable fun X => ∫⁻ x, ENNReal.ofReal (dens f X * (est X x - f x)^2) ∂unif := m1.lintegral_prod_right'
  rw [risk_eq hg (fun x => (g0 x).1) (fun x => (g0 x).2) hest, risk_eq hf (fun x => (f0 x).1) (fun x => (f0 x).2) hest,
    ENNReal.ofReal_mul (by positivity), ← noise_int wm (fun _ => abs_nonneg _) wi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left m4]
  refine lintegral_mono fun X => ?_
  beta_reduce
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (m2 X)]
  refine lintegral_mono fun x => ?_
  beta_reduce
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
    (mul_nonneg (dens_nonneg (fun x => (f0 x).1) X) (sq_nonneg _))
    (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (point_close f0 g0 X (he X x))

/-- The estimator, cut off at 0 and 2. -/
def clip (est : (Fin n → ℝ) → ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := max 0 (min 2 (est X x))

theorem clip_meas {est : (Fin n → ℝ) → ℝ → ℝ} (h : Measurable (uncurry est)) : Measurable (uncurry (clip est)) :=
  measurable_const.max (measurable_const.min h)

theorem clip_mem (est : (Fin n → ℝ) → ℝ → ℝ) (X x) : 0 ≤ clip est X x ∧ clip est X x ≤ 2 :=
  ⟨le_max_left _ _, max_le zero_le_two (min_le_left _ _)⟩

theorem clip_risk (est : (Fin n → ℝ) → ℝ → ℝ) (f0 : ∀ x, 0 ≤ f x ∧ f x ≤ 2) : risk (clip est) f ≤ risk est f := by
  refine lintegral_mono fun X => lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h1, h2⟩ := f0 x
  rw [clip]
  rcases le_total (est X x) 2 with h | h
  · rw [min_eq_right h]
    rcases le_total 0 (est X x) with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h']; nlinarith
  · rw [min_eq_left h, max_eq_right zero_le_two]; nlinarith

end OracleCount.RuleFails
