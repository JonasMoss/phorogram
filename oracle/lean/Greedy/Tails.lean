import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sixth moment from a marginal tail estimate

The cutoff doubles from 512. Each new shell contributes at most 64 C/u²
to the expectation, absorbed by the decrease of the reserve 128 C/u².
No independence or bound on the range of the variable is needed.
-/

open MeasureTheory Filter
noncomputable section
namespace GreedyTails

def sixthBound (C : ℝ) : ℝ := 512^6 + 128*C/512^2

theorem sixthBound_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ sixthBound C := by
  unfold sixthBound
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℝ} {C : ℝ}

private def cut (e : Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ := min (e ω ^ 6) (u ^ 6)

private theorem cut_meas (he : Measurable e) (u : ℝ) : Measurable (cut e u) :=
  (he.pow_const 6).min measurable_const

omit [MeasurableSpace Ω] in
private theorem cut_nn (e : Ω → ℝ) (u : ℝ) (ω : Ω) : 0 ≤ cut e u ω := by
  unfold cut
  exact le_min (by positivity) (by positivity)

private theorem cut_int (he : Measurable e) (u : ℝ) : Integrable (cut e u) μ := by
  apply (integrable_const (u^6)).mono' (cut_meas he u).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (cut_nn e u ω)]
  exact min_le_right _ _

private theorem shell (hc : 0 ≤ C) (he : Measurable e) (hn : ∀ ω, 0 ≤ e ω)
    {u : ℝ} (hu : 0 < u) (ht : μ.real {ω | u < e ω} ≤ C/u^8) :
    (∫ ω, cut e (2*u) ω ∂μ) + 128*C/(2*u)^2 ≤
    (∫ ω, cut e u ω ∂μ) + 128*C/u^2 := by
  let A := {ω | u < e ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const he
  let g := A.indicator (fun _ => (2*u)^6)
  have hi : Integrable g μ := (integrable_const _).indicator hA
  have hb (ω : Ω) : cut e (2*u) ω ≤ cut e u ω + g ω := by
    by_cases ha : ω ∈ A
    · unfold g
      rw [Set.indicator_of_mem ha]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (cut_nn e u ω))
    · have hew : e ω ≤ u := le_of_not_gt ha
      unfold g cut
      rw [Set.indicator_of_notMem ha,add_zero,
        min_eq_left (pow_le_pow_left₀ (hn ω) hew 6)]
      exact min_le_left _ _
  have hstep := integral_mono (cut_int he (2*u)) ((cut_int he u).add hi) hb
  simp only [Pi.add_apply] at hstep
  rw [integral_add (cut_int he u) hi] at hstep
  have hgt : (∫ ω, g ω ∂μ) ≤ (C/u^8)*(2*u)^6 := by
    unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hrem : C/u^8*(2*u)^6 + 128*C/(2*u)^2 ≤ 128*C/u^2 := by
    field_simp
    linarith only [hc]
  linarith only [hstep,hgt,hrem]

private def radius (n : ℕ) : ℝ := 512 * 2^n

private theorem radius_ge (n : ℕ) : 512 ≤ radius n := by
  unfold radius
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

private theorem cut_bound (hc : 0 ≤ C) (he : Measurable e) (hn : ∀ ω, 0 ≤ e ω)
    (ht : ∀ u : ℝ, 512 ≤ u → μ.real {ω | u < e ω} ≤ C / u^8)
    (n : ℕ) :
    (∫ ω, cut e (radius n) ω ∂μ) + 128*C/(radius n)^2 ≤ sixthBound C := by
  induction n with
  | zero =>
    have hb : (∫ ω, cut e 512 ω ∂μ) ≤ 512^6 := by
      have hmono := integral_mono (μ:=μ) (cut_int he 512) (integrable_const ((512:ℝ)^6))
        (fun ω => min_le_right _ _)
      simpa using hmono
    rw [show radius 0 = 512 by simp [radius]]
    exact add_le_add_left hb _
  | succ n ih =>
    have hstep := shell hc he hn (by linarith only [radius_ge n] : 0 < radius n)
      (ht _ (radius_ge n))
    rw [show radius (n+1) = 2*radius n by simp [radius, pow_succ]; ring]
    exact hstep.trans ih

/-- Bound the sixth moment by a constant depending only on the upper
tail coefficient. No a priori integrability or boundedness is assumed. -/
theorem sixth_moment (hc : 0 ≤ C) (he : Measurable e) (hn : ∀ ω, 0 ≤ e ω)
    (ht : ∀ u : ℝ, 512 ≤ u → μ.real {ω | u < e ω} ≤ C / u^8) :
    Integrable (fun ω => e ω ^ 6) μ ∧ (∫ ω, e ω ^ 6 ∂μ) ≤ sixthBound C := by
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (cut e (radius n) ω)
  have hm (n : ℕ) : Measurable (f n) := (cut_meas he _).ennreal_ofReal
  have hmono : Monotone f := by
    intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min le_rfl
    apply pow_le_pow_left₀ (by unfold radius; positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) (by norm_num)
  have hub : (∫⁻ ω, ENNReal.ofReal (e ω ^ 6) ∂μ) ≤ ENNReal.ofReal (sixthBound C) := by
    calc
      _ ≤ ∫⁻ ω, ⨆ n, f n ω ∂μ := by
        apply lintegral_mono
        intro ω
        obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (e ω) (by norm_num : (1:ℝ) < 2)
        have hr : e ω ≤ radius n :=
          hn'.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
        refine le_iSup_of_le n ?_
        unfold f cut
        rw [min_eq_left (pow_le_pow_left₀ (hn ω) hr 6)]
      _ ≤ _ := by
        rw [lintegral_iSup hm hmono]
        apply iSup_le
        intro n
        unfold f
        rw [← ofReal_integral_eq_lintegral_ofReal (cut_int he _) (Eventually.of_forall
          (cut_nn e (radius n)))]
        exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (by positivity)).trans
          (cut_bound hc he hn ht n))
  have hnn : 0 ≤ᵐ[μ] fun ω => e ω ^ 6 := Eventually.of_forall (fun ω => by
    change 0 ≤ e ω ^ 6
    positivity)
  have hm' : AEStronglyMeasurable (fun ω => e ω ^ 6) μ :=
    (he.pow_const 6).aestronglyMeasurable
  refine ⟨⟨hm', (hasFiniteIntegral_iff_ofReal hnn).mpr
    (lt_of_le_of_lt hub ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hub).trans_eq
    (ENNReal.toReal_ofReal (sixthBound_nonneg hc))

#print axioms GreedyTails.sixth_moment

end GreedyTails
