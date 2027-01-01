module

public import TameBins.FlatSup
public import TameBins.FlatDev
public import TameBins.FlatLaw
public import TameBins.CriticalCutSup
import Mathlib.Tactic

/-!
# The count errors of a sample from any density

`err_moment`: one variable `q` with bounded 32nd moments, uniformly in `n`, bounds all count errors
divided by √n. `err_local`: the errors close to a point are small compared with √n.
`many_near`: the number of observations in an interval is not much smaller than its mean.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (knots)
open OracleCount (iidLaw uniformLaw)
open Profile.Tails.Cut (dist dist_mono dist_law below_dist uniform_law dev pop dev_sup)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem dist_diff (hf : Density f) (x y : ℝ) : dist f y - dist f x = ∫ t in x..y, f t :=
  hf.cdf_diff x y

/-- The distribution function takes the sample to a uniform one. -/
theorem dist_sample (hf : Density f) (n : ℕ) :
    MeasurePreserving (fun (X : Fin n → ℝ) i => dist f (X i)) (samples f n) (iidLaw uniformLaw n) := by
  have := hf.prob
  refine measurePreserving_pi _ _ fun _ => ⟨(dist_mono f).measurable, ?_⟩
  exact (dist_law hf).trans (uniform_law.trans (Measure.restrict_congr_set Ico_ae_eq_Ioc.symm))

theorem samples_inj (hf : Density f) (n : ℕ) : ∀ᵐ X ∂samples f n, Function.Injective X := by
  filter_upwards [(dist_sample hf n).quasiMeasurePreserving.ae (ae_inj n)] with X hX i j hij
  exact hX (by simp only [hij])

theorem upto_le_succ (hX : Function.Injective X) (x : ℝ) : upto X x ≤ below X x + 1 := by
  classical
  have h1 : (Finset.univ.filter fun i => X i = x).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hX ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  refine le_trans ?_ (Nat.add_le_add_left h1 _)
  rw [upto, below]
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  have hi : X i ≤ x := (Finset.mem_filter.1 hi).2
  rcases hi.lt_or_eq with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The error between two knots and the error of the counts. -/
theorem dv_le (hX : Function.Injective X) {z z' : Knot} (hz : z ∈ knots D X) (hz' : z' ∈ knots D X)
    {S : ℝ} (h : |(below X z'.1 : ℝ) - below X z.1 - n * ∫ t in z.1..z'.1, f t| ≤ S) :
    |dv f n z z'| ≤ S + 1 := by
  have a1 : (below X z.1 : ℝ) ≤ z.2 := by exact_mod_cast hz.2.1
  have a2 : (z.2 : ℝ) ≤ below X z.1 + 1 := by exact_mod_cast hz.2.2.trans (upto_le_succ hX _)
  have a3 : (below X z'.1 : ℝ) ≤ z'.2 := by exact_mod_cast hz'.2.1
  have a4 : (z'.2 : ℝ) ≤ below X z'.1 + 1 := by exact_mod_cast hz'.2.2.trans (upto_le_succ hX _)
  rw [abs_le] at h ⊢
  unfold dv
  constructor <;> linarith [h.1, h.2]

/-- **All count errors have high moments.** -/
theorem err_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ), Density f → ∀ n : ℕ, 2 ≤ n →
    ∃ q : (Fin n → ℝ) → ℝ, Measurable q ∧ (∀ X, 0 ≤ q X) ∧
      Integrable (fun X => q X ^ 32) (samples f n) ∧ ∫ X, q X ^ 32 ∂samples f n ≤ C ∧
      ∀ᵐ X ∂samples f n, ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 →
        |dv f n z z'| ≤ √n * q X + 1 := by
  obtain ⟨C, hC, H⟩ := sup_moment
  refine ⟨C, hC, fun f D hf n hn => ?_⟩
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := H n hn
  have hp := dist_sample hf n
  refine ⟨fun X => q fun i => dist f (X i), q1.comp hp.measurable, fun X => q2 _,
    hp.integrable_comp_of_integrable q3, le_of_eq_of_le ?_ q4, ?_⟩
  · rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (q1.pow_const 32).aestronglyMeasurable]
  filter_upwards [hp.quasiMeasurePreserving.ae q5, samples_inj hf n, below_dist hf n]
    with X h1 h2 h3 z hz z' hz' hzz
  refine dv_le h2 hz hz' ?_
  have h4 := h1 (dist f z.1) (dist f z'.1) (ProbabilityTheory.cdf_nonneg _ _) (dist_mono f hzz.le)
    (ProbabilityTheory.cdf_le_one _ _)
  rwa [h3, h3, dist_diff hf] at h4

/-- **The errors close to a point.** -/
theorem err_local (hf : Density f) (D : Set ℝ) (x : ℝ) {ε ρ₀ : ℝ} (hε : 0 < ε) (hρ₀ : 0 < ρ₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ n : ℕ, 0 < n → ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
      (samples f n).real B ≤ ε ∧ ∀ᵐ X ∂samples f n, X ∉ B →
        Err f n D X (x - ρ) (x + ρ) (ε*√n + 1) := by
  have := hf.prob
  obtain ⟨A, hA, H⟩ := dev_sup
  let h := ε^3/(4*A)
  have hh : 0 < h := by positivity
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hf.cdf_cont.continuousAt (x := x)) h hh
  refine ⟨min ρ₀ (δ/2), by positivity, min_le_left _ _, fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : √(n:ℝ)^2 = n := Real.sq_sqrt hn'.le
  let bad : Set (Fin n → ℝ) := {X | ¬ ∀ s, pop f n x s ≤ h*n → dev f X x s ^ 2 ≤ (ε/2)^2*n}
  have hbad : samples f n bad ≤ ENNReal.ofReal ε := by
    refine (H f hf n x (h*n) ((ε/2)^2*n) (by positivity) (by positivity)).trans_eq ?_
    congr 1
    simp only [h]; field_simp; ring
  refine ⟨toMeasurable (samples f n) bad, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hbad
  filter_upwards [samples_inj hf n] with X hX hB z hz z' hz' h1 h2 h3
  have hgood : ∀ s, pop f n x s ≤ h*n → dev f X x s ^ 2 ≤ (ε/2)^2*n := by
    by_contra hno
    exact hB (subset_toMeasurable _ _ hno)
  have near {s : ℝ} (s1 : x - min ρ₀ (δ/2) ≤ s) (s2 : s ≤ x + min ρ₀ (δ/2)) :
      |dev f X x s| ≤ ε/2*√n := by
    have hm : min ρ₀ (δ/2) ≤ δ/2 := min_le_right _ _
    refine abs_le_of_sq_le_sq ((hgood s ?_).trans_eq ?_) (by positivity)
    · have := (hc (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
      rw [Real.dist_eq] at this
      unfold pop; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this hn'.le
    · rw [mul_pow, hs]
  refine dv_le hX hz hz' ?_
  have e : (below X z'.1 : ℝ) - below X z.1 - n * ∫ t in z.1..z'.1, f t =
      dev f X x z'.1 - dev f X x z.1 := by rw [← dist_diff hf]; unfold dev; ring
  rw [e]
  have k1 := near h1 (h2.le.trans h3)
  have k2 := near (h1.trans h2.le) h3
  have := abs_sub (dev f X x z'.1) (dev f X x z.1)
  linarith

/-- The number of observations in an interval is at least half of its mean. -/
theorem many_near (hf : Density f) (a b : ℝ) (hp : 0 < (law f).real (Ico a b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (samples f n).real {X | (num a b X : ℝ) < (law f).real (Ico a b)/2 * n} ≤ ε := by
  have := hf.prob
  let a' : Fin 1 → ℝ := fun _ => a
  let b' : Fin 1 → ℝ := fun _ => b
  set p := (law f).real (Ico a b)
  have hU : {q : ℕ × (Fin 1 → ℕ) | p/2 < (q.2 0 : ℝ)/q.1 ∧ 0 < q.1} ∈
      near fun k => (law f).real (Ico (a' k) (b' k)) := by
    refine Filter.Eventually.and (p := fun q : ℕ × (Fin 1 → ℕ) => p/2 < (q.2 0 : ℝ)/q.1)
      (q := fun q => 0 < q.1) ?_ ?_
    · exact near_share _ 0 (Ioi_mem_nhds (half_lt_self hp))
    · exact (near_fst _).eventually (eventually_gt_atTop 0)
  filter_upwards [(nums_near hU).eventually (Iio_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0
  have hn : (samples f n).real {X | ¬(p/2 < (num a b X : ℝ)/n ∧ 0 < n)} < ε := hn
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hsub : {X : Fin n → ℝ | (num a b X : ℝ) < p/2*n} ⊆
      {X | ¬(p/2 < (num a b X : ℝ)/n ∧ 0 < n)} := by
    rintro X hX ⟨h1, -⟩
    rw [lt_div_iff₀ hn'] at h1
    exact lt_asymm h1 hX
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hn.le

end TameBins.FlatPiece
