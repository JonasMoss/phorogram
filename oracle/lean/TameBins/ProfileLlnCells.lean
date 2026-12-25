module

public import TameBins.ProfileStretch
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-!
# The law of large numbers: the number of points in a stretch

Under `gapLaw` the number of points in `(0, L]` has the Poisson law with mean `L`. So its mean,
its second moment and its generating function are known.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)

variable {L : ℝ} {n : ℕ} {w : ℕ → ℝ}

/-- The number of points in `(0, L]`. -/
def cnt (L : ℝ) (w : ℕ → ℝ) : ℕ := (points w ∩ Ioc 0 L).ncard

theorem chain_law (n : ℕ) : ∀ s T : ℝ, s ≤ T → gapLaw {w | Greedy.Chain s T n w} =
    ENNReal.ofReal (Real.exp (-(T - s)) * (T - s) ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro s T hs
    have h1 := Greedy.lintegral_chain T 0 s hs 1 measurable_one
    rw [lintegral_indicator_one (Greedy.measurableSet_chain s T 0)] at h1
    rw [h1]
    have h2 : ∀ x : Fin 0 → ℝ, (Greedy.Ord s T 0).indicator (Greedy.fresh 1 0 s T) x = 1 := fun x => by
      rw [indicator_of_mem (show x ∈ Greedy.Ord s T 0 from ⟨fun i => i.elim0, fun i => i.elim0⟩)]
      simp [Greedy.fresh]
    simp [h2, volume_pi]
  | succ n ih =>
    intro s T hs
    have hr : 0 ≤ T - s := sub_nonneg.2 hs
    have hm := Greedy.measurableSet_chain s T (n + 1)
    rw [← lintegral_indicator_one hm, Greedy.lintegral_gapLaw (measurable_one.indicator hm)]
    have h1 : ∀ x : ℝ, ∫⁻ w, {w | Greedy.Chain s T (n + 1) w}.indicator 1 (Greedy.push x w) ∂gapLaw =
        (Iic (T - s)).indicator (fun x => ENNReal.ofReal
          (Real.exp (-(T - s - x)) * (T - s - x) ^ n / n.factorial)) x := fun x => by
      by_cases hx : x ≤ T - s
      · rw [indicator_of_mem (show x ∈ Iic (T - s) from hx)]
        have h2 := ih (s + x) T (by linarith)
        rw [← lintegral_indicator_one (Greedy.measurableSet_chain _ _ _)] at h2
        rw [show T - s - x = T - (s + x) by ring, ← h2]
        refine lintegral_congr fun w => ?_
        by_cases hw : Greedy.Chain (s + x) T n w
        · rw [indicator_of_mem (show w ∈ {w | Greedy.Chain (s + x) T n w} from hw),
            indicator_of_mem (show Greedy.push x w ∈ {w | Greedy.Chain s T (n + 1) w} from
              Greedy.chain_push.2 ⟨by linarith, hw⟩)]
          rfl
        · rw [indicator_of_notMem (show w ∉ {w | Greedy.Chain (s + x) T n w} from hw),
            indicator_of_notMem (show Greedy.push x w ∉ {w | Greedy.Chain s T (n + 1) w} from
              fun h => hw (Greedy.chain_push.1 h).2)]
      · rw [indicator_of_notMem (show x ∉ Iic (T - s) from hx)]
        refine (lintegral_congr fun w => ?_).trans lintegral_zero
        exact indicator_of_notMem (fun h => hx (by linarith [(Greedy.chain_push.1 h).1])) _
    simp only [h1]
    have hg : Measurable fun x : ℝ => ENNReal.ofReal
        (Real.exp (-(T - s - x)) * (T - s - x) ^ n / n.factorial) := by fun_prop
    rw [Greedy.lintegral_expMeasure (hg.indicator measurableSet_Iic)]
    set r := T - s
    have h2 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-x)) * (Iic r).indicator (fun x => ENNReal.ofReal
          (Real.exp (-(r - x)) * (r - x) ^ n / n.factorial)) x =
        (Iic r).indicator (fun x => ENNReal.ofReal (Real.exp (-r) / n.factorial * (r - x) ^ n)) x :=
      fun x => by
        by_cases hx : x ∈ Iic r
        · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [show Real.exp (-r) = Real.exp (-x) * Real.exp (-(r - x)) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    simp only [h2]
    rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ n) r]
      simp only [sub_self, sub_zero, integral_pow]
      rw [Nat.factorial_succ]; push_cast
      field_simp
      simp
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have : 0 ≤ r - x := sub_nonneg.2 hx.2
      positivity

theorem cnt_eq (hL : 0 ≤ L) (hw : ∀ n, 0 < w n) (hc : Greedy.Chain 0 L n w) : cnt L w = n := by
  have h1 := hc.1
  have h2 := hc.2
  simp only [zero_add] at h1 h2
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Greedy.count_points hw (by simpa using hL) h2
  · refine Greedy.count_points hw ?_ h2
    have := h1 (n - 1) (by omega)
    rwa [Nat.sub_add_cancel hn] at this

theorem cnt_ae (hL : 0 ≤ L) (n : ℕ) : {w | cnt L w = n} =ᵐ[gapLaw] {w | Greedy.Chain 0 L n w} := by
  filter_upwards [Greedy.ae_good] with w hw
  refine ⟨fun h => ?_, cnt_eq hL hw.1⟩
  obtain ⟨m, hm⟩ := Gaps.exists_chain hw L
  have h' : cnt L w = n := h
  rw [cnt_eq hL hw.1 hm] at h'
  exact h' ▸ hm

/-- The number of points is almost everywhere measurable. -/
theorem aemeasurable_cnt (hL : 0 ≤ L) : AEMeasurable (cnt L) gapLaw := by
  refine NullMeasurable.aemeasurable fun A _ => ?_
  have : cnt L ⁻¹' A = ⋃ n ∈ A, {w | cnt L w = n} := by ext w; simp
  rw [this]
  exact NullMeasurableSet.biUnion A.to_countable fun n _ =>
    ((Greedy.measurableSet_chain 0 L n).nullMeasurableSet).congr (cnt_ae hL n).symm

theorem cnt_law (hL : 0 ≤ L) (k : ℕ) : gapLaw {w | cnt L w = k} =
    ENNReal.ofReal (Real.exp (-L) * L ^ k / k.factorial) := by
  rw [measure_congr (cnt_ae hL k), chain_law k 0 L hL, sub_zero]

theorem map_cnt (hL : 0 ≤ L) : gapLaw.map (cnt L) = poissonMeasure L.toNNReal := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_cnt hL) (measurableSet_singleton k),
    poissonMeasure_singleton, Real.coe_toNNReal _ hL]
  exact cnt_law hL k

/-- The generating function. -/
theorem lintegral_pow (hL : 0 ≤ L) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ w, ENNReal.ofReal (θ ^ cnt L w) ∂gapLaw = ENNReal.ofReal (Real.exp ((θ - 1) * L)) := by
  have h1 : ∫⁻ w, ENNReal.ofReal (θ ^ cnt L w) ∂gapLaw =
      ∫⁻ k, ENNReal.ofReal (θ ^ k) ∂(gapLaw.map (cnt L)) :=
    (lintegral_map' (f := fun k => ENNReal.ofReal (θ ^ k))
      (measurable_of_countable _).aemeasurable (aemeasurable_cnt hL)).symm
  have hs : HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial * θ ^ k)
      (Real.exp ((θ - 1) * L)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (θ * L)).mul_left (Real.exp (-L))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at this
    convert this using 1
    · ext k; rw [mul_pow]; ring
    · congr 1; ring
  rw [h1, map_cnt hL, lintegral_countable', ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
  refine tsum_congr fun k => ?_
  rw [poissonMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (by positivity), Real.coe_toNNReal _ hL]

theorem hasSum_moments (L : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial * k) L ∧
    HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial * (k : ℝ) ^ 2) (L ^ 2 + L) := by
  have h0 : HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial) 1 := by
    have := (NormedSpace.expSeries_div_hasSum_exp L).mul_left (Real.exp (-L))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa only [mul_div_assoc] using this
  have h1 : HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial * k) L := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    refine (by simpa using h0.mul_left L : HasSum _ L).congr_fun fun k => ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  refine ⟨h1, ?_⟩
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero]
  refine (by simpa [sq] using (h1.mul_left L).add (h0.mul_left L) :
    HasSum _ (L ^ 2 + L)).congr_fun fun k => ?_
  rw [Nat.factorial_succ]; push_cast; field_simp; ring

theorem moment (hL : 0 ≤ L) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {a : ℝ}
    (h : HasSum (fun k : ℕ => Real.exp (-L) * L ^ k / k.factorial * g k) a) :
    Integrable (fun w => g (cnt L w)) gapLaw ∧ ∫ w, g (cnt L w) ∂gapLaw = a := by
  have hm := aemeasurable_cnt hL
  have h1 : Integrable g (gapLaw.map (cnt L)) := by
    rw [map_cnt hL, integrable_poissonMeasure_iff]
    refine h.summable.congr fun k => ?_
    rw [Real.norm_of_nonneg (hg k), Real.coe_toNNReal _ hL]
  refine ⟨h1.comp_aemeasurable hm, ?_⟩
  rw [← integral_map hm h1.aestronglyMeasurable, map_cnt hL]
  refine ((hasSum_integral_poissonMeasure (by rwa [← map_cnt hL])).unique ?_)
  simpa [Real.coe_toNNReal _ hL] using h

/-- The mean and the second moment of the number of points. -/
theorem cnt_mean (hL : 0 ≤ L) :
    Integrable (fun w => (cnt L w : ℝ)) gapLaw ∧ ∫ w, (cnt L w : ℝ) ∂gapLaw = L :=
  moment hL (g := fun k => (k : ℝ)) (fun k => k.cast_nonneg) (hasSum_moments L).1

theorem cnt_sq (hL : 0 ≤ L) :
    Integrable (fun w => (cnt L w : ℝ) ^ 2) gapLaw ∧ ∫ w, (cnt L w : ℝ) ^ 2 ∂gapLaw = L ^ 2 + L :=
  moment hL (g := fun k => (k : ℝ) ^ 2) (fun k => by positivity) (hasSum_moments L).2

end TameBins.Profile.Lln
