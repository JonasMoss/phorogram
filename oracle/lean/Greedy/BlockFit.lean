import Greedy.BlockPilot
import Greedy.Odds

/-!
# A histogram computed from the sample alone

Take the spline pilot, grow greedy trees against its lines, pool the cuts, and take a histogram on the pool
that is a best fit to the pilot, up to 1/n (`fitted_uniform`). The true density enters nowhere in this
histogram, once the numbers J, s and the starts are given.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss sqDist linPilot hatKernel hatSum nodal)
open OracleCount.SharpRisk (sharpC)
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

variable {f q : ℝ → ℝ} {n : ℕ}

theorem hist_bounded {X : List ℝ} (r : Cut X) : ∀ (cs : List (Cut X)) (l : Cut X),
    Measurable (hist l cs r) ∧ ∃ C, ∀ x, |hist l cs r x| ≤ C
  | [], l => ⟨measurable_const, _, fun _ => le_rfl⟩
  | c :: cs, l => by
    obtain ⟨h1, C, h2⟩ := hist_bounded r cs c
    refine ⟨Measurable.ite measurableSet_Iic measurable_const h1, max |height l c| C, fun x => ?_⟩
    unfold hist; split
    · exact le_max_left _ _
    · exact (h2 x).trans (le_max_right _ _)

theorem hist_diff_int {X : List ℝ} (cs : List (Cut X)) (hq : ContinuousOn q (Icc 0 1)) :
    IntervalIntegrable (fun x => (hist (left X) cs (right X) x - q x)^2) volume 0 1 := by
  obtain ⟨h1, C, h2⟩ := hist_bounded (right X) cs (left X)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : AEStronglyMeasurable q (volume.restrict (Ioc 0 1)) :=
    (hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.mono' (integrable_const ((C+D)^2)) ((h1.aestronglyMeasurable.sub hm).pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h3 := hD x (Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at h3
  exact sq_le_sq' (by linarith [neg_abs_le (hist (left X) cs (right X) x), le_abs_self (q x), h2 x])
    (by linarith [le_abs_self (hist (left X) cs (right X) x), neg_abs_le (q x), h2 x])

/-- Change of the target. -/
theorem loss_change {X : List ℝ} (cs : List (Cut X)) (hq : ContinuousOn q (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) : loss f (left X) cs (right X) ≤ (1+δ)*loss q (left X) cs (right X) + (1+1/δ)*sqDist q f := by
  have h1 := hist_diff_int cs hq
  have h2 : IntervalIntegrable (fun x => (q x - f x)^2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact (hq.sub hf).pow 2
  change (∫ x in (0:ℝ)..1, (hist (left X) cs (right X) x - f x)^2) ≤
    (1+δ)*(∫ x in (0:ℝ)..1, (hist (left X) cs (right X) x - q x)^2) + (1+1/δ)*∫ x in (0:ℝ)..1, (q x - f x)^2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one (hist_diff_int cs hf) ((h1.const_mul _).add (h2.const_mul _))
    fun x _ => ?_
  have e : (1+δ)*(hist (left X) cs (right X) x - q x)^2 + (1+1/δ)*(q x - f x)^2 - (hist (left X) cs (right X) x - f x)^2 =
      (δ*(hist (left X) cs (right X) x - q x) - (q x - f x))^2/δ := by field_simp; ring
  have : 0 ≤ (δ*(hist (left X) cs (right X) x - q x) - (q x - f x))^2/δ := by positivity
  linarith

/-- cs is a partition of [0,1] with cuts in S that fits q best, up to 1/n. -/
def NearBest (q : ℝ → ℝ) (n : ℕ) {X : List ℝ} (S : Set (Cut X)) (cs : List (Cut X)) : Prop :=
  Cuts (left X) cs (right X) ∧ (∀ c ∈ cs, c ∈ S) ∧ loss q (left X) cs (right X) ≤ poolLoss q S + 1/n

/-- Such partitions exist. -/
theorem exists_near (q : ℝ → ℝ) (hn : 0 < n) {X : List ℝ} (S : Set (Cut X)) : ∃ cs, NearBest q n S cs := by
  have : Nonempty {cs : List (Cut X) // Cuts (left X) cs (right X) ∧ ∀ c ∈ cs, c ∈ S} := ⟨[], nil_cuts, by simp⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨cs, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (poolLoss q S) (by positivity : (0:ℝ) < 1/n))
  exact ⟨cs.1, cs.2.1, cs.2.2, h.le⟩

/-- A near best fit to q is nearly as good for f as the best histogram on the pool. -/
theorem near_loss {X : List ℝ} (hn : 0 < n) {S : Set (Cut X)} {cs : List (Cut X)} (hq : ContinuousOn q (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) (h : NearBest q n S cs) {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : poolLoss f S ≤ u) :
    loss f (left X) cs (right X) ≤ (1+3*δ)*u + 6/n + 3*(1+1/δ)*sqDist q f := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 ≤ u := (poolLoss_nonneg f S).trans hu
  obtain ⟨ds, d1, d2, d3⟩ := exists_near f hn S
  have h0 := GeneralPilot.sqDist_nonneg q f
  have hsym : sqDist f q = sqDist q f := by
    unfold sqDist; exact intervalIntegral.integral_congr fun x _ => sub_sq_comm _ _
  have h1 := loss_change cs hq hf hδ
  have h2 := loss_change ds hf hq hδ
  rw [hsym] at h2
  have h3 := h.2.2.trans (add_le_add_left (poolLoss_le d1 d2) _)
  set e := sqDist q f
  have hi : (0:ℝ) < 1/n := by positivity
  have hd : 0 ≤ (1+1/δ)*e := by positivity
  set k := (1+1/δ)*e with hk
  set i : ℝ := 1/n with hi'
  have h4 : loss q (left X) cs (right X) ≤ (1+δ)*(u+i) + k + i := by
    have := mul_le_mul_of_nonneg_left (d3.trans (add_le_add_left hu _)) (by linarith : 0 ≤ 1+δ)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1+δ)
  have h6 : (1+δ)*((1+δ)*(u+i)+k+i) ≤ (1+3*δ)*u + 6*i + 2*k := by
    have a1 : δ*δ ≤ δ*1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
    have a2 := mul_le_mul_of_nonneg_right a1 hu0
    have a3 := mul_le_mul_of_nonneg_right a1 hi.le
    have a4 := mul_le_mul_of_nonneg_right hδ1 hi.le
    have a5 := mul_le_mul_of_nonneg_right hδ1 hd
    nlinarith
  have e1 : (6:ℝ)/n = 6*i := by rw [hi']; ring
  have e2 : 3*(1+1/δ)*e = 3*k := by rw [hk]; ring
  rw [e1, e2]; linarith

end GreedyBlock
