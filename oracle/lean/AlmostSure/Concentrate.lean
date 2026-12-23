module

public import AlmostSure.GoodBlocks
public import AlmostSure.Hoeffding
public import AlmostSure.Sequence
public import Count.Condition
import Mathlib.Tactic

/-! # Concentration of the sum of the block values (Lemma 9)

The values are clipped at the bound R_J. In the Poisson model the clipped values are independent, so
Hoeffding's inequality applies. The transfer to the sample costs a factor of order √n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ}

theorem cube_exp_bdd {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n:ℝ)^3 * Real.exp (-(c * (n:ℝ)^(1/50:ℝ))) ≤ B := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/50:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 150 c hc).comp h1
  obtain ⟨B, hB⟩ := h2.bddAbove_range
  refine ⟨B, le_trans ?_ (hB ⟨0, rfl⟩), fun n => ?_⟩
  · simp only [Function.comp]; positivity
  · refine le_of_eq_of_le ?_ (hB ⟨n, rfl⟩)
    simp only [Function.comp]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), show (1/50*150:ℝ) = (3:ℕ) by norm_num,
      Real.rpow_natCast, neg_mul]

/-- The value y clipped at r. -/
def clip (r y : ℝ) : ℝ := max (-r) (min r y)

theorem abs_clip {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : |clip r y| ≤ r :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {r y : ℝ} (h : |y| ≤ r) : clip r y = y := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

/-- The part of Lemma 9 for clipped values on the good blocks. -/
theorem concentrate_good (h : H1Density f) {V : ℕ → ℕ → Batch → ℝ} {A : ℝ} (hA : 0 < A)
    (hm : ∀ᶠ n in atTop, ∀ J, Measurable[regionField (ends n J) (ends n (J+1))] (V n J))
    (hV : ∀ n J w, |V n J w| ≤ A * blockBound f n J) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => |∑ J ∈ goodBlocks f n, V n J (draw n X) - ∑ J ∈ goodBlocks f n,
      ∫ w, V n J w ∂poissonSample (densLaw f) n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  obtain ⟨C₀, hC₀, htr⟩ := iid_transfer (densLaw f)
  set D := ∫ x in (0:ℝ)..1, deriv f x ^ 2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨B, hB0, hB⟩ := cube_exp_bdd (c := ε^2 / (2 * (A^2 * (3*(1+D))))) (by positivity)
  refine ⟨2 * C₀ * B, ?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with n hm hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let c := ∑ J ∈ goodBlocks f n, ∫ w, V n J w ∂poissonSample (densLaw f) n
  let F : Set Batch := {w | ε * (n:ℝ)^(1/3:ℝ) ≤ |∑ J ∈ goodBlocks f n, V n J w - c|}
  have hF : MeasurableSet F := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun J _ => region_measurable (hm J)).sub_const c))
  refine ⟨(draw n ⁻¹' F)ᶜ, (measurable_draw n hF).compl, ?_, fun X hX => (not_le.mp hX).le⟩
  rw [compl_compl]
  have h1 : ∑ J ∈ goodBlocks f n, (A * blockBound f n J)^2 ≤
      A^2 * (3 * (1+D) * ((n:ℝ)^(1/3:ℝ))^2 * (n:ℝ)^(-(1/50):ℝ)) := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (good_sum h hn) (sq_nonneg A)
  have h2 := region_hoeffding (densLaw f) n (ends_mono n) hm (hV n) (goodBlocks f n) h1
    (t := ε * (n:ℝ)^(1/3:ℝ)) (by positivity)
  have h3 : -(ε * (n:ℝ)^(1/3:ℝ))^2 / (2 * (A^2 * (3 * (1+D) * ((n:ℝ)^(1/3:ℝ))^2 *
      (n:ℝ)^(-(1/50):ℝ)))) = -(ε^2 / (2 * (A^2 * (3*(1+D)))) * (n:ℝ)^(1/50:ℝ)) := by
    rw [Real.rpow_neg hn'.le]; field_simp
  rw [h3] at h2
  have h4 := (htr n hn).1 F hF
  have h5 : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩
  refine h4.trans ?_
  rw [le_div_iff₀ (by positivity)]
  set e := Real.exp (-(ε^2 / (2 * (A^2 * (3*(1+D)))) * (n:ℝ)^(1/50:ℝ)))
  calc _ ≤ C₀ * n * (2 * e) * (n:ℝ)^2 := by gcongr
    _ = 2 * C₀ * ((n:ℝ)^3 * e) := by ring
    _ ≤ _ := by gcongr; exact hB n

/-- **Lemma 9**, for any local functions of the blocks with the bound R_J. -/
theorem concentrate (h : H1Density f) {Y : ℕ → ℕ → Batch → ℝ} {C : ℝ}
    (hm : ∀ᶠ n in atTop, ∀ J < blockNum n,
      Measurable[regionField (ends n J) (ends n (J+1))] (Y n J))
    (hY : Sure f fun n X => ∀ J < blockNum n, |Y n J (draw n X)| ≤ C * blockBound f n J) :
    ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |∑ J ∈ Finset.range (blockNum n), Y n J (draw n X) - c n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  classical
  set A := |C| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hCA : C ≤ A := by linarith [le_abs_self C]
  let V (n J : ℕ) (w : Batch) : ℝ :=
    if J < blockNum n then clip (A * blockBound f n J) (Y n J w) else 0
  have hR (n J) : 0 ≤ A * blockBound f n J := mul_nonneg hA0.le (blockBound_nonneg f n J)
  have hVm : ∀ᶠ n in atTop, ∀ J, Measurable[regionField (ends n J) (ends n (J+1))] (V n J) := by
    filter_upwards [hm] with n hm J
    by_cases hJ : J < blockNum n
    · have h1 : V n J = fun w => clip (A * blockBound f n J) (Y n J w) := by
        funext w; simp only [V, ite_eq_left hJ]
      rw [h1]
      have h2 : Measurable (clip (A * blockBound f n J)) :=
        measurable_const.max (measurable_const.min measurable_id)
      exact h2.comp (hm J hJ)
    · have h1 : V n J = fun _ => 0 := by funext w; simp only [V, ite_eq_right hJ]
      rw [h1]; exact measurable_const
  have hV (n J w) : |V n J w| ≤ A * blockBound f n J := by
    simp only [V]; split_ifs
    · exact abs_clip (hR n J) _
    · rw [abs_zero]; exact hR n J
  refine ⟨fun n => ∑ J ∈ goodBlocks f n, ∫ w, V n J w ∂poissonSample (densLaw f) n,
    fun ε hε => ?_⟩
  have h1 := (bad_sum h).const_mul A
  rw [mul_zero] at h1
  refine (hY.and (concentrate_good h hA0 hVm hV (half_pos hε))).mono ?_
  filter_upwards [h1.eventually_le_const (half_pos hε)] with n h2 X ⟨h3, h4⟩
  have h5 (J) (hJ : J < blockNum n) : |Y n J (draw n X)| ≤ A * blockBound f n J :=
    (h3 J hJ).trans (mul_le_mul_of_nonneg_right hCA (blockBound_nonneg f n J))
  have hsub : goodBlocks f n ⊆ Finset.range (blockNum n) := Finset.filter_subset _ _
  have h6 : ∑ J ∈ goodBlocks f n, V n J (draw n X) = ∑ J ∈ goodBlocks f n, Y n J (draw n X) := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ' := Finset.mem_range.mp (hsub hJ)
    simp only [V, ite_eq_left hJ', clip_eq (h5 J hJ')]
  have h7 : |∑ J ∈ Finset.range (blockNum n) \ goodBlocks f n, Y n J (draw n X)| ≤
      ε/2 * (n:ℝ)^(1/3:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun J hJ =>
      h5 J (Finset.mem_range.mp (Finset.mem_sdiff.mp hJ).1)).trans ?_)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by unfold blockBound blockEnergy; ring
  rw [h6] at h4
  rw [← Finset.sum_sdiff hsub]
  rw [abs_le] at *
  constructor <;> linarith [h4.1, h4.2, h7.1, h7.2]

end OracleCount.AlmostSure
