module
public import GridCounts.LocalGaussianSlideExtract
import Mathlib.Tactic

/-! # A uniform interval inside the distribution of a scalar score

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Trim the segment
to any subinterval of the score range, then change variables.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {A : Set ℝ}
  {m b u v : ℝ}

theorem outside_score_interval (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t)
    (ha : MeasurableSet A) (hp : (densLaw f).real A < 1) (hb : 0 < b)
    (huv : u ≤ v) (hs : Icc u v ⊆ Icc (0:ℝ) 1 ∩ Aᶜ)
    {z : ℝ → ℝ} (hc : ContinuousOn (deriv z) (Icc u v))
    (hd : ∀ t ∈ Icc u v, DifferentiableAt ℝ z t ∧ deriv z t ∈ Icc (0:ℝ) (1/b))
    {l d : ℝ} (hd0 : 0 < d) (hl : z u ≤ l) (hr : l+d ≤ z v) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t, w t ∈ Icc (0:ℝ) 1) ∧
      (∫ t, w t ∂outsideLaw (densLaw f) A) = m*d*b ∧
      ∀ H K : ℝ → ℝ, (∀ t ∈ Icc u v, H t = K (z t)) →
        (∫ t, w t * H t ∂outsideLaw (densLaw f) A) =
          m*b * ∫ a in l..l+d, K a := by
  have hz : ContinuousOn z (Icc u v) := fun t ht =>
    (hd t ht).1.continuousAt.continuousWithinAt
  obtain ⟨i,hi,hei⟩ := intermediate_value_Icc huv hz
    (show l ∈ Icc (z u) (z v) from ⟨hl,by linarith⟩)
  obtain ⟨j,hj,hej⟩ := intermediate_value_Icc hi.2 (hz.mono (Icc_subset_Icc hi.1 le_rfl))
    (show l+d ∈ Icc (z i) (z v) from ⟨by linarith,hr⟩)
  have hsub : Icc i j ⊆ Icc u v := Icc_subset_Icc hi.1 hj.2
  obtain ⟨w,hw,hwb,hwE⟩ := outside_extract hf hm hmin ha hp hb hj.1 (hsub.trans hs)
    (hc.mono hsub) (fun t ht => (hd t (hsub ht)).2)
  have hwK (H K : ℝ → ℝ) (hH : ∀ t ∈ Icc u v, H t = K (z t)) :
      (∫ t, w t * H t ∂outsideLaw (densLaw f) A) = m*b * ∫ a in l..l+d, K a := by
    have hsub' : Ioo (min i j) (max i j) ⊆ Icc u v := by
      rw [min_eq_left hj.1,max_eq_right hj.1]
      exact Ioo_subset_Icc_self.trans hsub
    rw [hwE H]
    congr 1
    calc
      _ = ∫ t in i..j, (K ∘ z) t * deriv z t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hj.1] at ht
        simp only [hH t (hsub ht),Function.comp_apply]
      _ = ∫ a in z i..z j, K a := by
        apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        · rw [uIcc_of_le hj.1]
          exact hz.mono hsub
        · exact fun t ht => (hd t (hsub' ht)).1.hasDerivAt
        · exact fun t ht => (hd t (hsub' ht)).2.1
      _ = _ := by rw [hei,hej]
  refine ⟨w,hw,hwb,?_,hwK⟩
  have he := hwK (fun _ => 1) (fun _ => 1) (by intros; rfl)
  simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at he
  rw [he]
  ring

end OracleCount.GridCone
