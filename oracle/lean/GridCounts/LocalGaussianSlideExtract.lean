module
public import GridCounts.LocalSplice
public import H1Counts.Density
import Mathlib.Tactic

/-! # Selecting a subdistribution of the outside observations

For oracle/notes/ratio-one-general.md, §4, Lemma 4. On a segment
outside the two windows, cancel the sampling density and replace
it by m b times a nonnegative function bounded by 1/b.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {A : Set ℝ}
  {m b u v : ℝ}

theorem outside_extract (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t)
    (ha : MeasurableSet A) (hp : (densLaw f).real A < 1) (hb : 0 < b)
    (huv : u ≤ v) (hs : Icc u v ⊆ Icc (0:ℝ) 1 ∩ Aᶜ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc u v))
    (hd : ∀ t ∈ Icc u v, g t ∈ Icc (0:ℝ) (1/b)) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t, w t ∈ Icc (0:ℝ) 1) ∧
      ∀ H : ℝ → ℝ, (∫ t, w t * H t ∂outsideLaw (densLaw f) A) =
        m*b * ∫ t in u..v, H t * g t := by
  let r := (densLaw f).real Aᶜ
  have hr : 0 < r := by
    unfold r
    rw [measureReal_compl ha,probReal_univ]
    exact sub_pos.mpr hp
  have hr' : r ≤ 1 := measureReal_le_one
  have hout : Ioc u v ⊆ Aᶜ := fun _ h => (hs (Ioc_subset_Icc_self h)).2
  have hsub : Ioc u v ⊆ Ioc (0:ℝ) 1 :=
    Ioc_subset_Ioc (hs (left_mem_Icc.mpr huv)).1.1 (hs (right_mem_Icc.mpr huv)).1.2
  have hf' := hf.mono (hsub.trans Ioc_subset_Icc_self)
  have hpos (t) (ht : t ∈ Ioc u v) := hm.trans_le (hmin t (Ioc_subset_Icc_self (hsub ht)))
  let z := fun t => r*(m*b)*g t / f t
  have hz : ContinuousOn z (Ioc u v) :=
    (continuousOn_const.mul (hg.mono Ioc_subset_Icc_self)).div hf' fun t ht => (hpos t ht).ne'
  let w := (Ioc u v).piecewise z (fun _ => 0)
  refine ⟨w,hz.measurable_piecewise continuousOn_const measurableSet_Ioc,?_,?_⟩
  · intro t
    by_cases ht : t ∈ Ioc u v
    · rw [show w t = z t from piecewise_eq_of_mem _ _ _ ht]
      have hv := hpos t ht
      obtain ⟨h0,h1⟩ := hd t (Ioc_subset_Icc_self ht)
      unfold z
      refine ⟨by positivity,(div_le_one hv).mpr ?_⟩
      calc
        _ ≤ 1*(m*b)*(1/b) := by gcongr
        _ = m := by field_simp
        _ ≤ _ := hmin t (Ioc_subset_Icc_self (hsub ht))
    · simp [w,ht]
  · intro H
    have he : (fun t => w t * H t) = (Ioc u v).indicator (fun t => z t * H t) := by
      funext t
      by_cases ht : t ∈ Ioc u v <;> simp [w,ht]
    have hi : (∫ t in Ioc u v, z t * H t ∂densLaw f) =
        r * (m*b * ∫ t in u..v, H t * g t) := by
      have hfm := (hf'.aemeasurable (μ := volume) measurableSet_Ioc).ennreal_ofReal
      rw [densLaw,restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub,integral_withDensity_eq_integral_toReal_smul₀ hfm
          (.of_forall fun _ => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le huv,
        ← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hv := hpos t ht
      simp only [ENNReal.toReal_ofReal hv.le,smul_eq_mul]
      unfold z
      field_simp
    rw [he,outsideLaw,integral_smul_measure,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hout,hi,ENNReal.toReal_inv,smul_eq_mul]
    exact inv_mul_cancel_left₀ hr.ne' _

end OracleCount.GridCone
