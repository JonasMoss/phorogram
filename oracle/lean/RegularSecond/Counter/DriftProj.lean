module

public import RegularSecond.Counter.DriftDefs

/-! # The spline projection compared with any fixed primitive

The slope of the projection of q is controlled relative to a reference slope v
using only the distance of q from its primitive f and the bin variance of v. -/

open MeasureTheory Set Filter Real
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v q : ℝ → ℝ} {J : ℕ}

/-- Local interpolation error in terms of the variance on the knot cells. -/
theorem nodal_bound (hJ : 0 < J) (hv : MemLp v 2 unitVol) (hp : Prim f v) :
    sqDist (nodal J f) f ≤ 1 / J ^ 2 * ∫ x, dev J v x ^ 2 ∂unitVol := by
  unfold sqDist
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hs := spSlope_memLp hJ fun i => f ((i:ℝ) / J)
  have hw : MemLp (fun x => spSlope J (fun i => f (i / J)) x - v x) 2 unitVol := hs.sub hv
  have hE : Prim (fun x => nodal J f x - f x) _ := Prim.sub_prim (spline_prim hJ _) hp hs hv
  have hI : Integrable (fun x => (nodal J f x - f x) ^ 2) unitVol := (prim_memLp hE hw).integrable_sq
  have hsq : ∫ x, (spSlope J (fun i => f (i / J)) x - v x) ^ 2 ∂unitVol =
      ∫ x, dev J v x ^ 2 ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx
    rw [nodal_sl hJ hp hv hx, dev]; ring
  rw [ii_eq]
  rw [← sum_ucell hJ hI]
  have key : ∀ j ∈ Finset.range J, ∫ x in ucell J j, (nodal J f x - f x) ^ 2 ≤
      1 / J ^ 2 * ∫ x in ucell J j, (spSlope J (fun i => f (i / J)) x - v x) ^ 2 := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    set W := ∫ x in ucell J j, (spSlope J (fun i => f (i / J)) x - v x) ^ 2
    have hp1 (x : ℝ) (hx : x ∈ ucell J j) : (nodal J f x - f x) ^ 2 ≤ 1 / J * W := by
      obtain ⟨a1, a2⟩ := (mem_ucell J j x).mp hx
      have h1 := Spline.prim_sub hE hw (node_mem hJ hj.le) (Ioc_subset_Icc_self (ucell_subset hJ hj hx))
      rw [nodal_node hj, sub_self, sub_zero, intervalIntegral.integral_of_le a1.le] at h1
      have hsub : Ioc ((j:ℝ) / J) x ⊆ ucell J j := by
        rw [ucell_eq]; exact Ioc_subset_Ioc_right a2
      have hc := cell_memLp hJ hw hj
      have h2 := sq_setIntegral_le (S := Ioc ((j:ℝ) / J) x) measure_Ioc_lt_top.ne
        (hc.mono_measure (Measure.restrict_mono hsub le_rfl))
      rw [h1]
      refine h2.trans (mul_le_mul ?_ ?_ (integral_nonneg fun _ => sq_nonneg _) (by positivity))
      · rw [Real.volume_real_Ioc_of_le a1.le]
        have : ((j:ℝ) + 1) / J = j / J + 1 / J := by ring
        linarith
      · exact setIntegral_mono_set hc.integrable_sq (.of_forall fun _ => sq_nonneg _)
          (.of_forall hsub)
    calc _ ≤ ∫ x in ucell J j, 1 / J * W := setIntegral_mono_on (cell_int hJ hI hj)
          (integrableOn_const (volume_ucell_ne J j)) (measurableSet_ucell J j) hp1
      _ = _ := by rw [setIntegral_const, volume_ucell hJ, smul_eq_mul]; ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum, sum_ucell hJ hw.integrable_sq]
  rw [hsq]

theorem proj_comparison (hJ : 0 < J) (hv : MemLp v 2 unitVol) (hp : Prim f v)
    (hq : MemLp q 2 unitVol) :
    (∫ x, esl f v J (hatCoef J q) x ^ 2 ∂unitVol) ≤
      48 * J ^ 2 * sqDist q f + 98 * ∫ x, dev J v x ^ 2 ∂unitVol := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hf := prim_memLp hp hv
  have hc : ContinuousOn f (Icc 0 1) := by
    have hi := GeneralPilot.memLp_ii hv
    have := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi |>.mono_set
        (by rw [uIcc_of_le zero_le_one]))
    rw [uIcc_of_le zero_le_one] at this
    exact (continuousOn_const.add this).congr hp
  have hh := hatProj_sqDist_le hJ hq hf fun i => f ((i:ℝ) / J)
  rw [hatProj_eq hq] at hh
  let c := hatCoef J q
  have hn := nodal_bound hJ hv hp
  have hd := diff_sq_le hc J c
  rw [ii_eq] at hd
  have hsd := spSlope_sq hJ (diffCoef J f c)
  have hsl : (∫ x, dsl f J c x ^ 2 ∂unitVol) ≤
      24 * J ^ 2 * sqDist q f + 48 * ∫ x, dev J v x ^ 2 ∂unitVol := by
    apply hsd.trans
    calc
      _ ≤ 12 * (J:ℝ) ^ 2 * (2 * sqDist q f + 4 * (1 / J ^ 2 * ∫ x, dev J v x ^ 2 ∂unitVol)) := by
        gcongr
        change sqDist (hatSum J c) f ≤ sqDist q f + sqDist (nodal J f) f at hh
        linarith
      _ = _ := by field_simp; ring
  have i1 : Integrable (fun x => dsl f J c x ^ 2) unitVol :=
    (spSlope_memLp hJ (diffCoef J f c)).integrable_sq
  have i2 := (dev_memLp hJ hv).integrable_sq
  calc
    _ ≤ ∫ x, (2 * dsl f J c x ^ 2 + 2 * dev J v x ^ 2) ∂unitVol := by
      refine integral_mono (esl_memLp hJ hv c).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) ?_
      intro x
      dsimp only [esl, dev, c]
      nlinarith [sq_nonneg (dsl f J (hatCoef J q) x + (v x - av J v x))]
    _ ≤ _ := by
      rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

theorem proj_esl_le (hJ : 0 < J) (hv : MemLp v 2 unitVol) (hp : Prim f v) :
    (∫ x, esl f v J (hatCoef J f) x ^ 2 ∂unitVol) ≤ 98 * ∫ x, dev J v x ^ 2 ∂unitVol := by
  simpa [sqDist] using proj_comparison hJ hv hp (prim_memLp hp hv)

end OracleCount.RegularSecond.Counter
