module

public import RegularSecond.Spline.Osc
public import RegularSecond.Spline.Kernel
public import RegularSecond.Noise.Couple
public import GeneralPilot.Spline
public import RegularSecond.GoalsFormula

/-! # The error of a spline and its slope

The interpolation of f has squared error at most $C/J^3$, under the L² modulus of the slope. A
spline g has $g'-f'=d-r$, with d the slope of g minus the interpolation, a function of the cell, and
$r=f'-(f')_J$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v w e : ℝ → ℝ} {A C : ℝ} {m n j J : ℕ} {c : ℕ → ℝ}

theorem Prim.sub_prim {f g v w : ℝ → ℝ} (h : Prim f v) (h' : Prim g w) (hv : MemLp v 2 unitVol)
    (hw : MemLp w 2 unitVol) : Prim (fun x => f x - g x) fun x => v x - w x := by
  intro x hx
  have hi {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) : IntervalIntegrable u volume 0 x :=
    (memLp_ii hu).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  dsimp only
  rw [h x hx, h' x hx, intervalIntegral.integral_sub (hi hv) (hi hw)]
  ring

theorem node_mem (hJ : 0 < J) (hj : j ≤ J) : (j:ℝ) / J ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast hJ)).mpr (by exact_mod_cast hj)⟩

/-- The interpolation has slope $(f')_J$. -/
theorem nodal_sl (hJ : 0 < J) (hp : Prim f v) (hv : MemLp v 2 unitVol) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : spSlope J (fun i => f (i / J)) x = av J v x := by
  have hj := (mem_tag hJ hx).1
  have h1 := prim_sub hp hv (node_mem hJ hj.le) (node_mem hJ (Nat.succ_le_of_lt hj))
  have : ((meshTag J x : ℕ):ℝ) / J ≤ ((meshTag J x).succ:ℕ) / J := by gcongr; simp
  rw [spSlope, cellSlope, av, rise, ucell_eq, h1, intervalIntegral.integral_of_le this]
  push_cast; rfl

/-- **Interpolation error.** -/
theorem nodal_err (h : Slope v A C) (hp : Prim f v) (hJ : 0 < J) :
    ∫ x, (nodal J f x - f x) ^ 2 ∂unitVol ≤ C / J ^ 3 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hv := slope_memLp h.toSlopeL2
  have hs := spSlope_memLp hJ fun i => f ((i:ℝ) / J)
  have hw : MemLp (fun x => spSlope J (fun i => f (i / J)) x - v x) 2 unitVol := hs.sub hv
  have hE : Prim (fun x => nodal J f x - f x) _ := Prim.sub_prim (spline_prim hJ _) hp hs hv
  have hI : Integrable (fun x => (nodal J f x - f x) ^ 2) unitVol := (prim_memLp hE hw).integrable_sq
  have hsq : ∫ x, (spSlope J (fun i => f (i / J)) x - v x) ^ 2 ∂unitVol ≤ C / J := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (slope_var h hJ)
    filter_upwards [unit_ae] with x hx
    rw [nodal_sl hJ hp hv hx]; ring
  rw [← sum_ucell hJ hI]
  have key : ∀ j ∈ Finset.range J, ∫ x in ucell J j, (nodal J f x - f x) ^ 2 ≤
      1 / J ^ 2 * ∫ x in ucell J j, (spSlope J (fun i => f (i / J)) x - v x) ^ 2 := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    set W := ∫ x in ucell J j, (spSlope J (fun i => f (i / J)) x - v x) ^ 2
    have hp1 (x : ℝ) (hx : x ∈ ucell J j) : (nodal J f x - f x) ^ 2 ≤ 1 / J * W := by
      obtain ⟨a1, a2⟩ := (mem_ucell J j x).mp hx
      have h1 := prim_sub hE hw (node_mem hJ hj.le) (Ioc_subset_Icc_self (ucell_subset hJ hj hx))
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
  calc _ ≤ 1 / (J:ℝ) ^ 2 * (C / J) := by gcongr
    _ = _ := by field_simp

/-- d, the slope of the spline minus the interpolation. -/
def dsl (f : ℝ → ℝ) (J : ℕ) (c : ℕ → ℝ) : ℝ → ℝ := spSlope J (diffCoef J f c)

theorem dsl_eq (hJ : 0 < J) (hp : Prim f v) (hv : MemLp v 2 unitVol) (c : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : dsl f J c x = spSlope J c x - av J v x := by
  rw [← nodal_sl hJ hp hv hx]; simp only [dsl, spSlope, cellSlope, diffCoef, Pi.sub_apply]; ring

/-- The slope of the error, $d-r$. -/
def esl (f v : ℝ → ℝ) (J : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := dsl f J c x - (v x - av J v x)

theorem esl_memLp (hJ : 0 < J) (hv : MemLp v 2 unitVol) (c : ℕ → ℝ) : MemLp (esl f v J c) 2 unitVol :=
  (spSlope_memLp hJ _).sub (hv.sub (av_memLp hJ v))

theorem err_prim (hJ : 0 < J) (hp : Prim f v) (hv : MemLp v 2 unitVol) (c : ℕ → ℝ) :
    Prim (fun x => hatSum J c x - f x) (esl f v J c) := by
  intro x hx
  rw [Prim.sub_prim (spline_prim hJ c) hp (spSlope_memLp hJ c) hv x hx]
  congr 1
  refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
  rw [uIoc_of_le hx.1] at ht
  rw [esl, dsl_eq hJ hp hv c ⟨ht.1, ht.2.trans hx.2⟩]; ring

theorem dsl_sq (hJ : 0 < J) (h : Slope v A C) (hp : Prim f v) (c : ℕ → ℝ) :
    ∫ x, dsl f J c x ^ 2 ∂unitVol ≤ 24 * J ^ 2 * (sqDist (hatSum J c) f + C / J ^ 3) := by
  have h1 := diff_sq_le (hp.continuousOn h.toSlopeL2) J c
  have h2 := nodal_err h hp hJ
  rw [ii_eq] at h1
  rw [show sqDist (nodal J f) f = ∫ x, (nodal J f x - f x) ^ 2 ∂unitVol from ii_eq _] at h1
  refine (spSlope_sq hJ (diffCoef J f c)).trans ?_
  calc _ ≤ 12 * (J:ℝ) ^ 2 * (2 * sqDist (hatSum J c) f + 2 * (C / J ^ 3)) := by gcongr; linarith
    _ = _ := by ring

theorem esl_sq (hJ : 0 < J) (h : Slope v A C) (c : ℕ → ℝ) :
    ∫ x, esl f v J c x ^ 2 ∂unitVol ≤ 2 * ∫ x, dsl f J c x ^ 2 ∂unitVol + 2 * (C / J) := by
  have hv := slope_memLp h.toSlopeL2
  have i1 : Integrable (fun x => dsl f J c x ^ 2) unitVol :=
    (spSlope_memLp hJ (diffCoef J f c)).integrable_sq
  have i2 : Integrable (fun x => (v x - av J v x) ^ 2) unitVol :=
    (hv.sub (av_memLp hJ v)).integrable_sq
  calc _ ≤ ∫ x, (2 * dsl f J c x ^ 2 + 2 * (v x - av J v x) ^ 2) ∂unitVol :=
        integral_mono (esl_memLp hJ hv c).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2))
          fun x => by dsimp only [esl]; nlinarith [sq_nonneg (dsl f J c x + (v x - av J v x))]
    _ ≤ _ := by
      rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      linarith [slope_var h hJ]

/-- The projection of f has slope error $O(J^{-1/2})$. -/
theorem proj_esl (hJ : 0 < J) (h : Slope v A C) (hp : Prim f v) :
    ∫ x, esl f v J (hatCoef J f) x ^ 2 ∂unitVol ≤ 98 * C / J := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hf := prim_memLp hp (slope_memLp h.toSlopeL2)
  have h1 := hatProj_sqDist_le hJ hf hf fun i => f ((i:ℝ) / J)
  rw [show sqDist f f = 0 by simp [sqDist], zero_add, hatProj_eq hf] at h1
  have h2 : sqDist (nodal J f) f ≤ C / J ^ 3 := (ii_eq _).trans_le (nodal_err h hp hJ)
  have h3 := dsl_sq hJ h hp (hatCoef J f)
  refine (esl_sq hJ h _).trans ?_
  have h4 : sqDist (hatSum J (hatCoef J f)) f ≤ C / J ^ 3 := h1.trans h2
  calc _ ≤ 2 * (24 * (J:ℝ) ^ 2 * (C / J ^ 3 + C / J ^ 3)) + 2 * (C / J) := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The mean squared error of the spline. -/
theorem pilot_risk (hf : UnitH1 f f') (h : Slope v A C) (hp : Prim f v) (hn : 0 < n) (hJ : 0 < J) :
    Integrable (fun X => sqDist (splinePilot J X) f) (sampleLaw f n) ∧
    ∫ X, sqDist (splinePilot J X) f ∂sampleLaw f n ≤ C / J ^ 3 + 4 * J / n := by
  have h1 := cand_risk (Noise.h1Density hf) (n := n) hn hJ
  have h2 : sqDist (nodal J f) f ≤ C / J ^ 3 := (ii_eq _).trans_le (nodal_err h hp hJ)
  have h3 := (linPilot_risk_le (Noise.h1Density hf) (hatKernel_good' hJ) hn).1
  rw [Noise.law_eq hf] at h1 h3
  exact ⟨h3, h1.trans (by linarith)⟩

/-- The coefficients of the pilot. -/
def gc (J : ℕ) (X : Fin n → ℝ) (i : ℕ) : ℝ := (∑ k, kc J i (X k)) / n

theorem pilot_eq (J : ℕ) (X : Fin n → ℝ) : splinePilot J X = hatSum J (gc J X) := by
  ext x
  simp only [splinePilot, linPilot, hatSum, gc, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hatKernel_coef, hatSum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [kc]; ring

end OracleCount.RegularSecond.Spline
