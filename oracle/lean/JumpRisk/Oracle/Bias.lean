module

public import JumpRisk.Oracle.Law

/-! # Losses of bounded densities

The loss of a bin is its bias plus its charge. The bias is at most the squared distance to any
constant. The loss of a partition is the sum over its bins. If two functions are within e of each
other, their square losses are comparable, up to a factor 1+s and an error of order e². -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f u v w : ℝ → ℝ} {M e s : ℝ} {n : ℕ} {l r : ℝ}

/-- Perturbation of a squared distance. -/
theorem sq_pert (hu : IntervalIntegrable (fun x => (w x - u x)^2) volume l r)
    (hv : IntervalIntegrable (fun x => (w x - v x)^2) volume l r) (hlr : l ≤ r) (hs : 0 < s)
    (he : ∀ x ∈ Icc l r, |u x - v x| ≤ e) :
    ∫ x in l..r, (w x - u x)^2 ≤
      (1+s) * (∫ x in l..r, (w x - v x)^2) + (1+1/s) * ((r-l)*e^2) := by
  have h1 := intervalIntegral.integral_mono_on hlr hu
    ((hv.const_mul (1+s)).add (intervalIntegrable_const (c := (1+1/s)*e^2))) fun x hx => by
    have h2 : (u x - v x)^2 ≤ e^2 := sq_le_sq' (by linarith [(abs_le.mp (he x hx)).1])
      (abs_le.mp (he x hx)).2
    have h3 : 0 ≤ 1/s * (s*(w x - v x) + (u x - v x))^2 := by positivity
    have h4 : (w x - u x)^2 = (1+s)*(w x - v x)^2 + (1+1/s)*(u x - v x)^2 -
        1/s * (s*(w x - v x) + (u x - v x))^2 := by field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+1/s)
    change (w x - u x)^2 ≤ (1+s)*(w x - v x)^2 + (1+1/s)*e^2
    linarith
  rw [intervalIntegral.integral_add (hv.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

namespace BDens
variable (h : BDens f M)
include h

theorem sq_int (c a b : ℝ) : IntervalIntegrable (fun x => (f x - c)^2) volume a b := by
  refine (intervalIntegrable_const (c := (M+|c|)^2)).mono_fun
    ((h.meas.sub_const c).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [norm_pow]
  rw [Real.norm_of_nonneg (add_nonneg h.M_nonneg (abs_nonneg c))]
  refine pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans ?_) 2
  rw [abs_of_nonneg (h.nonneg x)]
  linarith [h.le x]

theorem sq_int' (c a b : ℝ) : IntervalIntegrable (fun x => (c - f x)^2) volume a b := by
  simpa only [sub_sq_comm c] using h.sq_int c a b

/-- The squared distance to a constant. -/
theorem sq_dist (hlr : l < r) (c : ℝ) : ∫ x in l..r, (f x - c)^2 =
    bias f l r + ((prim f r - prim f l) - c*(r-l))^2/(r-l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  have h2 : IntervalIntegrable (fun x => f x ^ 2) volume l r := by simpa using h.sq_int 0 l r
  unfold bias
  rw [(int_sub_sq (h.int l r) h2 _).2, (int_sub_sq (h.int l r) h2 _).2, ← h.prim_sub]
  field_simp
  ring

theorem binLoss (X : Fin n → ℝ) (hlr : l < r) :
    binLossOf f X l r = bias f l r + massErr f X l r ^ 2 / (r - l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  rw [binLossOf, h.sq_dist hlr, sampleHeight, massErr, div_mul_cancel₀ _ h0,
    sub_sq_comm (sampleMass X l r)]

theorem bias_le (hlr : l < r) (c : ℝ) : bias f l r ≤ ∫ x in l..r, (f x - c)^2 := by
  have := sub_pos.mpr hlr
  rw [h.sq_dist hlr c]
  exact le_add_of_nonneg_right (by positivity)

theorem memLp : MemLp f 2 unitVol :=
  MemLp.of_bound h.meas.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h.nonneg x)]; exact h.le x)

theorem hist_sq (X : Fin n → ℝ) (B : Bins) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun x => (histogram X B x - f x)^2) volume l r := by
  have h1 : Integrable (fun x => (histogram X B x - f x)^2) unitVol :=
    ((histogram_memLp X B).sub h.memLp).integrable_sq
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1).mono_set
    (uIcc_sub_unit hl hlr hr)

/-- The loss of a partition is the sum of the losses of its bins. -/
theorem histLoss_eq {B : Bins} (hB : FreePartition B) (X : Fin n → ℝ) :
    histLoss f X B = lossOf f X B := by
  have hi := (h.hist_sq X B le_rfl zero_le_one le_rfl).1
  rw [histLoss, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ← hB.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hB.disjoint]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [binLossOf, intervalIntegral.integral_of_le (hB.proper e he).2.1.le,
      ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [hB.histogram_eq X he hx]; ring
  · intro e he
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact hi.mono_set (Ioc_subset_Ioc (hB.proper e he).1 (hB.proper e he).2.2)

end BDens
end OracleCount.JumpRisk
