module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
import CountClt.Levels
import CountClt.Covariance
import Mathlib.Tactic

/-! # Expected boundary charge for a window

For oracle/notes/ratio-one-general.md, §3, Corollary 3. A cell is
charged only on a bad event. The count bound on that cell need not be
independent of the event or of any other cell. Distances are in whole
units from the nearer end of the window.
-/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B C c : ℝ}

def windowCharge (E : ι → Set Ω) (K : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, (E i).indicator (K i) ω

def windowConstant (C c : ℝ) (m : ℕ) : ℝ :=
  √C * (m * ∑' r : ℕ, exp (-(c/2 * √(r:ℝ))))

theorem windowConstant_nonneg (C c : ℝ) (m : ℕ) : 0 ≤ windowConstant C c m := by
  exact mul_nonneg (sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (tsum_nonneg fun _ => (exp_pos _).le))

/-- Cauchy-Schwarz halves the exponent without requiring independence. -/
theorem cell_moment {E : Set Ω} {K : Ω → ℝ} {d : ℕ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (he : MeasurableSet E)
    (hp : μ.real E ≤ C*exp (-c*√(d:ℝ))) (hk : MemLp K 2 μ)
    (h₂ : (∫ ω, (K ω)^2 ∂μ) ≤ B^2) :
    (∫ ω, E.indicator K ω ∂μ) ≤ √C * B * exp (-(c/2 * √(d:ℝ))) := by
  have h₁ : MemLp (E.indicator fun _ => (1:ℝ)) 2 μ :=
    (memLp_const 1).indicator he.nullMeasurableSet
  have h := CLT.cauchy_schwarz h₁ hk
  have hsq : (∫ ω, (E.indicator (fun _ => (1:ℝ)) ω)^2 ∂μ) = μ.real E := by
    rw [← integral_indicator_one he]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    by_cases hw : ω ∈ E <;> simp [hw]
  have hmul : (fun ω => E.indicator (fun _ => (1:ℝ)) ω * K ω) = E.indicator K := by
    ext ω
    by_cases hw : ω ∈ E <;> simp [hw]
  rw [hsq,hmul] at h
  have hbound := Real.le_sqrt_of_sq_le (h.trans
    (mul_le_mul hp h₂ (integral_nonneg fun _ => sq_nonneg _) (by positivity)))
  rw [sqrt_mul (by positivity),sqrt_sq hB,sqrt_mul hC,← exp_half] at hbound
  convert hbound using 1
  rw [show -c*√(d:ℝ)/2 = -(c/2 * √(d:ℝ)) by ring]
  ring

/-- Group cells at the same distance before summing the tail bound. -/
theorem distance_sum {d : ι → ℕ} {m : ℕ} (hc : 0 < c)
    (hm : ∀ r, (Finset.univ.filter fun i => d i = r).card ≤ m) :
    (∑ i, exp (-(c/2 * √(d i:ℝ)))) ≤ m * ∑' r : ℕ, exp (-(c/2 * √(r:ℝ))) := by
  let w (r : ℕ) := exp (-(c/2 * √(r:ℝ)))
  have hs : Summable w := by simpa [w] using CLT.level_summable (half_pos hc) 0
  let R := Finset.univ.image d
  have hR : ∀ i ∈ Finset.univ, d i ∈ R := fun _ hi => Finset.mem_image_of_mem d hi
  change (∑ i, w (d i)) ≤ (m:ℝ) * ∑' r, w r
  rw [← Finset.sum_fiberwise_of_maps_to hR]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum R (fun _ _ => (exp_pos _).le)) (Nat.cast_nonneg m))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => d i = r), w r :=
      Finset.sum_congr rfl (fun _ hi => congrArg w (Finset.mem_filter.mp hi).2)
    _ ≤ m*w r := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm r)) (exp_pos _).le

/-- A window costs at most a constant multiple of the common cell
second-moment scale B, independently of the number of cells. -/
theorem window_moment {E : ι → Set Ω} {K : ι → Ω → ℝ} {d : ι → ℕ} {m : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hm : ∀ r, (Finset.univ.filter fun i => d i = r).card ≤ m)
    (he : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ C*exp (-c*√(d i:ℝ)))
    (hk : ∀ i, MemLp (K i) 2 μ) (h₂ : ∀ i, (∫ ω, (K i ω)^2 ∂μ) ≤ B^2) :
    Integrable (windowCharge E K) μ ∧
      (∫ ω, windowCharge E K ω ∂μ) ≤ windowConstant C c m * B := by
  have hi : ∀ i ∈ Finset.univ, Integrable ((E i).indicator (K i)) μ :=
    fun i _ => ((hk i).integrable (by norm_num)).indicator (he i)
  unfold windowCharge
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum (fun i _ => cell_moment hC hB (he i) (hp i) (hk i) (h₂ i))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (distance_sum hc hm) (by positivity)).trans_eq ?_
  unfold windowConstant
  ring

end OracleCount.GridCone
