module
public import Penalised.FastSurvivalGrid
import Mathlib.Tactic

/-! One simultaneous Gaussian increment event over every ordered pair of vertices of the finite grid, including both endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalConfidence
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalSample RefreshNormal
open scoped Classical

open scoped NNReal
variable {m : ℕ} (G : Grid m) {M p : ℝ}

theorem wiener_bound (hM : 0 ≤ M) (a b : ℝ≥0) :
    wiener.real {W : Path | M * √|(b:ℝ) - a| < W b - W a} ≤ exp (-(M^2)/2) := by
  by_cases he : b = a
  · simp [he, (exp_pos _).le]
  have hd : 0 < |(b:ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  let D := |(b:ℝ) - a|
  let t := M / √D
  have hl : HasLaw (fun W : Path => W b - W a)
      (gaussianReal 0 (nnDist (b:ℝ) (a:ℝ))) wiener :=
    wiener_brownian.toIsPreBrownianReal.hasLaw_sub b a
  have hi : Integrable (fun W : Path => exp (t * (W b - W a))) wiener := by
    rw [← mgf_pos_iff, mgf_gaussianReal hl]
    exact exp_pos _
  have ht := div_nonneg hM (sqrt_nonneg D)
  refine (measureReal_mono (μ := wiener) ?_).trans
    ((measure_ge_le_exp_mul_mgf (M*√D) ht hi).trans ?_)
  · intro W h
    change M * √D < W b - W a at h
    exact h.le
  rw [mgf_gaussianReal hl,coe_nnDist,Real.dist_eq,← exp_add]
  apply le_of_eq
  congr 1
  change -(M / √D) * (M * √D) + (0*(M/√D) + D*(M/√D)^2/2) = _
  have hD : 0 < D := hd
  rw [zero_mul,zero_add,div_pow,sq_sqrt hD.le]
  field_simp
  ring

def point (i : Fin (m+1)) := (i.val:ℝ)*G.step

def high (M : ℝ) (ij : Fin (m+1) × Fin (m+1)) : Set (Vec m) :=
  {z | M * √|point G ij.2 - point G ij.1| <
      RefreshPrune.noise G z (point G ij.2) - RefreshPrune.noise G z (point G ij.1)}

def failure (M : ℝ) := ⋃ ij, high G M ij

theorem high_meas (M : ℝ) (ij) : MeasurableSet (high G M ij) :=
  measurableSet_lt measurable_const (by unfold RefreshPrune.noise; fun_prop)

theorem failure_meas (M : ℝ) : MeasurableSet (failure G M) :=
  MeasurableSet.iUnion (high_meas G M)

theorem high_prob (hM : 0 ≤ M) (ij) :
    (joint (Fin m)).real (high G M ij) ≤ exp (-(M^2)/2) := by
  have e : sample G ⁻¹' high G M ij =
      {W : Path | M * √|point G ij.2 - point G ij.1| < W (point G ij.2) - W (point G ij.1)} := by
    ext W
    simp only [high,mem_preimage,mem_ofPred_eq,point,at_vertex G W (Nat.le_of_lt_succ ij.1.isLt),
      at_vertex G W (Nat.le_of_lt_succ ij.2.isLt),sub_sub_sub_cancel_right]
  unfold Measure.real
  rw [← (SurvivalSample.law G).measure_preimage (high_meas G M ij).nullMeasurableSet,e]
  exact wiener_bound hM (tick G ij.1) (tick G ij.2)

theorem simultaneous (hM : 0 ≤ M) :
    (joint (Fin m)).real (failure G M) ≤ ((m:ℝ)+1)^2 * exp (-(M^2)/2) := by
  refine (measureReal_iUnion_fintype_le (high G M)).trans ?_
  simpa [sq] using Finset.sum_le_card_nsmul Finset.univ _ _ fun ij _ => high_prob G hM ij

theorem confidence (hp : 2 ≤ p) (hm : (m:ℝ) ≤ p^(40:ℝ))
    (hM : 0 ≤ M) (hu : 500*log p ≤ M^2) :
    (joint (Fin m)).real (failure G M) ≤ p^(-168:ℝ) := by
  have hp' : 0 < p := by linarith
  have h : 1 ≤ p := by linarith
  have h₁ : (m:ℝ)+1 ≤ p^(41:ℝ) := by
    rw [show (41:ℝ) = 40+1 by norm_num,rpow_add hp',rpow_one]
    nlinarith [one_le_rpow h (by norm_num : (0:ℝ) ≤ 40)]
  have h₂ : exp (-(M^2)/2) ≤ p^(-250:ℝ) := by
    rw [rpow_def_of_pos hp']
    exact exp_le_exp.mpr (by linarith)
  refine (simultaneous G hM).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2)
    h₂ (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_mul_natCast hp'.le,← rpow_add hp']
  norm_num


def vertex (x : ℝ) := ∃ i : Fin (m+1), x = point G i

variable {G} {z : Vec m} {x y D t : ℝ}

theorem vertex_of_aligned (hx : SurvivalGrid.aligned G x) (hm : x ≤ m*G.step) : vertex G x := by
  obtain ⟨i,rfl⟩ := hx
  rw [mul_le_mul_iff_left₀ G.pos,Nat.cast_le] at hm
  exact ⟨⟨i,Nat.lt_succ_of_le hm⟩,rfl⟩

theorem increment (hz : z ∉ failure G M) (hx : vertex G x) (hy : vertex G y) :
    RefreshPrune.noise G z y - RefreshPrune.noise G z x ≤ M * √|y-x| := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact le_of_not_gt fun h => hz (mem_iUnion.mpr ⟨(i,j),h⟩)

theorem local_bound (hz : z ∉ failure G M) (hx : vertex G x) (hy : vertex G y)
    (hM : 0 ≤ M) (hd : |y-x| ≤ D) :
    RefreshPrune.noise G z y - RefreshPrune.noise G z x ≤ M * √D :=
  (increment hz hx hy).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) hM)

theorem bin (hz : z ∉ failure G M) (hx : vertex G x) (hy : vertex G y)
    (hM : 0 ≤ M) (hd : |y-x| ≤ D) (ht : 0 < t) :
    |t*(RefreshPrune.noise G z y-RefreshPrune.noise G z x)| ≤ t*(M*√D) := by
  rw [abs_mul,abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,local_bound hz hx hy hM hd⟩) ht.le
  rw [abs_sub_comm] at hd
  linarith only [local_bound hz hy hx hM hd]

end OracleCount.Penalised.Extreme.Fast.SurvivalConfidence
