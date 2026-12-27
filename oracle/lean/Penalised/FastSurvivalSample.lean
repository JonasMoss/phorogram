module
public import Penalised.FastSurvivalLevel
public import Penalised.FastRefreshPrune
public import Penalised.FastRefreshNormal
import Mathlib.Tactic

/-! Sample the Gaussian grid from Wiener increments. At grid vertices the pruning noise is exactly the centred path, pointwise. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalSample
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGaussian PressureGrid RefreshPrune
open scoped Classical

open scoped NNReal
variable {m : ℕ} (G : Grid m)

def tick (i : ℕ) : ℝ≥0 := ⟨i*G.step,mul_nonneg (Nat.cast_nonneg _) G.pos.le⟩

def sample (W : Path) : Vec m := fun i =>
  (W (tick G (i.val+1)) - W (tick G i.val)) / √G.step

theorem sample_meas : Measurable (sample G) :=
  measurable_pi_iff.mpr fun _ => by unfold sample; fun_prop

theorem coordinate (i : Fin m) :
    HasLaw (fun W => sample G W i) (gaussianReal 0 1) wiener := by
  have h := gaussianReal_div_const (wiener_brownian.toIsPreBrownianReal.hasLaw_sub
    (tick G (i.val+1)) (tick G i.val)) (√G.step)
  have e : nnDist (tick G (i.val+1) : ℝ) (tick G i.val : ℝ) =
      (⟨(√G.step)^2,sq_nonneg _⟩ : ℝ≥0) := by
    apply NNReal.eq
    rw [coe_nnDist,Real.dist_eq]
    change |(↑(i.val+1:ℕ):ℝ)*G.step-i.val*G.step| = (√G.step)^2
    push_cast
    rw [add_mul,one_mul,add_sub_cancel_left,abs_of_pos G.pos,sq_sqrt G.pos.le]
  have hp : (⟨(√G.step)^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 :=
    ne_of_gt (show (0:ℝ) < (√G.step)^2 by rw [sq_sqrt G.pos.le]; exact G.pos)
  erw [e,div_self hp,zero_div] at h
  exact h

theorem independent :
    iIndepFun (fun (i : Fin m) W => sample G W i) wiener := by
  have hm : Monotone (fun i : Fin (m+1) => tick G i.val) := fun i j hij =>
    NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) G.pos.le)
  exact (wiener_brownian.toIsPreBrownianReal.hasIndepIncrements m _ hm).comp
    (fun _ x => x / √G.step) (by fun_prop)

theorem law : MeasurePreserving (sample G) wiener (RefreshNormal.joint (Fin m)) := by
  refine ⟨sample_meas G,?_⟩
  have e := (independent G).map_fun_eq_pi_map (fun i => (coordinate G i).aemeasurable)
  simp only [fun i => (coordinate G i).map_eq] at e
  exact e

theorem noise_step (z : Vec m) {j : ℕ} (hj : j < m) :
    RefreshPrune.noise G z ((↑(j+1:ℕ):ℝ)*G.step) - RefreshPrune.noise G z (j*G.step) = √G.step * z ⟨j,hj⟩ := by
  unfold RefreshPrune.noise
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single (⟨j,hj⟩ : Fin m)]
  · simp [mul_le_mul_iff_left₀ G.pos]
  · intro i _ hi
    have he : i.val ≠ j := fun e => hi (Fin.ext e)
    have ht : i.val + 1 ≤ j + 1 ↔ i.val + 1 ≤ j := by omega
    simp only [mul_le_mul_iff_left₀ G.pos,← Nat.cast_add_one,Nat.cast_le,ht,sub_self]
  · simp

theorem at_vertex (W : Path) {j : ℕ} (hj : j ≤ m) :
    RefreshPrune.noise G (sample G W) (j*G.step) = W (j*G.step) - W 0 := by
  induction j with
  | zero =>
    have hz (i : Fin m) : ¬ ((i.val:ℝ)+1)*G.step ≤ 0 :=
      not_le.mpr (mul_pos (by positivity) G.pos)
    simp [RefreshPrune.noise,hz]
  | succ j ih =>
    have e := noise_step G (sample G W) hj
    rw [ih (by omega),sample,mul_div_cancel₀ _ (sqrt_pos.mpr G.pos).ne'] at e
    simp only [show ∀ a, (tick G a : ℝ) = a * G.step from fun _ => rfl] at e
    linarith

end OracleCount.Penalised.Extreme.Fast.SurvivalSample
