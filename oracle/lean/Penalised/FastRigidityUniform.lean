module
public import Penalised.FastRigidityRows
import Mathlib.Tactic

/-! One event controls all translated unit rows of the finite Gaussian path, without a boundary correction. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityUniform
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid SurvivalConfidence RefreshNormal RigidityRows
open scoped Classical

variable {m : ℕ} (G : Grid m) {M p : ℝ} {z : Vec m}

abbrev Triple (m : ℕ) := Fin (m+1) × Fin (m+1) × Fin (m+1)

def exceeds (M : ℝ) (i : Triple m) : Set (Vec m) :=
  let x := point G i.1
  let h := point G i.2.1
  let n := i.2.2.val
  {z | h ≤ 1 ∧ M * √(n*h) <
    |row (RefreshPrune.noise G z) (x+h) n - row (RefreshPrune.noise G z) x n|}

def exceptional (M : ℝ) := ⋃ i, exceeds G M i

theorem meas (M : ℝ) : MeasurableSet (exceptional G M) := by
  refine MeasurableSet.iUnion fun i => ?_
  simp only [exceeds,ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.const _) (measurableSet_lt measurable_const ?_)
  unfold row RefreshPrune.noise
  fun_prop

theorem single (hu : aligned G 1) (hM : 0 ≤ M) (i : Triple m) :
    (joint (Fin m)).real (exceeds G M i) ≤ 2 * exp (-(M^2)/2) := by
  let x := point G i.1
  let h := point G i.2.1
  let n := i.2.2.val
  have hh : 0 ≤ h := mul_nonneg (Nat.cast_nonneg _) G.pos.le
  by_cases hs : h ≤ 1
  · by_cases hv : 0 < n*h
    · have ha := RigidityRows.variance G hu (x := x) ⟨i.1.val,rfl⟩
        (h := h) ⟨i.2.1.val,rfl⟩ hs n
      refine le_trans (measureReal_mono ?_) (RigidityGaussian.tail _ hM hv ha)
      intro z hz
      change M * √(n*h) < |RigidityGaussian.form (coeff G x h n) z|
      rw [← RigidityRows.form G _ hh]
      exact hz.2
    have he : exceeds G M i = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have h' : M * √(n*h) <
          |row (RefreshPrune.noise G z) (x+h) n - row (RefreshPrune.noise G z) x n| := hz.2
      rcases mul_eq_zero.mp (le_antisymm (le_of_not_gt hv)
        (mul_nonneg (Nat.cast_nonneg n) hh)) with he|he
      · simp [row, Nat.cast_eq_zero.mp he] at h'
      simp [he] at h'
    rw [he,measureReal_empty]
    positivity
  rw [show exceeds G M i = ∅ from eq_empty_of_forall_notMem fun _ hz => hs hz.1,measureReal_empty]
  positivity

theorem union_bound (hu : aligned G 1) (hM : 0 ≤ M) :
    (joint (Fin m)).real (exceptional G M) ≤ ((m:ℝ)+1)^3 * (2*exp (-(M^2)/2)) := by
  refine (measureReal_iUnion_fintype_le (exceeds G M)).trans ?_
  simpa [Triple,pow_succ,mul_assoc] using Finset.sum_le_card_nsmul Finset.univ _ _
    fun i _ => single G hu hM i

theorem rare (hu : aligned G 1) (hp : 2 ≤ p) (hd : (m:ℝ) ≤ p^(40:ℝ))
    (hM : 0 ≤ M) (ht : 700*log p ≤ M^2) :
    (joint (Fin m)).real (exceptional G M) ≤ p^(-226:ℝ) := by
  have hp' : 0 < p := by linarith
  have h₁ : (m:ℝ)+1 ≤ p^(41:ℝ) := by
    rw [show (41:ℝ) = 40+1 by norm_num,rpow_add hp',rpow_one]
    nlinarith [one_le_rpow (by linarith : 1 ≤ p) (by norm_num : (0:ℝ) ≤ 40)]
  have h₂ : exp (-(M^2)/2) ≤ p^(-350:ℝ) := by
    rw [rpow_def_of_pos hp']
    exact exp_le_exp.mpr (by linarith)
  refine (union_bound G hu hM).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (mul_le_mul hp h₂ (by positivity) hp'.le) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_mul_natCast hp'.le,← mul_assoc,← rpow_add_one hp'.ne',
    ← rpow_add hp']
  norm_num

structure Good (z : Vec m) (M : ℝ) : Prop where
  unit : aligned G 1
  scale : 0 ≤ M
  rows : ∀ {x h : ℝ} {n : ℕ}, aligned G x → aligned G h → h ≤ 1 → n ≤ m →
    |row (RefreshPrune.noise G z) (x+h) n - row (RefreshPrune.noise G z) x n| ≤ M * √(n*h)

theorem good (hu : aligned G 1) (hH : 1 ≤ m*G.step) (hM : 0 ≤ M)
    (hz : z ∉ exceptional G M) : Good G z M := by
  refine ⟨hu,hM,?_⟩
  rintro x h n ⟨a,rfl⟩ ⟨b,rfl⟩ hh hn
  have hb := Nat.cast_le.mp ((mul_le_mul_iff_left₀ G.pos).mp (hh.trans hH))
  by_cases ha : a ≤ m
  · refine le_of_not_gt fun he => hz (mem_iUnion.mpr
      ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨n,by omega⟩),hh,he⟩)
  have eq {r : ℝ} (hr : m*G.step ≤ r) : RefreshPrune.noise G z r = √G.step * ∑ j, z j := by
    unfold RefreshPrune.noise
    have h (j : Fin m) : ((j.val:ℝ)+1)*G.step ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ G.pos.le) hr
      exact_mod_cast j.isLt
    simp only [h,ite_true]
  have hm : (m:ℝ) ≤ a := Nat.cast_le.mpr (by omega)
  have he : row (RefreshPrune.noise G z) (a*G.step+b*G.step) n =
      row (RefreshPrune.noise G z) (a*G.step) n := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right hm G.pos.le
    rw [eq (by linarith [mul_nonneg (Nat.cast_nonneg b) G.pos.le,Nat.cast_nonneg (α := ℝ) i]),
      eq (by linarith [Nat.cast_nonneg (α := ℝ) i])]
  rw [he,sub_self,abs_zero]
  positivity

end OracleCount.Penalised.Extreme.Fast.RigidityUniform
