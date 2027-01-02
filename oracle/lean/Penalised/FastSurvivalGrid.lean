module
public import Penalised.FastSurvivalSample
import Mathlib.Tactic

/-! A measurable pruning test on the finite pressure grid, including explicit guards at the two ends. No restriction on the origin of the coarse cell beyond alignment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalGrid
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGaussian PressureGrid SurvivalSample SurvivalLevel SurvivalPair
open scoped Classical

variable {m : ℕ} (G : Grid m) (P : Barrier)

def pass (x : ℝ) : Set (Vec m) := {z |
  ∀ j : ℕ, j ≤ P.n →
    -(P.u + P.b*(j*P.h)) ≤ RefreshPrune.noise G z (x-j*P.h) - RefreshPrune.noise G z x ∧
    -(P.u + P.b*(j*P.h)) ≤ RefreshPrune.noise G z (x+j*P.h) - RefreshPrune.noise G z x}

def inside (x : ℝ) := P.n*P.h ≤ x ∧ x+P.n*P.h ≤ m*G.step

def retained (x : ℝ) (i : ℕ) : Set (Vec m) :=
  {z | inside G P (x+i*P.h) ∧ z ∈ pass G P (x+i*P.h)}

theorem pass_meas (x : ℝ) : MeasurableSet (pass G P x) := by
  simp only [pass,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.inter (measurableSet_le measurable_const ?_) (measurableSet_le measurable_const ?_)
  all_goals unfold RefreshPrune.noise; fun_prop

theorem retained_meas (x : ℝ) (i : ℕ) : MeasurableSet (retained G P x i) :=
  (MeasurableSet.const _).inter (pass_meas ..)

def aligned (x : ℝ) := ∃ j : ℕ, x = j*G.step

theorem aligned_add {x h : ℝ} (hx : aligned G x) (hh : aligned G h) (i : ℕ) :
    aligned G (x+i*h) := by
  obtain ⟨k,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := hh
  exact ⟨k+i*l,by push_cast; ring⟩

theorem aligned_sub {x h : ℝ} (hx : aligned G x) (hh : aligned G h) {i : ℕ} (hi : i*h ≤ x) :
    aligned G (x-i*h) := by
  obtain ⟨k,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := hh
  rw [← mul_assoc,mul_le_mul_iff_left₀ G.pos,← Nat.cast_mul,Nat.cast_le] at hi
  exact ⟨k-i*l,by rw [Nat.cast_sub hi,Nat.cast_mul]; ring⟩

theorem vertex {x : ℝ} (hx : aligned G x) (ht : x ≤ m*G.step) (W : Path) :
    RefreshPrune.noise G (sample G W) x = W x - W 0 := by
  obtain ⟨k,rfl⟩ := hx
  rw [mul_le_mul_iff_left₀ G.pos,Nat.cast_le] at ht
  exact at_vertex G W ht

theorem pass_iff {x : ℝ} (hx : aligned G x) (hh : aligned G P.h)
    (ht : inside G P x) (W : Path) :
    sample G W ∈ pass G P x ↔ W ∈ P.node x := by
  have hp := P.mesh
  have hx' : x ≤ m*G.step := (le_add_of_nonneg_right (by positivity)).trans ht.2
  have he (i : ℕ) (hi : i ≤ P.n) :
      RefreshPrune.noise G (sample G W) (x-i*P.h) = W (x-i*P.h)-W 0 ∧
      RefreshPrune.noise G (sample G W) (x+i*P.h) = W (x+i*P.h)-W 0 := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp.le
    exact ⟨vertex G (aligned_sub G hx hh (ht'.trans ht.1))
      ((sub_le_self _ (by positivity)).trans hx') W,
      vertex G (aligned_add G hx hh i) ((add_le_add le_rfl ht').trans ht.2) W⟩
  change (∀ j : ℕ, j ≤ P.n → _ ∧ _) ↔ (_ ∧ _)
  simp only [← forall_and,SurvivalEvents.left,SurvivalEvents.right,mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [(he i hi).1,(he i hi).2,vertex G hx hx',sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

theorem compare {x : ℝ} (hx : aligned G x) (hh : aligned G P.h) (i : ℕ) (W : Path)
    (hw : sample G W ∈ retained G P x i) : W ∈ atSite P x i :=
  ⟨hw.1.1,(pass_iff G P (aligned_add G hx hh i) hh hw.1 W).mp hw.2⟩

def count (x : ℝ) (N : ℕ) := SurvivalCount.number (retained G P x) N

theorem count_le {x : ℝ} (hx : aligned G x) (hh : aligned G P.h) (N : ℕ) (W : Path) :
    count G P x N (sample G W) ≤ SurvivalLevel.count P x N W := by
  unfold count SurvivalLevel.count SurvivalCount.number
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : sample G W ∈ retained G P x i
  · simp [h,compare G P hx hh i W h]
  simp only [Set.indicator_of_notMem h]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _


theorem lp (x : ℝ) (N : ℕ) :
    MemLp (count G P x N) 2 (RefreshNormal.joint (Fin m)) :=
  SurvivalCount.lp (retained_meas G P x) N

theorem second {x R F L : ℝ} {N : ℕ} (hx : aligned G x) (hh : aligned G P.h)
    (hs : Size P N R F L) :
    (∫ z, count G P x N z ^ 2 ∂RefreshNormal.joint (Fin m)) ≤ 10 * F^4 * R^2 * (1+L) := by
  have hm := SurvivalSample.law G
  have hi := (lp G P x N).integrable_sq
  have he : (∫ W, count G P x N (sample G W) ^ 2 ∂wiener) =
      ∫ z, count G P x N z ^ 2 ∂RefreshNormal.joint (Fin m) := by
    have ha : Integrable (fun z => count G P x N z ^ 2) (wiener.map (sample G)) := by
      rw [hm.map_eq]
      exact hi
    rw [← hm.map_eq,integral_map hm.measurable.aemeasurable ha.aestronglyMeasurable]
  rw [← he]
  exact (integral_mono ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi)
    (SurvivalLevel.level P hs x).1 fun W => pow_le_pow_left₀ (SurvivalCount.nonneg ..)
      (count_le G P hx hh N W) 2).trans (SurvivalLevel.level P hs x).2

end OracleCount.Penalised.Extreme.Fast.SurvivalGrid
