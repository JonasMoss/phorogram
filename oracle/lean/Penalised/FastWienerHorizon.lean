module
public import Penalised.FastWienerContinuum
import Mathlib.Tactic

/-! Upper semicontinuity of the continuous-cut infimum and pressure bounds on every real horizon. See oracle/notes/response-profile.md, Tilted Brownian blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerHorizon
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple WienerCost WienerClock WienerEdge WienerReserve WienerPool WienerTile
open scoped Classical

variable {T t ε : ℝ} {D : Bins}

theorem fill (hT : 1 ≤ T) : ∃ D, Fits 0 T D := by
  obtain ⟨n,hn⟩ := exists_nat_gt T
  induction n generalizing T with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases h : T ≤ 3
    · exact WienerCut.fill (by rw [sub_zero];exact ⟨hT,h⟩)
    push_cast at hn
    obtain ⟨A,hA⟩ := ih (T := T-1) (by linarith) (by linarith)
    obtain ⟨B,hB⟩ := WienerCut.fill (l := T-1) (r := T) (by constructor <;> linarith)
    exact ⟨_,WienerMap.append hA hB (by linarith) (by linarith)⟩

theorem continuous (t : ℝ) (D : Bins) : Continuous (fun W => sumCost W t D) := by
  refine continuous_finsetSum _ fun e _ => ?_
  have hi : Continuous (fun W : Path => ∫ x in e.1..e.2, W x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (W : Path) x => W x) (by exact continuous_eval) _ _
  unfold bill xterm Local.cross Local.noise
  fun_prop

def costs (T t : ℝ) (W : Path) := {z | ∃ D, Fits 0 T D ∧ sumCost W t D = z}
def value (T t : ℝ) (W : Path) := sInf (costs T t W)

theorem nonempty (hT : 1 ≤ T) (t : ℝ) (W : Path) : (costs T t W).Nonempty := by
  obtain ⟨D,hD⟩ := fill hT
  exact ⟨_,D,hD,rfl⟩

theorem estimate (ht : |t| ≤ 1) (h : Fits 0 T D) (W : Path) :
    |sumCost W t D| ≤ reserve T W :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun e _ => abs_bill W e ht).trans (sum_mag W h))

theorem lower (ht : |t| ≤ 1) (T : ℝ) (W : Path) :
    -reserve T W ∈ lowerBounds (costs T t W) := by
  rintro _ ⟨D,hD,rfl⟩
  exact (abs_le.mp (estimate ht hD W)).1

theorem below (ht : |t| ≤ 1) (h : Fits 0 T D) (W : Path) :
    value T t W ≤ sumCost W t D :=
  csInf_le ⟨_,lower ht T W⟩ ⟨D,h,rfl⟩

theorem usc (hT : 1 ≤ T) (ht : |t| ≤ 1) : UpperSemicontinuous (value T t) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro z
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro W hw
  obtain ⟨_,⟨D,hD,rfl⟩,hh⟩ := exists_lt_of_csInf_lt (nonempty hT t W) hw
  exact ⟨{V | sumCost V t D < z},fun V h => (below ht hD V).trans_lt h,
    isOpen_lt (continuous t D) continuous_const,hh⟩

theorem integrable (hT : 1 ≤ T) (ht : |t| ≤ 1) : Integrable (value T t) wiener := by
  obtain ⟨D,hD⟩ := fill hT
  refine (reserve_int T).mono' (usc hT ht).measurable.aestronglyMeasurable ?_
  filter_upwards with W
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_csInf (nonempty hT t W) (lower ht T W),
    (below ht hD W).trans (abs_le.mp (estimate ht hD W)).2⟩

theorem both (hT : 4 ≤ T) (ht : |t| ≤ 1) (he : 0 < ε) :
    Lower t T (T*(F pool t-ε)) ∧ Upper t T (T*(F pool t+ε) + WienerRepair.price) := by
  have h : 1 ≤ T := by linarith
  have hi := integrable h ht
  let x := ∫ W, value T t W ∂wiener
  have hl : Lower t T x := ⟨_,hi,le_rfl,fun W _ hD => below ht hD W⟩
  have hu : Upper t T (x+T*ε) := by
    refine ⟨fun W => value T t W + T*ε,hi.add (integrable_const _),?_,fun W => ?_⟩
    · rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    obtain ⟨_,⟨D,hD,rfl⟩,hd⟩ := exists_lt_of_csInf_lt (nonempty h t W)
      (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le h) he))
    exact ⟨D,hD,hd.le⟩
  refine ⟨WienerLimit.weaken hl (by linarith only [WienerContinuum.bound ht h hu]),?_⟩
  obtain ⟨Y,hY,hy,hy'⟩ := hu
  exact ⟨Y,hY,by linarith only [hy,WienerLimit.finite hl hT ht],hy'⟩

end OracleCount.Penalised.Extreme.Fast.WienerHorizon
