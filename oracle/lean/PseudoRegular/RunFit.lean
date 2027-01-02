module

public import PseudoRegular.Measurable
public import BudgetPilot.Risk
import Mathlib.Tactic

/-! One measurable family fits the same pilot under all positive run caps. -/
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot
open BudgetPilot (Rule Pilot histVec dist_loss)

variable {n J K : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {b : Bins}

structure Fits (p : Pilot) (B : Rule) (τ : ℕ → ℝ) : Prop where
  countable : ∀ n K, CountableRule (B n K)
  near : ∀ n K, 0 < K → ∀ X, Near (p n X) X (B n K X) K (τ n)

theorem exists_fits {p : Pilot} {τ : ℕ → ℝ} (hg : ∀ n, L2Pilot (p n))
    (hc : ∀ n X, Continuous (p n X)) (ht : ∀ n, 0 < τ n) :
    ∃ B : Rule, Fits p B τ := by
  choose B hB hf using fun n K => exists_fit (show 0 < max 1 K by omega)
    (hg n).meas (hc n) (ht n)
  refine ⟨B,hB,fun n K hk X => ?_⟩
  simpa only [max_eq_right (show 1 ≤ K from hk)] using hf n K X

def runSet (X : Fin n → ℝ) (K : ℕ) : Set (Lp ℝ 2 unitVol) :=
  {y | ∃ b : Bins, FreePartition b ∧ runs b ≤ K ∧ histVec X b = y}

theorem run_best_eq (hf : MemLp f 2 unitVol) (X : Fin n → ℝ) (hK : 0 < K) :
    Intrinsic.bestLoss (hf.toLp f) (runSet X K) = runLoss f X K := by
  have := feasible hK
  obtain ⟨⟨c,hc,hcK⟩⟩ := feasible hK
  have : Nonempty (runSet X K) := ⟨⟨_, c,hc,hcK,rfl⟩⟩
  unfold Intrinsic.bestLoss runLoss
  apply le_antisymm
  · refine le_ciInf fun C => ?_
    rw [← dist_loss hf]
    exact ciInf_le (f := fun y : runSet X K => ‖y.val - hf.toLp f‖^2)
      ⟨0, forall_mem_range.2 fun _ => sq_nonneg _⟩ ⟨_, C.val,C.2.1,C.2.2,rfl⟩
  · refine le_ciInf ?_
    rintro ⟨_,d,hd,hdK,rfl⟩
    rw [dist_loss]
    exact runLoss_le f X hd hdK

/-- The same lower budget J controls every excess for K ≥ J. -/
theorem Near.excess {τ : ℝ} (hb : Near g X b K τ) (hJ : 0 < J) (hJK : J ≤ K)
    (hf : MemLp f 2 unitVol) (hg : MemLp g 2 unitVol) (ht : 0 ≤ τ) :
    0 ≤ histLoss f X b - runLoss f X K ∧ ∀ η : ℝ, 0 < η →
      histLoss f X b - runLoss f X K ≤
        η * runLoss f X J + (4 * (1 + 1/η)) * pilotErr g f τ := by
  refine ⟨sub_nonneg.mpr (runLoss_le f X hb.free hb.cap), fun η hη => ?_⟩
  have hm : histVec X b ∈ runSet X K := ⟨b,hb.free,hb.cap,rfl⟩
  have hfit : ∀ y ∈ runSet X K, ‖histVec X b - hg.toLp g‖^2 ≤ ‖y - hg.toLp g‖^2 + τ := by
    rintro _ ⟨c,hc,hcK,rfl⟩
    rw [dist_loss, dist_loss]
    exact hb.fit.trans (add_le_add (runLoss_le g X hc hcK) le_rfl)
  have hi := (Intrinsic.constrained_excess (f := hf.toLp f) hm ht hη hfit).2
  rw [dist_loss, run_best_eq hf X (hJ.trans_le hJK), ← sqrt_sqDist,
    Real.sq_sqrt (sqDist_nonneg _ _)] at hi
  have hmono : runLoss f X K ≤ runLoss f X J := by
    have := feasible hJ
    exact le_ciInf fun C => runLoss_le f X C.2.1 (C.2.2.trans hJK)
  refine hi.trans (add_le_add (mul_le_mul_of_nonneg_left hmono hη.le) ?_)
  unfold pilotErr
  exact le_of_eq (by ring)


def runExcess (B : Rule) (f : ℝ → ℝ) (n K : ℕ) (X : Fin n → ℝ) : ℝ :=
  histLoss f X (B n K X) - runLoss f X K

/-- The supremum is taken inside the expectation. -/
def worstExcess (B : Rule) (f : ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨆ j : ℕ, runExcess B f n (1+j) X


end OracleCount.PseudoRegular
