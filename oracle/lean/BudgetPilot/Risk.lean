module

public import BudgetPilot.Mean
public import BudgetPilot.Rule
public import Budget.LimitBudget
public import Intrinsic.PilotBudget
public import GeneralPilot.Excess
import Mathlib.Tactic

/-! Sharp risk for one family of histogram fits to an accurate pilot. -/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BudgetPilot
open GeneralPilot Budget

variable {n J K : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {b : Bins}

def histVec (X : Fin n → ℝ) (b : Bins) : Lp ℝ 2 unitVol :=
  (histogram_memLp X b).toLp (histogram X b)

def feasible (X : Fin n → ℝ) (K : ℕ) : Set (Lp ℝ 2 unitVol) :=
  {y | ∃ b : Bins, FreePartition b ∧ b.card ≤ K ∧ histVec X b = y}

theorem dist_loss (hf : MemLp f 2 unitVol) (X : Fin n → ℝ) (b : Bins) :
    ‖histVec X b - hf.toLp f‖^2 = histLoss f X b := by
  unfold histVec
  rw [← sqrt_sqDist, Real.sq_sqrt (sqDist_nonneg _ _), histLoss_eq_sqDist]

theorem best_eq (hf : MemLp f 2 unitVol) (X : Fin n → ℝ) (hK : 0 < K) :
    Intrinsic.bestLoss (hf.toLp f) (feasible X K) = budgetLoss f X K := by
  have := budget_nonempty hK
  obtain ⟨⟨c,hc,hcK⟩⟩ := budget_nonempty hK
  have : Nonempty (feasible X K) := ⟨⟨_, c,hc,hcK,rfl⟩⟩
  unfold Intrinsic.bestLoss budgetLoss
  apply le_antisymm
  · refine le_ciInf fun C => ?_
    rw [← dist_loss hf]
    exact ciInf_le (f := fun y : feasible X K => ‖y.val - hf.toLp f‖^2)
      ⟨0, forall_mem_range.2 fun _ => sq_nonneg _⟩ ⟨_, C.val,C.2.1,C.2.2,rfl⟩
  · refine le_ciInf ?_
    rintro ⟨_,d,hd,hdK,rfl⟩
    rw [dist_loss]
    exact budgetLoss_le f X hd hdK

/-- The same lower budget J controls every excess for K ≥ J. -/
theorem Near.excess {τ : ℝ} (hb : Near g X b K τ) (hJ : 0 < J) (hJK : J ≤ K)
    (hf : MemLp f 2 unitVol) (hg : MemLp g 2 unitVol) (ht : 0 ≤ τ) :
    0 ≤ histLoss f X b - budgetLoss f X K ∧ ∀ η : ℝ, 0 < η →
      histLoss f X b - budgetLoss f X K ≤
        η * budgetLoss f X J + (4 * (1 + 1/η)) * pilotErr g f τ := by
  refine ⟨sub_nonneg.mpr (budgetLoss_le f X hb.free hb.cap), fun η hη => ?_⟩
  have hm : histVec X b ∈ feasible X K := ⟨b,hb.free,hb.cap,rfl⟩
  have hfit : ∀ y ∈ feasible X K, ‖histVec X b - hg.toLp g‖^2 ≤ ‖y - hg.toLp g‖^2 + τ := by
    rintro _ ⟨c,hc,hcK,rfl⟩
    rw [dist_loss, dist_loss]
    exact hb.fit.trans (add_le_add (budgetLoss_le g X hc hcK) le_rfl)
  have hi := (Intrinsic.constrained_excess (f := hf.toLp f) hm ht hη hfit).2
  rw [dist_loss, best_eq hf X (hJ.trans_le hJK), ← sqrt_sqDist,
    Real.sq_sqrt (sqDist_nonneg _ _)] at hi
  have hmono : budgetLoss f X K ≤ budgetLoss f X J := by
    have := budget_nonempty hJ
    exact le_ciInf fun C => budgetLoss_le f X C.2.1 (C.2.2.trans hJK)
  refine hi.trans (add_le_add (mul_le_mul_of_nonneg_left hmono hη.le) ?_)
  unfold pilotErr
  exact le_of_eq (by ring)

def cap (l : ℝ) (n : ℕ) := ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊

def excessAt (B : Rule) (f : ℝ → ℝ) (n K : ℕ) (X : Fin n → ℝ) : ℝ :=
  histLoss f X (B n K X) - budgetLoss f X K

/-- The supremum is taken inside the expectation. -/
def worst (B : Rule) (f : ℝ → ℝ) (n J : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨆ j : ℕ, excessAt B f n (J+j) X

def Sharp (B : Rule) (f : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop, Integrable (worst B f n (cap l n)) (sampleLaw f n) ∧
    ∀ K, cap l n ≤ K → Integrable (fun X => histLoss f X (B n K X)) (sampleLaw f n)) ∧
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, worst B f n (cap l n) X ∂sampleLaw f n) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, histLoss f X (B n (cap l n) X) ∂sampleLaw f n) atTop (𝓝 (budgetG f l))

theorem oracle_integrable (h : H1Density f) (hn : 0 < n) (K : ℕ) :
    Integrable (fun X => budgetLoss f X K) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  obtain ⟨D, -, hD⟩ := budgetLoss_bdd h
  refine (integrable_const D).mono' (measurable_budgetLoss h hn K).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (budgetLoss_nonneg _ _ _)]
  exact hD n hn X K

theorem Fits.sharp {p : Pilot} {B : Rule} {t : ℕ → ℝ}
    (hb : Fits p B t) (h : H1Density f) (hg : PilotRisk f p) (ht : ∀ n, 0 ≤ t n)
    (htl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * t n) atTop (𝓝 0)) {l : ℝ}
    (hl : 0 < l) : Sharp B f l := by
  have hc : ∀ᶠ n in atTop, 0 < cap l n := by
    filter_upwards [cube_tendsto.eventually_ge_atTop (1/l)] with n hn
    rw [div_le_iff₀ hl] at hn
    exact Nat.floor_pos.mpr (by rw [mul_comm]; exact hn)
  have hf : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨hei,hel⟩ := pilotErr_lim h hg htl
  have H := mean_transfer (sampleLaw f) (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) (fun _ => by positivity)
    (fun n X => budgetLoss f X (cap l n)) (fun n X => pilotErr (p n X) f (t n))
    (fun n j => excessAt B f n (cap l n + j)) (budget_tendsto h hl).1 hel (by
      filter_upwards [hc,hei,eventually_gt_atTop 0] with n hn hi hn'
      refine ⟨oracle_integrable h hn' _, hi, fun j => ?_, fun X j => ?_⟩
      · exact ((hb.countable n (cap l n + j)).measurable_comp
          (measurable_histLoss_fixed hf)).sub (measurable_budgetLoss h hn' _)
      · exact (hb.near n _ hn' (hn.trans_le (Nat.le_add_right _ j)) X).excess hn
          (Nat.le_add_right _ j) (h1_memLp h) ((hg.l2 n).memLp X) (ht n))
  refine ⟨?_, H.2.1, ?_⟩
  · filter_upwards [H.1, eventually_gt_atTop 0] with n hi hn
    refine ⟨hi.1, fun K hK => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hK
    simpa only [excessAt, Pi.add_def, sub_add_cancel] using
      (hi.2 j).add (oracle_integrable h hn (cap l n + j))
  · simpa only [excessAt, Nat.add_zero, sub_add_cancel] using H.2.2

end OracleCount.BudgetPilot
