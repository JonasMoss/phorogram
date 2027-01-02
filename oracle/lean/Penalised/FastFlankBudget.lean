module
public import Penalised.FastFlankCovers
import Mathlib.Tactic

/-! All three large groups meet the weighted budget at exponent 1/500. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankBudget
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot FlankSite Filter Topology FlankChecks FlankCovers RigidityRates
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {T : System m n K} {M t p u C V : ℝ}
  {H : Scale G t M J} {A : Layout G T L N t M} {E : Set (Vec m)}

def exponent : ℝ := 1/500
def len (p : ℝ) := (RigidityScale.length p:ℝ)

structure Size (p M u C V : ℝ) (N K J : ℕ) : Prop where
  depth : J ≤ K
  budget : SurvivalDyadic.Budget (2^(K-J)) J M V
  cells : (N:ℝ) * (↑(2^(K-J):ℕ):ℝ) ≤ C * len p ^ 2
  coarse : (N:ℝ) ≤ len p ^ 2 * (u * p^(-exponent))
  cost : C * SurvivalPilot.cost V ≤ u
  cap : FlankTotal.cost p ≤ u

structure PilotBounds (A : Layout G T L N t M) (p : ℝ) : Prop where
  fraction : ∀ k z, ((A.cells k z).card:ℝ) ≤ (12*√(band p))^2 * Fintype.card (Fin N)
  miss : ∀ k, (joint (Axis m)).real (CombRefresh.miss T.R G (A.outside k) t) ≤ p ^ (-(1:ℝ)/60)

theorem room : ∀ᶠ p : ℝ in atTop, (12*√(band p))^2 ≤ p^(-(2*exponent)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually (eventually_ge_atTop 144)]
    with p hp h
  rw [mul_pow,sq_sqrt (show 0 ≤ band p by unfold band; positivity),band]
  refine (mul_le_mul_of_nonneg_right (show (12:ℝ)^2 ≤ p^(1/1000:ℝ) by linarith)
    (by positivity : 0 ≤ p^(-(1:ℝ)/200))).trans_eq ?_
  rw [← rpow_add hp,exponent]
  norm_num

theorem weight (ht : Tests A H) (hp : 1 ≤ p) (hs : Size p M u C V N K J)
    (hr : (12*√(band p))^2 ≤ p^(-(2*exponent))) (hb : PilotBounds A p)
    (E : Set (Vec m)) (k : Fin L) (a : Fin 3) :
    (joint (Axis m)).real (limits A p E (.inl (k,a))).miss *
      RefreshRetention.expected A.plan (.inl (k,a)) ≤ len p^2 * (u*p^(-exponent)) := by
  have hpos := zero_lt_one.trans_le hp
  have hc : Fintype.card (Fin N) * (↑(2^(K-J):ℕ):ℝ) ≤ C * len p ^ 2 := by
    rw [Fintype.card_fin]
    exact hs.cells
  fin_cases a
  · exact (mul_le_of_le_one_left (RefreshRetention.expected_nonneg ..) measureReal_le_one).trans
      ((FlankCovers.coarse A k).trans hs.coarse)
  · refine SurvivalSaving.selected _ _ _ _ _ _ _ hs.budget (FlankCovers.selected ht hs.depth k)
      hpos ?_ hc hs.cost _
    exact fun x => (hb.fraction k _).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  refine SurvivalSaving.predicted _ _ _ _ _ _ _ hs.budget (remaining ht hs.depth k) hpos ?_ hc hs.cost
  exact (hb.miss k).trans (rpow_le_rpow_of_exponent_le hp (by unfold exponent; norm_num))

end OracleCount.Penalised.Extreme.Fast.FlankBudget
