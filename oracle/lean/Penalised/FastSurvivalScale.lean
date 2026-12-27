module
public import Penalised.FastSurvivalMargin
public import Penalised.FastSurvivalSaving
import Mathlib.Tactic

/-! The large-price specialization. One threshold works across the entire unit-price noise interval, all aligned cells and all admissible grid sizes. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalScale
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureSlope SurvivalMenu SurvivalGrid SurvivalMargin
open scoped Classical

variable {p t a : ℝ} {m q J : ℕ} {G : Grid m}

def budget (p : ℝ) := 500*log p
def threshold (p : ℝ) := √(budget p)

theorem positive (hp : 2 ≤ p) : 1/2 ≤ log p :=
  (by linarith [Real.log_two_gt_d9] : 1/2 ≤ log 2).trans (Real.log_le_log (by norm_num) hp)

theorem exact_threshold (hp : 2 ≤ p) : threshold p ^ 2 = budget p :=
  sq_sqrt (by unfold budget; linarith [positive hp])

theorem counts (hp : 2 ≤ p) (hq : 0 < q) (hn : q * 2^J ≤ m) (hm : (m:ℝ) ≤ p^(40:ℝ)) :
    SurvivalDyadic.Budget q J (threshold p) (budget p) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hx : (q:ℝ)*2^J ≤ p^(40:ℝ) := (by exact_mod_cast hn : (q:ℝ)*2^J ≤ m).trans hm
  have h := log_le_log (by positivity) hx
  rw [log_rpow (by linarith : 0 < p)] at h
  refine ⟨hq,?_,by unfold budget; linarith [positive hp],(exact_threshold hp).le⟩
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  have hs := mul_le_mul_of_nonneg_left (positive (p := 2) le_rfl) (Nat.cast_nonneg (α := ℝ) J)
  unfold budget
  linarith [positive hp,log_nonneg hq']

theorem cell (G : Grid m) (s : ℕ) (hp : 2 ≤ p) (hq : 0 < q) (hn : q * 2^J ≤ m)
    (hm : (m:ℝ) ≤ p^(40:ℝ)) :
    (∫ z, SurvivalCell.total (SurvivalDyadic.cell G s q J
      (show 0 ≤ threshold p from sqrt_nonneg _)) z ^ 2 ∂RefreshNormal.joint (Fin m)) ≤
      (10 * SurvivalDyadic.constant^4 * 500^7) * (q:ℝ)^2 * (log p)^7 := by
  refine (SurvivalDyadic.second G s q J (show 0 ≤ threshold p from sqrt_nonneg _)
    (counts hp hq hn hm)).trans_eq ?_
  unfold SurvivalDyadic.envelope budget
  ring

theorem small : ∀ᶠ p : ℝ in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
    t*(threshold p * √1026) ≤ 1/1000000 := by
  have h := RefreshPowers.logs (2*1000000^2*1026*500) 1 (by norm_num : (0:ℝ) < 5)
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with p h hp t ht
  norm_num at h
  have h₀ : 0 < p-1 := by linarith
  have h₁ : 0 ≤ threshold p := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ threshold p * √1026)).trans ?_
  rw [pos,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,exact_threshold hp,sq_sqrt (by norm_num : (0:ℝ) ≤ 1026),sq_sqrt h₀.le]
  unfold budget
  linarith

theorem setup : ∀ᶠ p : ℝ in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
    ∀ {m : ℕ} {G : Grid m}, Full G → aligned G (1/1024) → 2050 ≤ m*G.step →
      SurvivalMargin.Setup G t (threshold p) := by
  filter_upwards [small,eventually_ge_atTop (2:ℝ)] with p h hp t ht m G hg ha hh
  exact ⟨hg,ha,hh,(show 0 < pos (p+2) by unfold pos; positivity).trans_le ht.1,
    sqrt_nonneg _,h t ht⟩


theorem curvature (hp : 2 ≤ p) (ht : pos (p+2) ≤ t)
    (ha : 0 < a) (hr : (p+2)*a^3 ≤ 1) :
    √6/2*a^2 ≤ t*(threshold p * √a) := by
  have hp' : 0 < p+2 := by linarith
  have hm : 0 ≤ threshold p := sqrt_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ threshold p*√a))
  unfold pos
  rw [div_mul_eq_mul_div (1:ℝ),one_mul,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 6),sq_sqrt hp'.le,
    sq_sqrt ha.le,exact_threshold hp]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hr ha.le,
    mul_le_mul_of_nonneg_right (positive hp) ha.le,ha]

theorem chord (H : SurvivalMargin.Setup G t (threshold p)) :
    t*(threshold p * √(3/2)) ≤ 1/8 := by
  have hm : 0 ≤ threshold p := sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (by norm_num : (3:ℝ)/2 ≤ 1026)) hm) H.positive.le).trans
      (H.small.trans (by norm_num))

/-- A single exceptional set for all possible tested nodes and all
perturbations of the path staying off this same exceptional set. -/
theorem simultaneous :
    ∀ᶠ p : ℝ in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
    ∀ {m : ℕ} {G : Grid m}, Full G → aligned G (1/1024) → 2050 ≤ m*G.step →
      (m:ℝ) ≤ p^(40:ℝ) →
      ∃ E : Set (PressureGaussian.Vec m), MeasurableSet E ∧
        (RefreshNormal.joint (Fin m)).real E ≤ p^(-168:ℝ) ∧
        ∀ z ∉ E, SurvivalFeasible.regular (select G (t • z)) ∧
          ∀ (R : SurvivalReject.Rule G t (threshold p)), z ∉ R.keep →
            ∀ w ∉ E, (∀ y ∉ R.region, RefreshPrune.noise G z y = RefreshPrune.noise G w y) →
              PressureGrid.rate G (t • z) = PressureGrid.rate G (t • w) := by
  filter_upwards [setup,eventually_ge_atTop (2:ℝ)] with p h hp t ht m G hg ha hh hm
  have H := h t ht hg ha hh
  exact ⟨_, SurvivalConfidence.failure_meas G (threshold p),
    SurvivalConfidence.confidence G hp hm H.threshold (exact_threshold hp).ge,
    fun _ hz => ⟨margin H hz, fun R hr _ hw => stable H R hz hw hr⟩⟩

end OracleCount.Penalised.Extreme.Fast.SurvivalScale
