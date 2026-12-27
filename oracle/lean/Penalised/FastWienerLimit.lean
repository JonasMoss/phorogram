module
public import Penalised.FastWienerTile
import Mathlib.Tactic

/-! An explicit finite horizon error bound from a pathwise cost lower bound. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerLimit
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile
open scoped Classical

variable {T H t y z : ℝ}

theorem weaken (h : Lower t T y) (hh : z ≤ y) : Lower t T z := by
  obtain ⟨Y,hi,hm,hb⟩ := h
  exact ⟨Y,hi,hh.trans hm,hb⟩

theorem crude (hT : 1 ≤ T) (hp : |t| ≤ 1) : Lower t T (-(T*K)) := by
  refine ⟨fun W => -reserve T W,(reserve_int T).neg,?_,fun W D hd => ?_⟩
  · rw [integral_neg]
    exact neg_le_neg (mean_le hT)
  apply (abs_le.mp _).1
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun e _ => abs_bill W e hp).trans (sum_mag W hd))

theorem many (h : Lower t T (T*y+WienerRepair.price)) (ht : 4 ≤ T) (hp : |t| ≤ 1)
    (hh : 4 ≤ H) : Lower t H (H*y - (T+4)*(K+|y|)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt H
  induction n generalizing H with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases he : H < T+4
    · refine weaken (crude (by linarith) hp) ?_
      have hk : 0 ≤ K+|y| := by linarith [WienerReserve.one,abs_nonneg y]
      linarith only [mul_le_mul_of_nonneg_right he.le hk,
        mul_le_mul_of_nonneg_left (le_abs_self y) (by linarith : 0 ≤ H)]
    push_cast at hn
    have hi := ih (H := H-T) (by linarith) (by linarith)
    have hu := divide h hi ht (by linarith) hp
    rw [add_sub_cancel] at hu
    exact weaken hu (by linarith)

theorem repeat_upper (h : Upper t H y) (hh : 0 < H) (n : ℕ) (hn : 0 < n) :
    Upper t (n*H) (n*y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · simpa [he]
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact WienerTile.join (ih (by omega)) h (by positivity) hh.le

theorem versus (h : Lower t T (T*y+WienerRepair.price)) (ht : 4 ≤ T) (hp : |t| ≤ 1)
    (hz : Upper t H z) (hH : 1 ≤ H) : H*y ≤ z := by
  by_contra! he
  have hd : 0 < H*y-z := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (max 4 ((T+4)*(K+|y|)/(H*y-z)))
  have hn₁ := (le_max_left ..).trans_lt hn
  have hn₂ := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt hn)
  have h₀ : 0 < (n:ℝ) := by linarith
  have hw := sandwich (many h ht hp (H := n*H) (by nlinarith [hH]))
    (repeat_upper hz (zero_lt_one.trans_le hH) n (Nat.cast_pos.mp h₀))
  linarith only [hw,hn₂]

theorem compare (h : Lower t T (T*y+WienerRepair.price)) (ht : 4 ≤ T) (hp : |t| ≤ 1) :
    y ≤ F pool t := by
  apply WienerPool.above
  intro H D hD
  let z := ∫ W, totalCost D t W ∂wiener
  have hz : Upper t H z := ⟨_,WienerAverage.integrable hD t,le_rfl,
    fun W => ⟨_,hD.valid W,le_rfl⟩⟩
  exact versus h ht hp hz hD.large

theorem finite (h : Lower t T z) (ht : 4 ≤ T) (hp : |t| ≤ 1) :
    z ≤ T*F pool t + WienerRepair.price := by
  have ht' : 0 < T := by linarith
  have hx := compare (t := t) (T := T) (y := (z-WienerRepair.price)/T)
    (by rw [mul_div_cancel₀ _ ht'.ne',sub_add_cancel]; exact h) ht hp
  linarith only [(div_le_iff₀ ht').mp hx]

end OracleCount.Penalised.Extreme.Fast.WienerLimit
