module
public import Penalised.FastSlopeBlockControl
import Mathlib.Tactic

/-! Errors smaller than every inverse power of the logarithmic envelope under the actual sample regime. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockRate
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight ScanSampleRate
open scoped Classical

variable {N : ℕ → ℕ} {L H U X Y : ℕ → ℝ}

def capN (n : ℕ) := (log n)^6

def Rapid (N : ℕ → ℕ) (X : ℕ → ℝ) :=
  ∀ k : ℕ, Tendsto (fun i => X i * capN (N i)^k) atTop (𝓝 0)

theorem Rapid.zero (hx : Rapid N X) : Tendsto X atTop (𝓝 0) := by simpa using hx 0

theorem Rapid.add (hx : Rapid N X) (hy : Rapid N Y) : Rapid N (fun i => X i+Y i) :=
  fun k => by simpa only [add_mul,add_zero] using (hx k).add (hy k)

theorem Rapid.const (hx : Rapid N X) (c : ℝ) : Rapid N (fun i => c*X i) :=
  fun k => by simpa only [mul_assoc,mul_zero] using (hx k).const_mul c

theorem Rapid.right (hx : Rapid N X) (c : ℝ) : Rapid N (fun i => X i*c) :=
  by simpa only [mul_comm c] using hx.const c

theorem Rapid.mul (hx : Rapid N X) (hy : Rapid N Y) : Rapid N (fun i => X i*Y i) :=
  fun k => by simpa only [mul_assoc,zero_mul] using hx.zero.mul (hy k)

theorem Rapid.shift (hx : Rapid N X) (j : ℕ) :
    Rapid N (fun i => X i * capN (N i)^j) :=
  fun k => by simpa only [mul_assoc,pow_add] using hx (j+k)

theorem Rapid.bump (hx : Rapid N X) : Rapid N (fun i => X i * capN (N i)) :=
  by simpa only [pow_one] using hx.shift 1

theorem Rapid.change (hx : Rapid N X) (he : ∀ i, X i = Y i) : Rapid N Y :=
  (funext he : X = Y) ▸ hx

variable (reg : Regime atTop N L H U)
include reg

theorem cap_top : Tendsto (fun i => capN (N i)) atTop atTop :=
  (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp reg.log_top

theorem cap_big :
    ∀ᶠ i in atTop, 1 ≤ L i ∧ L i ≤ capN (N i) ∧ L i ^ 5 ≤ capN (N i) := by
  filter_upwards [reg.level_le,reg.level.eventually (eventually_ge_atTop 1),
    reg.log_top.eventually (eventually_ge_atTop 32)] with i hl h ht
  have ht' : 0 < log (N i) := by linarith
  have hu : L i ^ 5 ≤ capN (N i) := calc
    _ ≤ (2 * log (N i))^5 := by gcongr; linarith
    _ = 32*(log (N i))^5 := by ring
    _ ≤ _ := by unfold capN; rw [pow_succ' _ 5]; gcongr
  exact ⟨h,(le_self_pow₀ h (by decide : (5:ℕ) ≠ 0)).trans hu,hu⟩

theorem rapid_h {β : ℝ} (hb : 0 < β) : Rapid N (fun i => (H i)^β) := by
  intro k
  let j := 6*k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j:ℝ)+β/3) (β/3)
    (by positivity)).comp reg.log_top
  have ht' := ht.const_mul ((2:ℝ)^(β/3))
  rw [mul_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
  · filter_upwards [reg.pos] with i hi
    unfold capN
    positivity
  filter_upwards [reg.log_h,reg.pos,reg.level_le,
    reg.level.eventually (eventually_gt_atTop 0),
    reg.log_top.eventually (eventually_gt_atTop 0)] with i hh hp hl hL hn
  simp only [Function.comp_apply,capN,← pow_mul]
  have he : (H i)^β = (L i)^(β/3)*exp (-(β/3)*log (N i)) := by
    rw [rpow_def_of_pos hp,hh,rpow_def_of_pos hL,← exp_add]
    congr 1
    ring
  rw [rpow_add hn,rpow_natCast,he]
  have h₁ := rpow_le_rpow hL.le (by linarith : L i ≤ 2*log (N i)) (by positivity : 0 ≤ β/3)
  rw [mul_rpow (by norm_num) hn.le] at h₁
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (exp_pos _).le) (by positivity)) ?_
  unfold j
  exact le_of_eq (by ring)

theorem height_rate : Rapid N H := by simpa using rapid_h reg zero_lt_one

theorem sqrt_rate : Rapid N (fun i => √(H i)) := by
  simpa only [sqrt_eq_rpow] using rapid_h reg (by norm_num : (0:ℝ) < 1/2)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockRate
