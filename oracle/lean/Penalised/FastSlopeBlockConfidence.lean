module
public import Penalised.FastSlopeBlockSlope
import Mathlib.Tactic

/-! Simultaneous polynomial confidence for the full empirical slope event. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockConfidence
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

variable {C c : ℝ}

theorem dominates (A : ℝ) : ∀ᶠ n : ℕ in atTop, A*log n ≤ capN n := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop A)]
    with n hl ha
  change 1 ≤ log n at hl
  change A ≤ log n at ha
  exact (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl)).trans
    ((sq _).symm.trans_le (pow_le_pow_right₀ hl (by decide)))

theorem confidence (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, chance n C c (capN n) ≤ 1/(n:ℝ)^k := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (C+24)),
    dominates (2*((k:ℝ)+2)/c),dominates (8*((k:ℝ)+2)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with n hn ha hb hd
  change 1 ≤ log n at hd
  change C+24 ≤ (n:ℝ) at hn
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hm : 1 ≤ capN n := one_le_pow₀ hd
  have hpow : 1/(n:ℝ)^(k+2) = exp (-(((k:ℝ)+2)*log n)) := by
    rw [← exp_log (by positivity : 0 < (n:ℝ)^(k+2)),one_div,← exp_neg,log_pow]
    push_cast
    rfl
  have h₁ : exp (-c*(capN n/2)) ≤ 1/(n:ℝ)^(k+2) := by
    rw [hpow,exp_le_exp]
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at ha
    linarith only [ha]
  have h₂ : exp (-(1/8)*(capN n)^2) ≤ 1/(n:ℝ)^(k+2) := by
    rw [hpow,exp_le_exp]
    linarith only [hb,le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)]
  unfold chance
  calc
    _ ≤ C*(1/(n:ℝ)^(k+2)) + 3*((n+1)*(4*(1/(n:ℝ)^(k+2)))) := by gcongr
    _ ≤ _ := by
      rw [pow_add]
      field_simp
      nlinarith only [hn',mul_le_mul_of_nonneg_right hn hp.le,
        mul_le_mul_of_nonneg_left hn' hC]

theorem high (reg : Regime atTop N V H U) (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ {f : ℝ → ℝ} {μ : Measure (ScanHungarian.Input (N i))}, Coupling f C c μ →
    ∃ E : Set (ScanHungarian.Input (N i)), MeasurableSet E ∧ μ.real E ≤ 1/(N i:ℝ)^k ∧
      ∀ᵐ ω ∂μ, ω ∉ E → Good (H i) (capN (N i)) (ext f) (obs f ω) (driver ω) := by
  filter_upwards [reg.size.eventually (confidence hC hc k),reg.size.eventually (dominates (2*C)),
    reg.size.eventually (eventually_ge_atTop 2),reg.pos,reg.cube,
    (cap_top reg).eventually (eventually_ge_atTop 2),reg.level.eventually (eventually_ge_atTop 1),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one)] with i hprob hd hn hh he hz hl hu f μ hμ
  have hz' : 0 < capN (N i) := by linarith
  have h₀ : 1 ≤ (N i:ℝ)*(H i)^2 := by
    rw [← he,pow_succ,← mul_assoc] at hl
    exact hl.trans (mul_le_of_le_one_right (by positivity) hu.le)
  have h₁ : 1 ≤ (N i:ℝ)*H i := by
    rw [sq,← mul_assoc] at h₀
    exact h₀.trans (mul_le_of_le_one_right (by positivity) hu.le)
  have h₂ : 2 ≤ (N i:ℝ)*fine (H i) (capN (N i)) := by
    rw [fine,← mul_assoc]
    exact hz.trans ((le_self_pow₀ (by linarith : 1 ≤ capN (N i)) (by decide : (8:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h₀))
  have h₃ : 2 ≤ (N i:ℝ)*coarse (H i) (capN (N i)) := by
    rw [coarse,← mul_assoc]
    exact hz.trans ((le_self_pow₀ (by linarith : 1 ≤ capN (N i)) (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h₁))
  obtain ⟨E,hm,hp,ha⟩ := SlopeBlockEvent.event hμ hh hz' (by linarith only [hd])
    (by exact_mod_cast hn) h₂ h₃
  exact ⟨E,hm,hp.trans hprob,ha⟩

end OracleCount.Penalised.Extreme.Fast.SlopeBlockConfidence
