module
public import KernelSlope.UniformFifthRate
import Mathlib.Tactic

/-! # Deterministic bandwidths comparable to the fifth-root bandwidth

For oracle/notes/ratio-one-general.md, §1. The lower comparison
controls the noise in (1.1) and the scaled slope condition.
The upper comparison controls the bias.
-/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

def FifthRange (b : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c*fifthBandwidth n ≤ b n ∧ b n ≤ C*fifthBandwidth n

theorem fifth_range : FifthRange fifthBandwidth :=
  ⟨1,1,one_pos,one_pos,.of_forall fun n => by simp⟩

variable {b l : ℕ → ℝ}

theorem FifthRange.bandwidth (hb : FifthRange b) :
    Tendsto b atTop (𝓝[>] 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop := by
  obtain ⟨c,C,hc,_,hr⟩ := hb
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp fifth_bandwidth.1
  have hpos : ∀ᶠ n in atTop, 0 < b n := by
    filter_upwards [hp,hr] with n hn h
    exact (mul_pos hc (show 0 < fifthBandwidth n from hn)).trans_le h.1
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,hpos⟩
    have ht' := ht.const_mul C
    rw [mul_zero] at ht'
    exact squeeze_zero' (hpos.mono fun _ h => h.le) (hr.mono fun _ h => h.2) ht'
  · refine tendsto_atTop_mono' _ ?_ (fifth_bandwidth.2.const_mul_atTop
      (show 0 < c^3 by positivity))
    filter_upwards [hr,hp,eventually_ge_atTop 1] with n hn hu hn'
    have hu' : 0 < fifthBandwidth n := hu
    have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn')
    calc
      _ = (n:ℝ)*(c*fifthBandwidth n)^3/log (n:ℝ) := by ring
      _ ≤ _ := by gcongr; exact hn.1

theorem FifthRange.noise (hb : FifthRange b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      1 + √(log (n:ℝ)/((n:ℝ)*b n^5)) ≤ K * √(log (n:ℝ)) := by
  obtain ⟨c,_,hc,_,hr⟩ := hb
  refine ⟨1 + (√(c^5))⁻¹,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hr,ht.eventually_gt_atTop 0,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with n hn hp hlog
  change 1 ≤ log (n:ℝ) at hlog
  have h0 := zero_le_one.trans hlog
  have he : (n:ℝ)*fifthBandwidth n^5 = 1 := by
    rw [fifthBandwidth,← rpow_mul_natCast hp.le]
    nth_rw 1 [← rpow_one (n:ℝ)]
    rw [← rpow_add hp]
    norm_num
  have hf : 0 < fifthBandwidth n := rpow_pos_of_pos hp _
  have hu : c^5 ≤ (n:ℝ)*b n^5 := by
    calc
      _ = c^5 * ((n:ℝ)*fifthBandwidth n^5) := by rw [he,mul_one]
      _ = (n:ℝ)*(c*fifthBandwidth n)^5 := by ring
      _ ≤ _ := by gcongr; exact hn.1
  rw [add_mul,one_mul]
  refine add_le_add ?_ ?_
  · simpa using sqrt_le_sqrt hlog
  · refine (sqrt_le_sqrt (div_le_div_of_nonneg_left h0 (by positivity) hu)).trans_eq ?_
    rw [sqrt_div h0,div_eq_inv_mul]

theorem FifthRange.scaled (hb : FifthRange b) (hl : ∀ᶠ n in atTop, 0 ≤ l n)
    (h : Tendsto (fun n : ℕ => l n * log (n:ℝ) / (n:ℝ)^((2:ℝ)/5)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √(l n) * (b n + √(log (n:ℝ) / ((n:ℝ)*b n^3)))) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,hr⟩ := hb
  let K := max C (√(c^3))⁻¹
  have ht := (fifth_rate hl h).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hr] with n hn
    have hf : 0 ≤ fifthBandwidth n := by unfold fifthBandwidth; positivity
    have hb' := (mul_nonneg hc.le hf).trans hn.1
    positivity
  filter_upwards [hr,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn hp
  have hp' := zero_lt_one.trans hp
  have hlog := log_nonneg hp.le
  have hf : 0 < fifthBandwidth n := rpow_pos_of_pos hp' _
  rw [mul_left_comm K,mul_add K]
  refine mul_le_mul_of_nonneg_left (add_le_add (hn.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le)) ?_) (sqrt_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  rw [← div_eq_inv_mul,← sqrt_div (by positivity),div_div]
  refine sqrt_le_sqrt (div_le_div_of_nonneg_left hlog (by positivity) ?_)
  simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.1 3) hp'.le

end OracleCount.KernelSlope
