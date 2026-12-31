module
public import GridCounts.JumpEstimate
public import GridCounts.JumpMono
import Mathlib.Tactic

/-! # Balancing the price estimate

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
Take a window of length R, truncate at R² times the natural count,
and keep bins of width at most R times the mean scale. All error
terms in the unnormalized window bound are then bounded if hR⁷ ≤ u³.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem jump_balance {R D B : ℝ} (hR : 1 ≤ R) (hD : 0 < D) :
    48*R*exp 1*(R+1)*√(R^2*R)*(1/(R^3*√R)) + 8*R/R +
      ((⌈2*R⌉₊:ℝ)^2*D)/R^2 + 2*B ≤ 96*exp 1 + 8 + 9*D + 2*B := by
  have hr := zero_lt_one.trans_le hR
  have h1 : (⌈2*R⌉₊:ℝ) ≤ 3*R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*R by positivity)
    linarith
  have h2 : (⌈2*R⌉₊:ℝ)^2*D/R^2 ≤ 9*D := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
      hD.le).trans_eq (by ring)
  refine add_le_add_left (add_le_add (add_le_add ?_ (by field_simp; exact le_rfl)) h2) _
  rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr.le]
  have hs := Real.sqrt_pos.mpr hr
  field_simp
  linarith only [hR]

theorem jump_rate_cube :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ h : ℝ,
      0 ≤ h → h*R^7 ≤ u^3 →
      (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h) - latticePsi (u^3) h) ≤ C/R := by
  obtain ⟨B,hB,hmean⟩ := line_mean
  obtain ⟨D,hD,hsec⟩ := jump_second_cells
  refine ⟨96*exp 1 + 8 + 9*D + 2*B,by positivity,?_⟩
  filter_upwards [hmean,hsec,Ioo_mem_nhdsGT one_pos] with u hm hs hu R hR h hh h₇
  have hr := zero_lt_one.trans_le hR
  have hu1 : u ≤ 1 := hu.2.le
  have hu0 : 0 < u := hu.1
  let t := (1/u)^((1:ℝ)/5)
  have ht : 1 ≤ t := one_le_rpow ((one_le_div hu0).mpr hu1) (by norm_num)
  let k := ⌈R/u⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hr hu0)
  have hlo : R ≤ (k:ℝ)*u := (div_le_iff₀ hu0).mp (Nat.le_ceil _)
  have hhi : (k:ℝ)*u ≤ 2*R := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hr hu0).le) hu0
    rw [add_mul,div_mul_cancel₀ _ hu0.ne',one_mul] at h
    exact h.le.trans (by linarith)
  have hh1 := (le_mul_of_one_le_right hh (one_le_pow₀ hR)).trans
    (h₇.trans (pow_le_one₀ hu0.le hu1))
  have hhb : h ≤ (1/(R^3*√R))^2*u^3 := by
    rw [div_pow,one_pow,mul_pow,sq_sqrt hr.le,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (by convert h₇ using 1; ring)
  have he := jump_estimate ht hR hr (sq_pos_of_pos hr) (by positivity) hu0 rfl hk hhi hh hhb hh1
    (hs (-h) (by rwa [abs_neg,abs_of_nonneg hh]) k ⌈2*R⌉₊ hk (hhi.trans (Nat.le_ceil _)))
    (fun β hβ => hm β hβ k hk)
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  by_cases hz : 0 ≤ (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h) - latticePsi (u^3) h)
  · exact (mul_le_mul_of_nonneg_right hlo hz).trans (he.trans (jump_balance hR hD))
  · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge hz)).trans (by positivity)

end OracleCount.GridCone
