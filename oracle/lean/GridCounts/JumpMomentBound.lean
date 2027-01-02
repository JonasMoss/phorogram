module
public import GridCounts.JumpMoment
import Mathlib.Tactic

/-! # Uniform bound for the scaled stationary intensity

For oracle/notes/ratio-one-general.md §1, (J). Compare the stationary
count with a finite window of natural length between one and two.
The result bounds the two terms in (J) separately, even at negative
prices. It does not assert continuity at zero.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem jump_first_moment {u β B : ℝ} {k : ℕ}
    (hu : 0 < u) (hk : 0 < k)
    (hi : Integrable (fun p => (lineBins k u β p:ℝ)^2) lineLaw)
    (he : (∫ p, (lineBins k u β p:ℝ)^2 ∂lineLaw) ≤ B*((1/u)^((1:ℝ)/5))^2) :
    (∫ p, (lineBins k u β p:ℝ) ∂lineLaw) ≤ (B+1)*(1/u)^((1:ℝ)/5) := by
  let s := (1/u)^((1:ℝ)/5)
  have hs : 0 < s := by unfold s; positivity
  have h (p) : s*(lineBins k u β p:ℝ) ≤ (lineBins k u β p:ℝ)^2 + s^2 := by
    nlinarith [sq_nonneg ((lineBins k u β p:ℝ)-s)]
  have hm := integral_mono ((integrable_lineBins hk hu β).const_mul s)
    (hi.add (integrable_const (s^2))) h
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
    one_smul] at hm
  apply le_of_mul_le_mul_left _ hs
  exact hm.trans ((add_le_add_left he _).trans_eq (by unfold s; ring))

theorem latticePsi_bounded :
    ∃ C > (0:ℝ), ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 →
      θ^(-(4:ℝ)/15)*latticePsi θ β ≤ C := by
  obtain ⟨B,hB,hm⟩ := jump_second 2 (by norm_num)
  obtain ⟨D,hD,hc⟩ := line_mean
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  refine ⟨B+1+D,by positivity,?_⟩
  filter_upwards [hr.eventually hm,hr.eventually hc,hr.eventually (Ioo_mem_nhdsGT one_pos),
    self_mem_nhdsWithin] with θ hm hc hu hθ β hβ
  let u := θ^((1:ℝ)/3)
  change 0 < θ at hθ
  have hu' : 0 < u := hu.1
  have heq : u^3 = θ := by
    rw [show u = θ^((1:ℝ)/3) from rfl,← rpow_mul_natCast hθ.le]
    norm_num
  let k := ⌈1/u⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (one_div_pos.mpr hu')
  have hku : (k:ℝ)*u ≤ 2 := by
    have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (one_div_pos.mpr hu').le) hu'
    rw [add_mul,one_div_mul_cancel hu'.ne',one_mul] at ht
    exact ht.le.trans (by linarith [show u < 1 from hu.2])
  obtain ⟨hi,he⟩ := hm β hβ k hk hku
  have hmean := jump_first_moment hu' hk hi he
  have hstat := (abs_le.mp (hc β hβ k hk)).1
  change -(D * (1/u)^((1:ℝ)/5)) ≤
    (∫ p, (lineBins k u β p:ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β at hstat
  rw [heq] at hstat
  have hlow : 0 ≤ latticePsi θ β := measureReal_nonneg
  have hl := mul_le_mul_of_nonneg_right (Nat.le_ceil (1/u)) hlow
  have hs : θ^(-(4:ℝ)/15)*(1/u)^((1:ℝ)/5) = 1/u := by
    rw [one_div,inv_rpow hu'.le,← rpow_neg hu'.le]
    unfold u
    rw [← rpow_mul hθ.le,← rpow_add hθ,← rpow_neg hθ.le]
    norm_num
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos (one_div_pos.mpr hu') ((1:ℝ)/5))
  rw [mul_right_comm,hs]
  change 1/u*latticePsi θ β ≤ (k:ℝ)*latticePsi θ β at hl
  linarith only [hl,hstat,hmean]

end OracleCount.GridCone
