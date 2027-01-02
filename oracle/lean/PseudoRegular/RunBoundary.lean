module

public import PseudoRegular.RunCeiling
public import PseudoRegular.RunScale
import Mathlib.Tactic

/-! Vanishing risk per unit length when either the slope or the noise vanishes. -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem runRisk_boundary {s a b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (h : a*b = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧ ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      runRisk s a b δ m ≤ ε * (m*δ) := by
  let L := 2*(s+b+1)/ε
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min 1 (ε/(a^2+1)),L,by positivity,hL,?_⟩
  intro δ m hd hd' hm
  have hm' : 0 < m := by
    exact_mod_cast (pos_of_mul_pos_left (hL.trans_le hm) hd.le : (0:ℝ) < m)
  have hprice : 2*(s+b+1) ≤ (m*δ)*ε := (div_le_iff₀ hε).mp hm
  rcases mul_eq_zero.mp h with rfl | rfl
  · refine (runRisk_one s 0 b δ hm').trans ?_
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,zero_add]
    linarith
  · have hd1 := hd'.trans (min_le_left _ _)
    have hd2 := (le_div_iff₀ (by positivity : 0 < a^2+1)).mp (hd'.trans (min_le_right _ _))
    have hsmall : a^2*δ^2 ≤ ε := by
      linarith only [hd2,hd,mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hd.le hd1) (sq_nonneg a)]
    refine (runRisk_regular s a 0 δ hm').trans ?_
    linarith only [hprice,hs,mul_le_mul_of_nonneg_right hsmall (hL.trans_le hm).le]

end OracleCount.PseudoRegular
