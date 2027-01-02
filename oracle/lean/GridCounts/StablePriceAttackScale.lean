module
public import GridCounts.StablePriceAttackWindow
import Mathlib.Tactic

/-! # Choosing a slide step at the full window tolerance

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use width 1/t and step about t⁻³. Write X for a dyadic approximation
to the eleventh root of t. Then X¹⁰ steps fit into an interval shorter
than the microscopic bin scale.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {X t u g h L K δ ε : ℝ}

theorem price_attack_scale (hX : 2 ≤ X) (hx : X^11 ≤ t) (ht : t ≤ 2048*X^11)
    (hu : u*t^5 = 1) (hδ : 0 < δ) (hsmall : 2*2048^2*δ ≤ 1)
    (he : 0 < ε) (hε : ε ≤ 1) (h₀ : 2 ≤ ε*X) (hK : 0 < K) (h₁ : 6144*K ≤ ε*X)
    (hg : g = (⌈t^2⌉₊:ℝ)*u) (hh : h = X^9*g) (hl : L = X*h) :
    0 < g ∧ 12*h ≤ 1/t ∧ L ≤ 1/t ∧ L ≤ ε/t^2 ∧ 32*(δ*u) < (1/t)^2*g ∧
      L*X^18 ≤ 1 ∧ 2*2048^2*(δ*u) ≤ (1/t)^3 ∧
      K*(δ*u)*√(1/t)/(1/t)^4 + K*X/(X^9*√L) + K*X/(X^9*√L) ≤ ε*√t := by
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hxt : X ≤ t := (le_self_pow₀ hX₁ (by decide : 11 ≠ 0)).trans hx
  have ht₁ := hX₁.trans hxt
  have ht₀ := hX₀.trans_le hxt
  have hu' : 0 < u := pos_of_mul_pos_left (hu.symm ▸ zero_lt_one : 0 < u*t^5) (by positivity)
  have heq := (eq_div_iff (by positivity : t^5 ≠ 0)).mpr hu
  have hg₁ : 1/t^3 ≤ g := by
    rw [hg,heq,show 1/t^3=t^2*(1/t^5) by field_simp]
    gcongr
    exact Nat.le_ceil _
  have hg₂ : g ≤ 2/t^3 := by
    have hc : (⌈t^2⌉₊:ℝ) ≤ 2*t^2 := by
      linarith only [Nat.ceil_lt_add_one (sq_nonneg t),one_le_pow₀ (n:=2) ht₁]
    rw [hg,heq,show 2/t^3=2*t^2*(1/t^5) by field_simp]
    gcongr
  have hg₀ := (by positivity : 0 < 1/t^3).trans_le hg₁
  have hl' : L = X^10*g := by rw [hl,hh]; ring
  have hLe : L ≤ ε/t^2 := by
    rw [hl']
    refine (mul_le_mul_of_nonneg_left hg₂ (by positivity)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hx he.le,
      mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ X^10)]
  have hD : L ≤ 1/t :=
    hLe.trans (div_le_div₀ zero_le_one hε ht₀ (le_self_pow₀ ht₁ (by decide)))
  have h₁₂ : 12*h ≤ 1/t := by
    rw [hh]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg₂
      (by positivity)) (by norm_num : (0:ℝ) ≤ 12)).trans ?_
    have hxx : 24 ≤ X^13 := by
      exact le_trans (by norm_num : (24:ℝ) ≤ 2^13) (by gcongr)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hxx (by positivity : 0 ≤ X^9),
      pow_le_pow_left₀ (by positivity) hx 2]
  refine ⟨hg₀,h₁₂,hD,hLe,?_,?_,?_,?_⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hg₁ (sq_nonneg _))
    rw [heq]
    field_simp
    linarith only [hsmall]
  · rw [hl']
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₂
      (by positivity)) (by positivity)).trans ?_
    have hx₅ : 2 ≤ X^5 := hX.trans (le_self_pow₀ hX₁ (by decide))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hx₅ (by positivity : 0 ≤ X^28),
      pow_le_pow_left₀ (by positivity) hx 3]
  · rw [heq]
    field_simp
    exact hsmall.trans (one_le_pow₀ ht₁)
  have h₂ : K*(δ*u)*√(1/t)/(1/t)^4 ≤ ε*√t/3 := by
    rw [heq,sqrt_div (by norm_num),sqrt_one]
    have ht' := Real.sqrt_pos.mpr ht₀
    have hδ' : δ ≤ 1 := by linarith only [hsmall]
    field_simp
    rw [Real.sq_sqrt ht₀.le]
    linarith only [h₁,mul_le_mul_of_nonneg_left (hxt.trans (le_self_pow₀ ht₁
      (by decide : 2 ≠ 0))) he.le,mul_le_mul_of_nonneg_left hδ' hK.le,hK]
  have hs : X^5/(t*√t) ≤ √L := by
    apply Real.le_sqrt_of_sq_le
    rw [hl',div_pow,mul_pow,sq_sqrt ht₀.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hg₁ (pow_nonneg hX₀.le 10))
    field_simp
  have h₃ : K*X/(X^9*√L) ≤ ε*√t/3 := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs (pow_nonneg hX₀.le 9))) ?_
    have ht' := Real.sqrt_pos.mpr ht₀
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht hK.le,
      mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ X^11),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX₁ (by decide : 12 ≤ 13)) he.le]
  linarith only [h₂,h₃]

end OracleCount.GridCone
