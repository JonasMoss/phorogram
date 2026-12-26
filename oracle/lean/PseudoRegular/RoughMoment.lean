module

public import PseudoRegular.WindowNear
import Mathlib.Tactic

open MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk


private theorem rough_root_eight {x y : ℝ} (he : x^8 ≤ y) :
    x ≤ √(√(√y)) := by
  apply le_sqrt_of_sq_le
  apply le_sqrt_of_sq_le
  apply le_sqrt_of_sq_le
  rw [← pow_mul,← pow_mul]
  exact he

/-- A countable family of tail events supplies an integrable eighth-power
envelope even if the indexing type has no measurability structure. -/
theorem rough_witness (C : ℝ) (hc : 0 < C) : ∃ D : ℝ, 0 < D ∧
    ∀ {ι : Type} (X : (ℕ → ℝ) → ι → ℝ),
      (∀ t : ℝ, 1 ≤ t → ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ exp (-t) ∧
        ∀ g ∉ E, ∀ i, X g i ≤ C*t) →
      ∃ V : (ℕ → ℝ) → ℝ, Integrable (fun g => V g ^ 8) gaussLaw ∧
        (∫ g, V g ^ 8 ∂gaussLaw) ≤ D ∧ ∀ᵐ g ∂gaussLaw, ∀ i, X g i ≤ V g := by
  let d := fun n : ℕ => (2*C*(n+1:ℝ))^8 * exp (-(n+1:ℝ))
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; positivity
  have hs : Summable d := by
    have h := (summable_pow_mul_exp_neg_nat_mul 8 (show (0:ℝ) < 1 by norm_num)).mul_left ((2*C)^8)
    refine ((summable_nat_add_iff 1).mpr h).congr ?_
    intro n
    unfold d
    simp only [Nat.cast_add_one,neg_one_mul,mul_pow,mul_assoc]
  have h0 : 0 ≤ ∑' n, d n := tsum_nonneg hd
  refine ⟨C^8 + ∑' n, d n, by positivity, ?_⟩
  intro ι X ht
  choose E hm hp hX using fun n : ℕ => ht (n+1) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let F := fun n : ℕ => (E n).indicator (fun _ => ENNReal.ofReal ((2*C*(n+1:ℝ))^8))
  let U := fun g => ∑' n, F n g
  have hf (n : ℕ) : Measurable (F n) := measurable_const.indicator (hm n)
  have hu : Measurable U := Measurable.tsum hf
  have hi : (∫⁻ g, U g ∂gaussLaw) ≤ ENNReal.ofReal (∑' n, d n) := by
    unfold U
    rw [lintegral_tsum (fun n => (hf n).aemeasurable),ENNReal.ofReal_tsum_of_nonneg hd hs]
    refine tsum_le_tsum fun n => ?_
    unfold d F
    rw [lintegral_indicator (hm n), setLIntegral_const, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (by
      rw [← ofReal_measureReal (μ := gaussLaw) (s := E n)]
      exact ENNReal.ofReal_le_ofReal (hp n)) _
  have hfin := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hae := ae_lt_top hu hfin
  have hU := integrable_toReal_of_lintegral_ne_top hu.aemeasurable hfin
  let V := fun g => √(√(√(C^8 + (U g).toReal)))
  have he : (fun g => V g ^ 8) = fun g => C^8 + (U g).toReal := by
    ext g
    unfold V
    rw [show 8 = 2*2*2 by rfl,pow_mul,pow_mul (√_),sq_sqrt (sqrt_nonneg _),
      sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  refine ⟨V,by rw [he]; exact (integrable_const _).add hU,?_,?_⟩
  · rw [he,integral_add (integrable_const _) hU,integral_const,probReal_univ,
      one_smul,integral_toReal hu.aemeasurable hae]
    exact add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal h0 hi)
  filter_upwards [hae] with g hg
  intro i
  by_contra! hgt
  have h (n : ℕ) : C*(n+1:ℝ) ≤ V g := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_add,mul_one]
      exact rough_root_eight (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    | succ n ih =>
      have hn : g ∈ E n := by
        by_contra hn
        exact hgt.not_ge ((hX n g hn i).trans ih)
      have hl : (2*C*(n+1:ℝ))^8 ≤ (U g).toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal hg.ne).mp
        have hh : F n g ≤ U g := le_tsum (fun n => F n g) n
        simpa only [F,Set.indicator_of_mem hn] using hh
      rw [Nat.cast_succ]
      exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (rough_root_eight (hl.trans (le_add_of_nonneg_left (by positivity : 0 ≤ C^8))))
  obtain ⟨n,hn⟩ := exists_nat_gt (V g/C)
  linarith [h n,(div_lt_iff₀ hc).mp hn]

end OracleCount.PseudoRegular
