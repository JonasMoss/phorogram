module

public import GridH1.LevelBound

/-! # Rare events at the leaves of a tree, at any strength

`rare_leaves` in `GridCounts` with events of probability at least 1 - 2 exp(-21 s). A set of leaves
has at most (Z + 2 (number of its ancestors))/(20 s) rare leaves. The gain 1/s is what allows a set
of leaves that is itself small. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem rare_leaves_at : ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ, 0 < n → ∀ s : ℝ, 1 ≤ s →
    ∀ E : ℕ → Set Batch, (∀ k, MeasurableSet[regionField (treeCell N 0 k)] (E k)) →
    (∀ k, (poissonSample uniformTime n).real (E k)ᶜ ≤ 2*exp (-(21*s))) →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ D*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
        20*s*((A.filter fun l => times f X ∉ E l).card:ℝ) ≤ Z X + 2*(nodes N A:ℝ) := by
  obtain ⟨D, hD, henv⟩ := dens_envelope
  refine ⟨2+log D, by have := log_nonneg hD; linarith, fun n N hn s hs E hE hp f g hf => ?_⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := if w ∈ E k then 1 else ENNReal.ofReal (exp (20*s))
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell N 0 k)] (F k) :=
    Measurable.ite (hE k) measurable_const measurable_const
  have hEm (k) : MeasurableSet (E k) := region_le measurableSet_Ioc _ (hE k)
  have hFE (k) : ∫⁻ w, F k w ∂poissonSample uniformTime n ≤ 3 := by
    have hle (w) : F k w ≤ 1 + (E k)ᶜ.indicator (fun _ => ENNReal.ofReal (exp (20*s))) w := by
      by_cases h : w ∈ E k
      · simp [F, h]
      · simp [F, h]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_indicator_const (hEm k).compl,
      lintegral_one, measure_univ, ← ofReal_measureReal, ← ENNReal.ofReal_mul (exp_pos _).le]
    have h1 : exp (20*s)*(poissonSample uniformTime n).real (E k)ᶜ ≤ 2 := by
      calc _ ≤ exp (20*s)*(2*exp (-(21*s))) := mul_le_mul_of_nonneg_left (hp k) (exp_pos _).le
        _ = 2*exp (-s) := by rw [mul_left_comm, ← exp_add]; ring_nf
        _ ≤ 2 := by linarith [exp_le_one_iff.mpr (show -s ≤ 0 by linarith)]
    calc _ ≤ (1:ℝ≥0∞) + ENNReal.ofReal 2 := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
      _ = 3 := by norm_num
  have hm : Measurable (treeSum q F N 0) :=
    (treeSum_measurable hF N 0).mono (region_le measurableSet_Ioc) le_rfl
  obtain ⟨Z, hZ, hZ0, hZI, hae⟩ := henv n hn (treeSum q F N 0) 1 hm le_rfl
    (by rw [ENNReal.ofReal_one]; exact treeSum_mean hF hq hFE N 0) hf
  refine ⟨Z, hZ, hZ0, hZI.trans ?_, ?_⟩
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := log_nonneg hn'
    have h2 := log_nonneg hD
    rw [mul_one, log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  · filter_upwards [hae] with X hX A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [nodes, hZ0 X]
    have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
      (times f X) N 0 A hne fun l hl => Nat.div_eq_of_lt (hA l hl)
    set b := (A.filter fun l => times f X ∉ E l).card
    have h2 : ∏ l ∈ A, F l (times f X) = ENNReal.ofReal (exp (20*s))^b := by
      rw [← Finset.prod_filter_mul_prod_filter_not A (fun l => times f X ∉ E l)]
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (exp (20*s))),
        Finset.prod_eq_one (s := A.filter fun l => ¬ times f X ∉ E l), mul_one, Finset.prod_const]
      · intro l hl
        have := (Finset.mem_filter.mp hl).2
        exact ite_eq_left (not_not.mp this)
      · intro l hl
        exact ite_eq_right (Finset.mem_filter.mp hl).2
    rw [h2, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add] at h1
    have h3 := hX _ h1
    linarith

end OracleCount.GridH1
