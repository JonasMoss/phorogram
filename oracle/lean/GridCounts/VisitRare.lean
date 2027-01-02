module

public import GridCounts.VisitRareLog
public import Count.Dyadic
import Mathlib.Tactic

/-! # Rare leaves in one local dyadic tree

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Count only
ancestors up to the prescribed root. The partition function is local
to that root, so the transfer of its logarithm has bounded moments
independent of both depths and the sample size.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Dyadic

private theorem tree_root_mass {d k : ℕ} (h : ℕ) (hd : 1 ≤ d) (hk : k < 2^d) :
    uniformTime.real (treeCell (d+h) h k) ≤ 1/2 := by
  have he : treeCell (d+h) h k = Ioc (left d k) (right d k) := by
    unfold treeCell right left width
    rw [pow_add]
    push_cast
    simp only [div_pow,one_pow]
    congr 1 <;> field_simp
  rw [he,measureReal_def,uniformTime,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc (left_nonneg _ _) (right_le hk)),
    Real.volume_Ioc,right_sub_left,ENNReal.toReal_ofReal (width_pos _).le]
  simpa [width] using width_anti.antitone hd

theorem rare_leaves_local_moments :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n d h k : ℕ, 0 < n → 1 ≤ d → k < 2^d → ∀ E : ℕ → Set Batch,
      (∀ l, MeasurableSet[regionField (treeCell (d+h) 0 l)] (E l)) →
      (∀ l, (poissonSample uniformTime n).real (E l)ᶜ ≤ 2*exp (-21)) →
      ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
        (∀ p : ℕ, Integrable (fun X => Z X ^ p) (iidLaw linearLaw n) ∧
          (∫ X, Z X ^ p ∂iidLaw linearLaw n) ≤ (p.factorial : ℝ) * (1+C)) ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) →
          ((A.filter fun l => sampleTimes n X ∉ E l).card:ℝ) ≤ Z X + (nodes h A:ℝ)/10 := by
  obtain ⟨C,hC,henv⟩ := region_log_envelope
  refine ⟨C,hC,?_⟩
  intro n d h k hn hd hk E hE hp
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := if w ∈ E k then 1 else ENNReal.ofReal (exp 20)
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell (d+h) 0 k)] (F k) :=
    Measurable.ite (hE k) measurable_const measurable_const
  have hEm (k) : MeasurableSet (E k) := region_le measurableSet_Ioc _ (hE k)
  have hFE (k) : ∫⁻ w, F k w ∂poissonSample uniformTime n ≤ 3 := by
    have hle (w) : F k w ≤ 1 + (E k)ᶜ.indicator (fun _ => ENNReal.ofReal (exp 20)) w := by
      by_cases h : w ∈ E k
      · simp [F,h]
      · simp [F,h]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_indicator_const (hEm k).compl,lintegral_one,
      measure_univ,← ofReal_measureReal,← ENNReal.ofReal_mul (exp_pos _).le]
    have h1 : exp 20*(poissonSample uniformTime n).real (E k)ᶜ ≤ 2 := by
      calc _ ≤ exp 20*(2*exp (-21)) := mul_le_mul_of_nonneg_left (hp k) (exp_pos _).le
        _ = 2*exp (-1) := by rw [mul_left_comm,← exp_add]; norm_num
        _ ≤ 2 := by linarith [exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
    calc _ ≤ (1:ℝ≥0∞) + ENNReal.ofReal 2 := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
      _ = 3 := by norm_num
  obtain ⟨Z,hZ,hZ0,hZI,hae⟩ := henv n hn measurableSet_Ioc (tree_root_mass h hd hk)
    (treeSum q F h k) (treeSum_measurable hF h k) (treeSum_mean hF hq hFE h k)
  refine ⟨Z,hZ,hZ0,hZI,?_⟩
  filter_upwards [hae] with X hX A hA
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [nodes,hZ0 X]
  have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
    (sampleTimes n X) h k A hne hA
  set b := (A.filter fun l => sampleTimes n X ∉ E l).card
  have h2 : ∏ l ∈ A, F l (sampleTimes n X) = ENNReal.ofReal (exp 20)^b := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun l => sampleTimes n X ∉ E l)]
    rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (exp 20)),
      Finset.prod_eq_one (s := A.filter fun l => ¬ sampleTimes n X ∉ E l),mul_one,Finset.prod_const]
    · intro l hl
      have := (Finset.mem_filter.mp hl).2
      exact ite_eq_left (not_not.mp this)
    · intro l hl
      exact ite_eq_right (Finset.mem_filter.mp hl).2
  rw [h2,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),← exp_natCast_mul,← exp_natCast_mul,← exp_add] at h1
  have h3 := hX _ h1
  have h4 := hZ0 X
  linarith

theorem rare_leaves_local :
    ∃ D : ℝ, 0 < D ∧ ∀ n d h k : ℕ, 0 < n → 1 ≤ d → k < 2^d → ∀ E : ℕ → Set Batch,
      (∀ l, MeasurableSet[regionField (treeCell (d+h) 0 l)] (E l)) →
      (∀ l, (poissonSample uniformTime n).real (E l)ᶜ ≤ 2*exp (-21)) →
      ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, Z X ^ 4 ∂iidLaw linearLaw n) ≤ D ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) →
          ((A.filter fun l => sampleTimes n X ∉ E l).card:ℝ) ≤ Z X + (nodes h A:ℝ)/10 := by
  obtain ⟨C,hC,hr⟩ := rare_leaves_local_moments
  refine ⟨((4:ℕ).factorial : ℝ) * (1+C),by positivity,?_⟩
  intro n d h k hn hd hk E hE hp
  obtain ⟨Z,hZ,hZ0,hZI,hae⟩ := hr n d h k hn hd hk E hE hp
  exact ⟨Z,hZ,hZ0,(hZI 4).1,(hZI 4).2,hae⟩

end OracleCount.GridCone
