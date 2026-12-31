module
public import GridCounts.StableRegionalBlock
import Mathlib.Tactic

/-! # A tree estimate for exceptionally large visit factors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Weight a set of leaves by the fourth powers, keeping the tree cost
at log 3 per node. This value matters when removing two generations
for each multiplicative step of the threshold.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

def regionalRatio : ℝ := 7/4

theorem regionalRatio_pos : 0 < regionalRatio := by norm_num [regionalRatio]

theorem regional_tree :
    ∃ C ≥ (0:ℝ), ∀ {n h k : ℕ}, 0 < n → k < 2 →
      ∀ F : ℕ → Batch → ℝ≥0∞,
      (∀ l, Measurable[regionField (treeCell (1+h) 0 l)] (F l)) →
      (∀ l, (∫⁻ w, F l w ∂poissonSample uniformTime n) ≤ 3) →
      ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw n) ∧
        (∀ X, 0 ≤ Z X) ∧ (∫ X, Z X ∂iidLaw linearLaw n) ≤ C ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ p : ℕ, ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) →
          (∀ l ∈ A, ENNReal.ofReal (exp (Z X + (p:ℝ)*(4*log regionalRatio))) ≤ F l (sampleTimes n X)) →
          (p:ℝ)*(4*log regionalRatio)*A.card ≤ log 3 * (nodes h A:ℝ) := by
  obtain ⟨C,hC,henv⟩ := region_log_envelope
  refine ⟨1+C,by positivity,?_⟩
  intro n h k hn hk F hF hE
  let q := ENNReal.ofReal (exp (-log 3))
  have hq : q*3 ≤ 1 := by
    unfold q
    rw [exp_neg,exp_log (by norm_num),show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have hroot : uniformTime.real (treeCell (1+h) h k) ≤ 1/2 := by
    have hk' : k < 2^1 := by simpa using hk
    rw [regional_cell,measureReal_def,uniformTime,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc (left_nonneg _ _) (right_le hk')),
      Real.volume_Ioc,right_sub_left,ENNReal.toReal_ofReal (width_pos _).le]
    norm_num [width]
  obtain ⟨Z,_,hZ0,hZI,hae⟩ := henv n hn measurableSet_Ioc hroot
    (treeSum q F h k) (treeSum_measurable hF h k) (treeSum_mean hF hq hE h k)
  refine ⟨Z,by simpa using (hZI 1).1,hZ0,by simpa using (hZI 1).2,?_⟩
  filter_upwards [hae] with X hX p A hA hB
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [nodes]
  let u := Z X+(p:ℝ)*(4*log regionalRatio)
  have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
    (sampleTimes n X) h k A hne hA
  have h2 : q^(nodes h A)*∏ _ ∈ A, ENNReal.ofReal (exp u) ≤ treeSum q F h k (sampleTimes n X) :=
    (mul_le_mul_right (prod_le_prod hB) _).trans h1
  unfold q at h2
  rw [prod_const,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),← exp_natCast_mul,← exp_natCast_mul,← exp_add] at h2
  have h3 := hX _ h2
  have h4 := le_mul_of_one_le_left (hZ0 X)
    (show 1 ≤ (A.card:ℝ) by exact_mod_cast card_pos.mpr hne)
  unfold u at h3
  linarith only [h3,h4]

def regionalLoss : ℝ := 4*log regionalRatio - 2*log 3

theorem regionalLoss_pos : 0 < regionalLoss := by
  have he : (3:ℝ)^2 < regionalRatio^4 := by norm_num [regionalRatio]
  have h := log_lt_log (by norm_num) he
  rw [log_pow,log_pow] at h
  unfold regionalLoss
  push_cast at h
  exact sub_pos.mpr h

theorem regional_nodes {A : Finset ℕ} {h p : ℕ} {V : ℕ → ℝ}
    (hf : ∀ j ≤ h, ((A.image fun l => l/2^(h-j)).card:ℝ) ≤ V j) :
    (nodes h A:ℝ) ≤ (∑ j ∈ range (h+1-2*p), V j) + 2*p*A.card := by
  let f (j : ℕ) : ℝ := ((A.image fun l => l/2^(h-j)).card:ℝ)
  have he : (nodes h A:ℝ) = ∑ j ∈ range (h+1), f j := by
    rw [nodes,← sum_range_reflect]
    push_cast
    simp [f]
  rw [he,← sum_range_add_sum_Ico f (Nat.sub_le (h+1) (2*p))]
  refine add_le_add (sum_le_sum fun j hj => hf j (by have := mem_range.mp hj; omega)) ?_
  calc
    _ ≤ ∑ _ ∈ Finset.Ico (h+1-2*p) (h+1), (A.card:ℝ) :=
      sum_le_sum fun _ _ => Nat.cast_le.mpr card_image_le
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show h+1-(h+1-2*p) ≤ 2*p by omega)) (Nat.cast_nonneg _)

theorem regional_card {A : Finset ℕ} {h p : ℕ} {V : ℕ → ℝ} (hp : 1 ≤ p)
    (hf : ∀ j ≤ h, ((A.image fun l => l/2^(h-j)).card:ℝ) ≤ V j)
    (hc : (p:ℝ)*(4*log regionalRatio)*A.card ≤ log 3 * (nodes h A:ℝ)) :
    (A.card:ℝ) ≤ log 3 / regionalLoss * (∑ j ∈ range (h+1-2*p), V j) := by
  have h₁ := mul_le_mul_of_nonneg_left (regional_nodes (p:=p) hf)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  have h₂ : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₃ := le_mul_of_one_le_left
    (mul_nonneg regionalLoss_pos.le (Nat.cast_nonneg (α:=ℝ) A.card)) h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ regionalLoss_pos]
  unfold regionalLoss at *
  linarith only [hc,h₁,h₃]

end OracleCount.GridCone
