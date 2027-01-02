import SampleTree.Density.Approx
import SampleTree.Density.Lower

/-! # The two prices of a node, 1/n and the height divided by n -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {M A B : ℝ} {n : ℕ} {f : ℝ → ℝ} {Θ : Set (ℝ → ℝ)}

lemma height_mem (hf : Bd f) (h1 : ∀ x, A ≤ f x) (h2 : ∀ x, f x ≤ B) (I : Node) : A ≤ height f I ∧ height f I ≤ B := by
  induction I generalizing f with
  | nil => rw [height_nil]; exact avg_mem hf h1 h2
  | cons c I ih =>
    rw [height_cons]
    exact ih (hf.half c) (fun x => by cases c <;> exact h1 _) (fun x => by cases c <;> exact h2 _)

lemma flatCost_eq (n : ℕ) (f : ℝ → ℝ) :
    flatCost n f = ⨅ (T : Finset Node) (_ : IsTree T), bias f T + ENNReal.ofReal (1/n) * T.card := by
  rw [flatCost, treeCost, Real.sq_sqrt (by positivity)]; rfl

lemma heightCost_le (hf : DensityLE M f) : heightCost n f ≤ ENNReal.ofReal M * flatCost n f := by
  have hM := hf.one_le
  rw [flatCost_eq]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by linarith : 0 < M)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun T hT => (iInf₂_le T hT).trans ?_
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hM)) ?_
  refine (Finset.sum_le_card_nsmul T _ (ENNReal.ofReal (M * (1/n))) fun I _ => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
  · rw [mul_one_div]; gcongr; exact (height_mem hf.bd hf.nonneg hf.le I).2
  · rw [nsmul_eq_mul, ENNReal.ofReal_mul (by linarith)]; ring

/-- f pulled toward 1. -/
def pulled (M : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (1 - 1/(2*M)) + 1/(2*M) * f x

lemma pulled_density (hf : DensityLE M f) : DensityLE (3/2) (pulled M f) ∧ ∀ x, 1/2 ≤ pulled M f x := by
  have hM := hf.one_le
  have h0 : 0 < 1/(2*M) := by positivity
  have h1 : 1/(2*M) ≤ 1/2 := one_div_le_one_div_of_le two_pos (by linarith)
  have h2 : 1/(2*M) * M = 1/2 := by field_simp
  have lo : ∀ x, 1/2 ≤ pulled M f x := fun x => by unfold pulled; nlinarith [mul_nonneg h0.le (hf.nonneg x)]
  refine ⟨⟨measurable_const.add (measurable_const.mul hf.meas), fun x => by linarith [lo x], fun x => ?_, ?_⟩, lo⟩
  · unfold pulled; linarith [mul_le_mul_of_nonneg_left (hf.le x) h0.le]
  · rw [← avg_eq]; unfold pulled; rw [avg_add (.const _) (hf.bd.smul _), avg_const, avg_smul, hf.avg]; ring

lemma haar_pulled (hf : Bd f) (I : Node) : haar (pulled M f) I = 1/(2*M) * haar f I := by
  rw [haar_eq, haar_eq, step_congr (f := pulled M f) (fun _ _ => rfl) (hf.smul (1/(2*M))), step_smul]; ring

lemma flatCost_le_height (hf : DensityLE M f) :
    flatCost n f ≤ ENNReal.ofReal (4*M^2) * heightCost n (pulled M f) := by
  have hM := hf.one_le
  obtain ⟨h1, h2⟩ := pulled_density hf
  rw [flatCost_eq, heightCost]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by positivity : 0 < 4*M^2)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun T hT => (iInf₂_le T hT).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [bias, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun I => ?_
    dsimp only
    split_ifs
    · exact zero_le
    · rw [← ENNReal.ofReal_mul (by positivity), haar_pulled hf.bd]; refine le_of_eq ?_; congr 1; field_simp; ring
  · rw [Finset.mul_sum, mul_comm, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum T _ _ fun I _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    nlinarith [(height_mem h1.bd h2 h1.le I).1, mul_le_mul hM hM zero_le_one (by linarith)]

/-- **The two prices agree up to M and 4M².** Only the condition that Θ has the shrunken densities is used. -/
theorem flat_height (hs : ∀ f ∈ Θ, ∀ f', DensityLE (3/2) f' → (∀ x, 1/2 ≤ f' x) → (∀ I, |haar f' I| ≤ |haar f I|) → f' ∈ Θ)
    (hM : ∀ f ∈ Θ, DensityLE M f) : ⨆ f ∈ Θ, heightCost n f ≤ ENNReal.ofReal M * ⨆ f ∈ Θ, flatCost n f ∧
      ⨆ f ∈ Θ, flatCost n f ≤ ENNReal.ofReal (4*M^2) * ⨆ f ∈ Θ, heightCost n f := by
  refine ⟨iSup₂_le fun f hf => (heightCost_le (hM f hf)).trans 
    (mul_le_mul_right (le_iSup₂ (f := fun f (_ : f ∈ Θ) => flatCost n f) f hf) _),
    iSup₂_le fun f hf => ?_⟩
  suffices h : pulled M f ∈ Θ from
    (flatCost_le_height (hM f hf)).trans (mul_le_mul_right (le_iSup₂ (f := fun f (_ : f ∈ Θ) => heightCost n f) _ h) _)
  obtain ⟨h1, h2⟩ := pulled_density (hM f hf)
  refine hs f hf _ h1 h2 fun I => ?_
  have h := (hM f hf).one_le
  rw [haar_pulled (hM f hf).bd, abs_mul, abs_of_pos (by positivity : 0 < 1/(2*M))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))

end SampleTree
