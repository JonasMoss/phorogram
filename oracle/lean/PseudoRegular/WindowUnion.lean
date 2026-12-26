module

public import PseudoRegular.MenuMaximum
import Mathlib.Tactic

open MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Aggregate pointwise bounds over finitely many dyadic length bands.
The expected charges telescope independently of the mesh and horizon. -/
theorem window_union {ι : Type*} (l : ι → ℝ) (R : (ℕ → ℝ) → ι → ℝ)
    {δ H b a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hb : 0 ≤ b)
    (hl : ∀ i, δ ≤ l i ∧ l i ≤ H)
    (h : ∀ L : ℝ, 0 < L → ∃ E : (ℕ → ℝ) → ℝ, Integrable E gaussLaw ∧
      (∀ g, 0 ≤ E g) ∧ (∫ g, E g ∂gaussLaw) ≤ b*(1/(1+a*L)-1/(1+a*(2*L))) ∧
      ∀ᵐ g ∂gaussLaw, ∀ i, L ≤ l i → l i ≤ 2*L → R g i ≤ E g) :
    ∃ E : (ℕ → ℝ) → ℝ, Integrable E gaussLaw ∧ (∫ g, E g ∂gaussLaw) ≤ b ∧
      ∀ᵐ g ∂gaussLaw, ∀ i, R g i ≤ E g := by
  let L := fun n : ℕ => 2^n*δ
  have lp (n : ℕ) : 0 < L n := by unfold L; positivity
  have aux (n : ℕ) : ∃ E : (ℕ → ℝ) → ℝ, Integrable E gaussLaw ∧
      (∀ g, 0 ≤ E g) ∧ (∫ g, E g ∂gaussLaw) ≤ b*(1/(1+a*δ)-1/(1+a*L n)) ∧
      ∀ᵐ g ∂gaussLaw, ∀ i, l i < L n → R g i ≤ E g := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,by simp [L],?_⟩
      exact ae_of_all _ fun _ i hi => False.elim ((hl i).1.not_gt (by simpa [L] using hi))
    | succ n ih =>
      obtain ⟨E,ei,ep,eb,ec⟩ := ih
      obtain ⟨F,fi,fp,fb,fc⟩ := h _ (lp n)
      have ls : L (n+1) = 2*L n := by unfold L; rw [pow_succ]; ring
      refine ⟨fun g => E g + F g,ei.add fi,fun g => add_nonneg (ep g) (fp g),?_,?_⟩
      · rw [integral_add ei fi,ls]
        linarith
      filter_upwards [ec,fc] with g eg fg i hi
      rcases lt_or_ge (l i) (L n) with h' | h'
      · exact (eg i h').trans (le_add_of_nonneg_right (fp g))
      · exact (fg i h' (hi.le.trans_eq ls)).trans (le_add_of_nonneg_left (ep g))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (H/δ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨E,ei,_,eb,ec⟩ := aux n
  refine ⟨E,ei,eb.trans (mul_le_of_le_one_right hb ?_),?_⟩
  · have := lp n
    refine (sub_le_self _ (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_pos ha hd]
  filter_upwards [ec] with g eg i
  exact eg i ((hl i).2.trans_lt ((div_lt_iff₀ hd).mp hn))

end OracleCount.PseudoRegular
