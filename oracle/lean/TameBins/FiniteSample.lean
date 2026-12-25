module

public import TameBins.FiniteLists
public import TameBins.FiniteCount
import Mathlib.Tactic

/-!
# One good sample

If the window laws hold and there are few bins in the flat intervals and in the short pieces, then
the number and the contents of the bins of every best histogram are close to the limits.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Finite
open OracleCount (Bins LineFit occupied sizeCount meets borelMass)
open OracleCount.SharpCount (countC countC_pos shares_close)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {B : Bins} {W F : Finset (ℝ × ℝ)}
  {S : ℕ → ℝ × ℝ}

/-- Finitely many tolerances at once. -/
theorem common_tol {ι : Type*} (s : Finset ι) {P : ι → Bins → Prop}
    (h : ∀ i ∈ s, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → P i B) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → ∀ i ∈ s, P i B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨τ, h1, h2⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨τ', h3, h4⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨min τ τ', lt_min h1 h3, fun B hB j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h2 B (near_mono hB (min_le_left _ _))
    · exact h4 B (near_mono hB (min_le_right _ _)) j hj

theorem good_sample {θ I ε : ℝ} {K : ℕ} (hn : 0 < n) (hθ : 0 < θ) (hI : 0 < countC * I)
    (hε : 0 < ε) (hK : 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, borelMass (k + 1))
    (hθ1 : 5 * θ ≤ ε) (hθ2 : 5 * θ ≤ countC * I / 2)
    (hθ3 : 9 * θ ≤ ε / (4 * (K + 1)) * (countC * I / 2))
    (hd : ∀ p ∈ W, ∀ q ∈ W, p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1)
    (hc : ∀ i, (∃ p ∈ W, X i ∈ Ico p.1 (p.1 + p.2)) ∨ (∃ p ∈ F, X i ∈ Ioo p.1 p.2) ∨
      ∃ k, X i ∈ Ioo (S k).1 (S k).2)
    (h1 : countC * I - θ ≤ countC * ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x)
    (h2 : countC * ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x ≤ countC * I)
    (hR : 2 * (W.card : ℝ) ≤ θ * (n : ℝ) ^ (2 / 3 : ℝ))
    (hW : ∀ q ∈ W, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      InsideLaw f q.1 q.2 (θ / (W.card + 1)) K X B)
    (hF : ∀ q ∈ F, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ioo q.1 q.2) : ℝ) ≤ θ / (F.card + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
    (hS : ∃ U : ℕ → ℝ, (∀ k, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ioo (S k).1 (S k).2) : ℝ) ≤ U k) ∧
        ∀ A : Finset ℕ, ∑ k ∈ A, U k ≤ θ * (n : ℝ) ^ (2 / 3 : ℝ))
    {c : List ℕ} (hbest : ∀ τ : ℝ, 0 < τ → ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
      ∀ k, 1 ≤ k → sizeCount X B k = c.count k) :
    |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * I| ≤ ε ∧
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  classical
  have hR0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨U, hU1, hU2⟩ := hS
  -- finitely many pieces contain the sample
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, ∀ i, (∃ k, X i ∈ Ioo (S k).1 (S k).2) →
      ∃ k ∈ A, X i ∈ Ioo (S k).1 (S k).2 := by
    choose! g hg using fun i (h : ∃ k, X i ∈ Ioo (S k).1 (S k).2) => h
    exact ⟨Finset.univ.image g, fun i h => ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      hg i h⟩⟩
  obtain ⟨τ₁, t1, w1⟩ := common_tol W hW
  obtain ⟨τ₂, t2, w2⟩ := common_tol F hF
  obtain ⟨τ₃, t3, w3⟩ := common_tol A fun k _ => hU1 k
  obtain ⟨B, hB, hocc, hsize⟩ := hbest (min τ₁ (min τ₂ τ₃)) (lt_min t1 (lt_min t2 t3))
  have w1 := w1 B (near_mono hB (min_le_left _ _))
  have w2 := w2 B (near_mono hB ((min_le_right _ _).trans (min_le_left _ _)))
  have w3 := w3 B (near_mono hB ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨E, hE1, hE2⟩ := split_count hB.1.1 hd fun i => (hc i).imp_right (.imp_right (hA i))
  set R := (n : ℝ) ^ (2 / 3 : ℝ)
  have hEθ : (E : ℝ) ≤ 3 * θ * R := by
    have e1 : (E : ℝ) ≤ 2 * W.card + ∑ p ∈ F, (meets X B (Ioo p.1 p.2) : ℝ) +
        ∑ k ∈ A, (meets X B (Ioo (S k).1 (S k).2) : ℝ) := by exact_mod_cast hE1
    have e2 : ∑ p ∈ F, (meets X B (Ioo p.1 p.2) : ℝ) ≤ θ * R := by
      refine (Finset.sum_le_sum w2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hR0.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have e3 := (Finset.sum_le_sum w3).trans (hU2 A)
    linarith
  obtain ⟨g1, g2⟩ := sum_laws hθ.le hE2 hEθ w1 h1 h2
  have g3 : countC * I / 2 * R ≤ occupied X B := by
    have := mul_le_mul_of_nonneg_right hθ2 hR0.le
    linarith [(abs_le.1 g1).1]
  have hB0 : 0 < occupied X B := by
    have : 0 < countC * I / 2 * R := by positivity
    exact_mod_cast this.trans_le g3
  have g4 := (shares_close hn hB0 hε.le hK fun k hk => (g2 k hk).trans ?_).2
  · rw [hocc] at g1
    refine ⟨?_, le_of_eq_of_le (tsum_congr fun k => ?_) g4⟩
    · have e : (c.length : ℝ) / R - countC * I = (c.length - countC * I * R) / R := by
        field_simp
      rw [e, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
      exact g1.trans (mul_le_mul_of_nonneg_right hθ1 hR0.le)
    · rw [hsize (k + 1) (by omega), hocc, share]
  · calc 9 * θ * R ≤ ε / (4 * (K + 1)) * (countC * I / 2) * R :=
          mul_le_mul_of_nonneg_right hθ3 hR0.le
      _ = ε / (4 * (K + 1)) * (countC * I / 2 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by positivity)

end TameBins.Finite
