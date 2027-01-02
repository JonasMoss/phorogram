module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! # Choosing the number of trials and shifts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Iterate the contact recurrence through the fixed level B. After this
finite amplification, take enough trials and shifts to control the
terms proportional to the scale. A lower bound on the scale absorbs
the remaining constant.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem block_factor {C : ℝ} (hC : 0 < C) (B : ℕ) :
    ∃ A > (0:ℝ), ∀ b ≥ (0:ℝ), ∀ f : ℕ → ℝ, f 0 = 0 →
      (∀ i, f (i+1) ≤ C * (b + f i)) →
      f B ≤ A*b ∧ ∑ i ∈ Finset.range B, f (i+1) ≤ A*b := by
  induction B with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro b hb f h₀ _
    simp [h₀,hb]
  | succ B ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨A+C*(1+A),by positivity,?_⟩
    intro b hb f h₀ hs
    obtain ⟨hf,hg⟩ := h b hb f h₀ hs
    have hd := (hs B).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) hC.le)
    rw [Finset.sum_range_succ]
    constructor <;> linarith only [hd,hg,mul_nonneg hA.le hb]

theorem block_scale {K C ε : ℝ} (hK : 0 < K) (hC : 0 < C) (hε : 0 < ε) (B : ℕ) :
    ∃ J n : ℕ, 0 < J ∧ 0 < n ∧ ∃ T > (0:ℝ), ∀ L t : ℝ, 1 ≤ L → T ≤ t →
      ∀ f : ℕ → ℝ, f 0 = 0 → (∀ i, f (i+1) ≤ C * (K*t/J + K + f i + L*t/n)) →
        ∑ i ∈ Finset.range B, f (i+1) ≤ ε*L*t := by
  obtain ⟨A,hA,h⟩ := block_factor hC B
  let e := ε/(3*A)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (K/e)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  have hj : 0 < (J:ℝ) := (by positivity : 0 < K/e).trans hJ
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < 1/e).trans hn
  refine ⟨J,n,Nat.cast_pos.mp hj,Nat.cast_pos.mp hn',K/e,by positivity,?_⟩
  intro L t hL ht f h₀ hs
  have hl : 0 < L := one_pos.trans_le hL
  have ht' : 0 < t := (by positivity : 0 < K/e).trans_le ht
  have h₁ : K*t/J ≤ e*t := by
    rw [div_le_iff₀ hj]
    exact (mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hJ).le ht'.le).trans_eq (by ring)
  have h₂ : K ≤ e*t := (div_le_iff₀' he).mp ht
  have h₃ : L*t/n ≤ e*L*t := by
    rw [div_le_iff₀ hn']
    have h' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hn).le (mul_nonneg hl.le ht'.le)
    linarith only [h']
  have h₄ : e*t ≤ e*L*t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hL) ht'.le
  have hsum := (h (K*t/J + K + L*t/n) (by positivity) f h₀
    (fun i => (hs i).trans_eq (by ring))).2
  refine hsum.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h₁.trans h₄) (h₂.trans h₄)) h₃) hA.le).trans_eq ?_)
  unfold e
  field_simp
  ring

end OracleCount.GridCone
