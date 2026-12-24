import H1Counts.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the small-mass restriction on the count window

For a window with mass greater than 1/2, splitting at any population median
produces two windows of mass at most 1/2. Every half-open subinterval uses
at most one piece from each half. No independence across halves is needed.
-/

open MeasureTheory Set
noncomputable section
namespace OracleCount.GreedyWindow

variable {f g : ℝ → ℝ} {n : ℕ} {p q : ℝ}

private theorem split_point (hf : Dens f g) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) :
    ∃ a, p ≤ a ∧ a ≤ q ∧ prim f a - prim f p ≤ 1/2 ∧ prim f q - prim f a ≤ 1/2 := by
  by_cases hs : prim f q - prim f p ≤ 1/2
  · exact ⟨p,le_rfl,hpq,by norm_num,hs⟩
  have h0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hf.mono hp)
  have h1 : prim f q ≤ 1 := (hf.mono hq).trans_eq hf.prim_one
  have ha : (1/2:ℝ) ∈ prim f '' Icc 0 1 := by rw [hf.image]; constructor <;> norm_num
  obtain ⟨a,_,ha⟩ := ha
  have hpa : p ≤ a := by
    by_contra! h
    linarith only [hf.mono h.le,ha,h1,hs]
  have haq : a ≤ q := by
    by_contra! h
    linarith only [hf.mono h.le,ha,h0,hs]
  exact ⟨a,hpa,haq,by linarith only [h0,ha],by linarith only [h1,ha]⟩

private theorem combine_power (x y : ℝ) :
    (x+y)^32 ≤ 2^32*(x^32+y^32) := by
  have hpow (z : ℝ) : |z|^32 = z^32 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ z^32)]
  have hb : |x+y| ≤ 2*max |x| |y| := by
    rw [two_mul]
    exact (abs_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hm : (max |x| |y|)^32 ≤ x^32 + y^32 := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h,hpow]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h,hpow]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ = |x+y|^32 := (hpow _).symm
    _ ≤ (2*max |x| |y|)^32 := pow_le_pow_left₀ (abs_nonneg _) hb 32
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (by positivity)

private theorem join_errors {a A B : ℝ} (X : Fin n → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ l r, p ≤ l → l ≤ r → r ≤ a → (n*massErr f X l r)^32 ≤ A)
    (hb : ∀ l r, a ≤ l → l ≤ r → r ≤ q → (n*massErr f X l r)^32 ≤ B) :
    ∀ l r, p ≤ l → l ≤ r → r ≤ q → (n*massErr f X l r)^32 ≤ 2^32*(A+B) := by
  intro l r hl hlr hr
  have hsum : A+B ≤ 2^32*(A+B) :=
    le_mul_of_one_le_left (add_nonneg hA hB) (by norm_num)
  rcases le_total r a with hra | har
  · exact (ha l r hl hlr hra).trans ((le_add_of_nonneg_right hB).trans hsum)
  rcases le_total a l with hal | hla
  · exact (hb l r hal hlr hr).trans ((le_add_of_nonneg_left hA).trans hsum)
  have he : massErr f X l r = massErr f X l a + massErr f X a r := by
    unfold massErr
    rw [← sampleMass_split X hla har]
    ring
  rw [he,mul_add]
  exact (combine_power _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (ha l a hl hla le_rfl) (hb a r le_rfl har hr)) (by positivity))

/-- The input is the small-window theorem at moment 32. The output allows
arbitrary probability mass, with one absolute change of constant. -/
theorem all_windows
    (small : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
      ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
      ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
        (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^16 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
          (n * massErr f X l r)^32 ≤ K X) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
      ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
      ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
        (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^16 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
          (n * massErr f X l r)^32 ≤ K X := by
  obtain ⟨M,hM,h⟩ := small
  refine ⟨2^32*(M+M), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)
  intro f g hf n hn p q hp hpq hq
  obtain ⟨a,hpa,haq,hl,hr⟩ := split_point hf hp hpq hq
  obtain ⟨A,mA,hA,iA,eA,aA⟩ := h f g hf n hn p a hp hpa (haq.trans hq) hl
  obtain ⟨B,mB,hB,iB,eB,aB⟩ := h f g hf n hn a q (hp.trans hpa) haq hq hr
  refine ⟨fun X => 2^32*(A X+B X), (mA.add mB).const_mul _,
    fun X => mul_nonneg (by positivity) (add_nonneg (hA X) (hB X)),
    (iA.add iB).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul,integral_add iA iB,mul_assoc (2^32:ℝ),add_mul]
    have cmp {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
        M*(n*x+1)^16 ≤ M*(n*y+1)^16 := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hM)
      exact pow_le_pow_left₀ (by positivity) (add_le_add
        (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n)) le_rfl) 16
    exact mul_le_mul_of_nonneg_left (add_le_add
      (eA.trans (cmp (sub_nonneg.mpr (hf.mono hpa)) (sub_le_sub_right (hf.mono haq) _)))
      (eB.trans (cmp (sub_nonneg.mpr (hf.mono haq)) (sub_le_sub_left (hf.mono hpa) _))))
      (by positivity)
  · filter_upwards [aA,aB] with X hx hy
    exact join_errors X (hA X) (hB X) hx hy

#print axioms OracleCount.GreedyWindow.all_windows

end OracleCount.GreedyWindow
