module

public import PseudoRegular.WindowBand
import Mathlib.Tactic

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem abs_four (x : ℝ) : |x|^4 = x^4 := by
  rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,sq_abs]

private theorem split_four (a b c : ℝ) :
    (a-c)^4 ≤ 3/2*(a-b)^4 + 14641*(b-c)^4 := by
  have h := abs_sub_le a b c
  by_cases he : 10*|b-c| ≤ |a-b|
  · have hp := pow_le_pow_left₀ (abs_nonneg _) (show |a-c| ≤ 11/10*|a-b| by linarith) 4
    rw [mul_pow, abs_four, abs_four] at hp
    linarith [show 0 ≤ (a-b)^4 by positivity,show 0 ≤ (b-c)^4 by positivity]
  · have hp := pow_le_pow_left₀ (abs_nonneg _) (show |a-c| ≤ 11*|b-c| by linarith) 4
    rw [mul_pow, abs_four, abs_four] at hp
    linarith [show 0 ≤ (a-b)^4 by positivity]

private theorem window_dyadic (X : ℕ → (ℕ → ℝ) → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hi : ∀ i n : ℕ, Integrable (fun g => (X (i+n) g - X i g)^4) gaussLaw)
    (he : ∀ i n : ℕ, (∫ g, (X (i+n) g - X i g)^4 ∂gaussLaw) ≤ D*(n:ℝ)^2)
    (d i : ℕ) :
    ∃ W : (ℕ → ℝ) → ℝ, Integrable W gaussLaw ∧
      (∫ g, W g ∂gaussLaw) ≤ 10000*D*(↑(2^d:ℕ):ℝ)^2 ∧
      ∀ g k, i ≤ k → k ≤ i+2^d → (X k g - X i g)^4 ≤ W g := by
  induction d generalizing i with
  | zero =>
    refine ⟨_,hi i 1,?_,?_⟩
    · simpa using (he i 1).trans (show D*(↑(1:ℕ):ℝ)^2 ≤ 10000*D by norm_num; linarith)
    intro g k h1 h2
    rw [pow_zero] at h2
    rcases show k = i ∨ k = i+1 by omega with rfl | rfl
    · norm_num; positivity
    · exact le_rfl
  | succ d ih =>
    let n : ℕ := 2^d
    obtain ⟨U,hU,u,hu⟩ := ih i
    obtain ⟨V,hV,v,hv⟩ := ih (i+n)
    refine ⟨fun g => U g + 3/2*V g + 14641*(X (i+n) g - X i g)^4,
      (hU.add (hV.const_mul (3/2))).add ((hi i n).const_mul 14641), ?_, ?_⟩
    · rw [integral_add (show Integrable (fun g => U g + 3/2*V g) gaussLaw from
        hU.add (hV.const_mul _)) ((hi i n).const_mul _),integral_add hU (hV.const_mul _),
        integral_const_mul,integral_const_mul,pow_succ (2:ℕ) d,Nat.cast_mul,Nat.cast_ofNat]
      change _ ≤ 10000*D*(n:ℝ)^2 at u v
      linarith only [u,v,he i n, show 0 ≤ D*(n:ℝ)^2 by positivity]
    intro g k h1 h2
    rw [pow_succ] at h2
    change k ≤ i+n*2 at h2
    rcases le_total k (i+n) with ha | ha
    · have h0 := hv g (i+n) le_rfl (Nat.le_add_right _ _)
      rw [sub_self] at h0
      linarith [hu g k h1 ha,show 0 ≤ (X (i+n) g - X i g)^4 by positivity]
    · have h0 := hu g i le_rfl (Nat.le_add_right _ _)
      rw [sub_self] at h0
      have hh : k ≤ i+n+n := by omega
      linarith [hv g k ha hh,split_four (X k g) (X (i+n) g) (X i g)]

/-- A fourth moment bound for every prefix from an increment estimate.
The dyadic argument requires no independence assumption. -/
theorem window_maximal (X : ℕ → (ℕ → ℝ) → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hi : ∀ i n : ℕ, Integrable (fun g => (X (i+n) g - X i g)^4) gaussLaw)
    (he : ∀ i n : ℕ, (∫ g, (X (i+n) g - X i g)^4 ∂gaussLaw) ≤ D*(n:ℝ)^2)
    (i n : ℕ) :
    ∃ W : (ℕ → ℝ) → ℝ, Integrable (fun g => W g ^ 4) gaussLaw ∧
      (∫ g, W g ^ 4 ∂gaussLaw) ≤ 10^8*D*(n:ℝ)^2 ∧
      ∀ g k, i ≤ k → k ≤ i+n → |X k g - X i g| ≤ W g := by
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0,integrable_const _,by simp,?_⟩
    intro g k h h'
    simp [show k = i by omega]
  obtain ⟨d,h1,h2⟩ := exists_nat_pow_near (show 1 ≤ n by omega) (show 1 < (2:ℕ) by decide)
  obtain ⟨U,hU,hu,h⟩ := window_dyadic X hd hi he (d+1) i
  have h0 (g) : 0 ≤ U g := by simpa using h g i le_rfl (Nat.le_add_right _ _)
  have hf : (fun g => (√(√(U g)))^4) = U := by
    ext g
    rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (h0 _)]
  refine ⟨fun g => √(√(U g)),by rw [hf]; exact hU,?_,?_⟩
  · rw [hf]
    refine hu.trans ?_
    have hp : (↑(2^(d+1):ℕ):ℝ) ≤ (n:ℝ)*2 := by
      exact_mod_cast (show (2:ℕ)^(d+1) ≤ n*2 by rw [pow_succ]; omega)
    calc
      _ ≤ 10000*D*((n:ℝ)*2)^2 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ D*(n:ℝ)^2 by positivity]
  intro g k hk hk'
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact h g k hk (by omega)

end OracleCount.PseudoRegular
