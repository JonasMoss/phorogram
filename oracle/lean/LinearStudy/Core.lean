import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Deterministic ingredients of the expanding-core spline study.
The stochastic moment bounds and the real-line risk proof are in the note. -/
open Filter
open scoped Topology
noncomputable section
namespace LinearStudy

/-- Loss comparison for an orthogonal series pilot. B is squared bias.
A is the first-order fluctuation and W the degenerate term. The common
shift of the CV score does not enter this comparison. -/
theorem cv_bound {ι : Type*} [Fintype ι] (L B A W : ι → ℝ) {η : ℝ}
    (hη : 0 < η) (hb : ∀ i, 0 ≤ B i) (hp : ∀ i, B i ≤ L i) (s k : ι)
    (hs : L s - 2*(A s + W s) ≤ L k - 2*(A k + W k)) :
    L s ≤ 3*L k + 2*η + 8*(∑ i, A i^2 / (B i+η)) + 8*√(∑ i, W i^2) := by
  have ha (j : ι) : |A j| ≤ (L j+η)/4 + ∑ i, A i^2 / (B i+η) := by
    have hp' (i : ι) : 0 < B i+η := add_pos_of_nonneg_of_pos (hb i) hη
    have hl : A j^2 / (B j+η) ≤ ∑ i, A i^2 / (B i+η) :=
      Finset.single_le_sum (f := fun i => A i^2 / (B i+η))
        (fun i _ => div_nonneg (sq_nonneg _) (hp' i).le) (Finset.mem_univ j)
    have hi : |A j| ≤ (B j+η)/4 + A j^2 / (B j+η) := by
      rw [← sq_abs (A j)]
      have := hp' j
      field_simp
      nlinarith [sq_nonneg (B j+η-2*|A j|)]
    linarith [hp j]
  have hw (j : ι) : |W j| ≤ √(∑ i, W i^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => W i^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  linarith [(abs_le.mp (ha s)).2, (abs_le.mp (ha k)).1,
    (abs_le.mp (hw s)).2, (abs_le.mp (hw k)).1]

/-- Exact BD core size, with both ceilings accounted for. -/
def radius (n : ℝ) : ℕ := ⌈2*n^(1/12:ℝ)⌉₊
def perUnit (n : ℝ) : ℕ := ⌈4*n^(5/12:ℝ)⌉₊

theorem grid_square (n : ℕ) (hn : 1 ≤ n) :
    (2 * radius n * perUnit n)^2 ≤ 900*n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (0:ℝ) < n := by linarith
  have hr : (radius n:ℝ) ≤ 3*(n:ℝ)^(1/12:ℝ) := by
    unfold radius
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2*(n:ℝ)^(1/12:ℝ) by positivity),
      Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/12)]
  have hk : (perUnit n:ℝ) ≤ 5*(n:ℝ)^(5/12:ℝ) := by
    unfold perUnit
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4*(n:ℝ)^(5/12:ℝ) by positivity),
      Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 5/12)]
  have hg : 2*(radius n:ℝ)*perUnit n ≤ 30*(n:ℝ)^(1/2:ℝ) := by
    have he : (n:ℝ)^(1/12:ℝ)*(n:ℝ)^(5/12:ℝ) = (n:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_add h]; norm_num
    rw [← he]
    nlinarith only [mul_le_mul hr hk (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) hg 2
  rw [mul_pow (30:ℝ), ← Real.rpow_mul_natCast h.le] at hx
  norm_num at hx
  exact_mod_cast hx

/-- Left-closed histogram cells are preserved if every cut is rounded
up to the least representable number above or equal to the exact cut. -/
theorem upward_cut {T : Set ℝ} {x t r : ℝ} (hx : x ∈ T) (h : t ≤ r)
    (least : ∀ y ∈ T, t ≤ y → r ≤ y) : x < r ↔ x < t :=
  ⟨fun hxr => lt_of_not_ge fun htx => hxr.not_ge (least x hx htx),
   fun hxt => hxt.trans_le h⟩

end LinearStudy

#print axioms LinearStudy.cv_bound
#print axioms LinearStudy.grid_square
#print axioms LinearStudy.upward_cut
