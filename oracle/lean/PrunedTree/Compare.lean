import PrunedTree.Steps

/-! # Comparison of two trees

Everything here is algebra for one sample. `good_cell`: if the counts of the two halves of an interval and of itself are
near their means, its Haar coefficient and its price are near theirs. `compare`: then a best tree loses at most a
multiple of the cost of any other tree. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree
open GeneralPilot hiding bias
variable {n : ℕ} {f : ℝ → ℝ}

/-- The price that belongs to masses m. The rule uses the shares of the sample, `price f` the masses of f. -/
def pay (m : ℕ × ℕ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ := 2^i.1 * (m i * Real.log n / n + Real.log n ^ 2 / n^2)

theorem price_eq (f : ℝ → ℝ) (n : ℕ) : price f n = pay (mass f) n := rfl

/-- A tree is scored by the squares of its Haar coefficients minus lam times its price. -/
def score (lam : ℝ) (m : ℕ × ℕ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i ∈ T, (haar m i ^ 2 - lam * pay m n i)

/-- The share p is near the mass q, for a sample of size n. -/
def Close (n : ℕ) (p q : ℝ) : Prop := |n * p - n * q| ≤ 6 * (√(n * q * Real.log n) + Real.log n)

theorem good_halves {l m₁ m₂ d₁ d₂ : ℝ} (hl : 0 ≤ l) (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂)
    (e1 : |d₁| ≤ 6 * (√(m₁*l) + l)) (e2 : |d₂| ≤ 6 * (√(m₂*l) + l)) : (d₂ - d₁)^2 ≤ 288 * ((m₁+m₂)*l + l^2) := by
  have a := Real.sq_sqrt (mul_nonneg h1 hl)
  have b := Real.sq_sqrt (mul_nonneg h2 hl)
  have a0 := Real.sqrt_nonneg (m₁*l)
  have b0 := Real.sqrt_nonneg (m₂*l)
  set x := √(m₁*l)
  set y := √(m₂*l)
  have h3 : |d₂ - d₁| ≤ 6 * (x + y + 2*l) := (abs_sub _ _).trans (by linarith)
  have h4 : (d₂ - d₁)^2 ≤ (6 * (x + y + 2*l))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith [sq_nonneg (x-y), sq_nonneg (x+y-2*l)]

theorem good_count {l m N : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hN : 0 ≤ N) (h : |N - m| ≤ 6 * (√(m*l) + l)) :
    N * l + l^2 ≤ 49 * (m * l + l^2) ∧ m * l + l^2 ≤ 49 * (N * l + l^2) := by
  have a := Real.sq_sqrt (mul_nonneg hm hl)
  have a0 := Real.sqrt_nonneg (m*l)
  set x := √(m*l)
  have b1 : 6 * x ≤ 3*m + 3*l := by nlinarith [sq_nonneg (m-l)]
  have b2 : 6 * x ≤ m/2 + 18*l := by nlinarith [sq_nonneg (m/2-18*l)]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have c1 := mul_le_mul_of_nonneg_right (show N ≤ 4*m + 9*l by linarith) hl
  have c2 := mul_le_mul_of_nonneg_right (show m ≤ 2*N + 48*l by linarith) hl
  have c3 := mul_nonneg hm hl
  have c4 := mul_nonneg hN hl
  constructor <;> nlinarith [sq_nonneg l]

theorem pay_eq (hn : 0 < n) (m : ℕ × ℕ → ℝ) (i : ℕ × ℕ) :
    pay m n i = 2^i.1 / n^2 * (n * m i * Real.log n + Real.log n^2) := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [pay]; field_simp

/-- One interval on the good event. -/
theorem good_cell (hn : 0 < n) {p q : ℕ × ℕ → ℝ} {i : ℕ × ℕ} (hp : 0 ≤ p i) (hq : q i = q (low i) + q (high i)) (h1 : 0 ≤ q (low i))
    (h2 : 0 ≤ q (high i)) (c0 : Close n (p i) (q i)) (c1 : Close n (p (low i)) (q (low i)))
    (c2 : Close n (p (high i)) (q (high i))) : (haar p i - haar q i)^2 ≤ 288 * pay q n i ∧
      pay p n i ≤ 49 * pay q n i ∧ pay q n i ≤ 49 * pay p n i := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hc : (0:ℝ) ≤ 2^i.1 / n^2 := by positivity
  have hq0 : 0 ≤ q i := by rw [hq]; exact add_nonneg h1 h2
  have g := good_halves hl (mul_nonneg hn0.le h1) (mul_nonneg hn0.le h2) c1 c2
  rw [← mul_add, ← hq] at g
  obtain ⟨g1, g2⟩ := good_count hl (mul_nonneg hn0.le hq0) (mul_nonneg hn0.le hp) c0
  rw [pay_eq hn, pay_eq hn]
  refine ⟨?_, ?_, ?_⟩
  · have e : (haar p i - haar q i)^2 = 2^i.1 / n^2 *
        ((n * p (high i) - n * q (high i)) - (n * p (low i) - n * q (low i)))^2 := by
      have s : √(2^i.1 : ℝ)^2 = 2^i.1 := Real.sq_sqrt (by positivity)
      rw [haar, haar, ← mul_sub, mul_pow, s]; field_simp; ring
    rw [e]; linarith [mul_le_mul_of_nonneg_left g hc]
  · linarith [mul_le_mul_of_nonneg_left g1 hc]
  · linarith [mul_le_mul_of_nonneg_left g2 hc]

theorem pay_nonneg {m : ℕ × ℕ → ℝ} {i : ℕ × ℕ} (h : 0 ≤ m i) : 0 ≤ pay m n i := by
  have := Real.log_natCast_nonneg n
  unfold pay; positivity

/-- **Comparison.** S is best for the sample, T is any tree. Here b and v are the true coefficients and prices. -/
theorem compare {lam : ℝ} (hlam : 60000 ≤ lam) {p q : ℕ × ℕ → ℝ} {S T : Finset (ℕ × ℕ)}
    (good : ∀ i ∈ S ∪ T, (haar p i - haar q i)^2 ≤ 288 * pay q n i ∧ pay p n i ≤ 49 * pay q n i ∧
      pay q n i ≤ 49 * pay p n i) (v0 : ∀ i ∈ S ∪ T, 0 ≤ pay q n i)
    (best : score lam p n T ≤ score lam p n S) {W : ℝ} (hW : ∑ i ∈ S \ T, haar q i^2 ≤ W - ∑ i ∈ T, haar q i^2) :
    W - ∑ i ∈ S, haar q i^2 + ∑ i ∈ S, (haar p i - haar q i)^2 ≤
      100 * lam * (W - ∑ i ∈ T, haar q i^2 + ∑ i ∈ T, pay q n i) := by
  have split (g : ℕ × ℕ → ℝ) : ∑ i ∈ S, g i = ∑ i ∈ S ∩ T, g i + ∑ i ∈ S \ T, g i :=
    (Finset.sum_inter_add_sum_sdiff S T g).symm
  have split' (g : ℕ × ℕ → ℝ) : ∑ i ∈ T, g i = ∑ i ∈ S ∩ T, g i + ∑ i ∈ T \ S, g i := by
    rw [Finset.inter_comm]; exact (Finset.sum_inter_add_sum_sdiff T S g).symm
  have mS : ∀ i ∈ S, i ∈ S ∪ T := fun i h => Finset.mem_union_left _ h
  have mT : ∀ i ∈ T, i ∈ S ∪ T := fun i h => Finset.mem_union_right _ h
  -- the terms of the two differences
  have h1 : ∑ i ∈ S \ T, (1/49 * lam * pay q n i - 2 * haar q i^2 - 576 * pay q n i) ≤
      -∑ i ∈ S \ T, (haar p i^2 - lam * pay p n i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨g1, g2, g3⟩ := good i (mS i (Finset.mem_sdiff.mp hi).1)
    have := mul_le_mul_of_nonneg_left g3 (show 0 ≤ lam by linarith)
    nlinarith [sq_nonneg (haar p i - 2 * haar q i)]
  have h2 : -∑ i ∈ T \ S, (haar p i^2 - lam * pay p n i) ≤
      ∑ i ∈ T \ S, (49 * lam * pay q n i - 1/2 * haar q i^2 + 288 * pay q n i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨g1, g2, g3⟩ := good i (mT i (Finset.mem_sdiff.mp hi).1)
    have := mul_le_mul_of_nonneg_left g2 (show 0 ≤ lam by linarith)
    nlinarith [sq_nonneg (2 * haar p i - haar q i)]
  have h3 : ∑ i ∈ S, (haar p i - haar q i)^2 ≤ 288 * ∑ i ∈ S, pay q n i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (good i (mS i hi)).1
  rw [score, score, split, split'] at best
  rw [split (fun i => pay q n i)] at h3
  rw [split (fun i => haar q i^2)]
  rw [split' (fun i => haar q i^2)] at hW ⊢
  rw [split' (fun i => pay q n i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2 best
  have a1 : 0 ≤ ∑ i ∈ S ∩ T, pay q n i := Finset.sum_nonneg fun i hi => v0 i (mS i (Finset.mem_inter.mp hi).1)
  have a2 : 0 ≤ ∑ i ∈ S \ T, pay q n i := Finset.sum_nonneg fun i hi => v0 i (mS i (Finset.mem_sdiff.mp hi).1)
  have a3 : 0 ≤ ∑ i ∈ T \ S, pay q n i := Finset.sum_nonneg fun i hi => v0 i (mT i (Finset.mem_sdiff.mp hi).1)
  have a4 : 0 ≤ ∑ i ∈ S \ T, haar q i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ i ∈ S ∩ T, pay q n i = V at *
  generalize ∑ i ∈ S \ T, pay q n i = VD at *
  generalize ∑ i ∈ T \ S, pay q n i = VE at *
  generalize ∑ i ∈ S \ T, haar q i^2 = BD at *
  generalize ∑ i ∈ T \ S, haar q i^2 = BE at *
  generalize ∑ i ∈ S ∩ T, haar q i^2 = B at *
  have b1 := mul_le_mul_of_nonneg_right hlam a1
  have b2 := mul_le_mul_of_nonneg_right hlam a2
  have b3 := mul_le_mul_of_nonneg_right hlam a3
  have b4 := mul_le_mul_of_nonneg_right hlam (show 0 ≤ W - (B + BE) by linarith)
  nlinarith

end OracleCount.PrunedTree
