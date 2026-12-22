module

public import Count.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr

/-! Eliminate the unknown cell width and recover the summable increment
bound. The common constant L absorbs both counting constants, the test
entropy, the variance multiplier and any fixed number of extra levels. -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount

variable {L Q y r q J a w N : ℝ}

/-- The width cancels upon multiplying the energy estimate by the square
of the time-tube estimate. Sixth roots avoid fractional powers at zero. -/
theorem interpolate_cells (hL : 1 ≤ L) (hy : 1 ≤ y) (hJ : 1 ≤ J)
    (hq : 1 ≤ q) (hr : 0 < r) (hw : 0 < w) (hN : 0 ≤ N)
    (hE : N ≤ L * w / (r ^ 6) ^ 2)
    (hT : N ≤ L * q ^ 6 * y * J / √w) :
    N ≤ L * y * J * q ^ 4 / r ^ 4 := by
  have hL' : 0 < L := by linarith
  have hy' : 0 < y := by linarith
  have hJ' : 0 < J := by linarith
  have hq' : 0 < q := by linarith
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  calc
    N ^ 3 = N * N ^ 2 := by ring
    _ ≤ L * w / (r ^ 6) ^ 2 * (L * q ^ 6 * y * J / √w) ^ 2 :=
      mul_le_mul hE (pow_le_pow_left₀ hN hT 2) (by positivity) (by positivity)
    _ = L ^ 3 * y ^ 2 * J ^ 2 * q ^ 12 / r ^ 12 := by
      rw [div_pow, sq_sqrt hw.le]
      field_simp
    _ ≤ L ^ 3 * y ^ 3 * J ^ 3 * q ^ 12 / r ^ 12 := by gcongr <;> norm_num
    _ = _ := by ring

/-- For the deterministic list of length k record bounds before interpolation.
A depth with no active cells contributes zero. -/
structure CellBudget (L y Q : ℝ) (j k : ℕ) : Prop where
  byDepth : ∃ c : ℕ → ℕ, k = ∑ d ∈ Finset.range (2*j+5), c d ∧
    ∀ d < 2*j+5, ∃ w : ℝ, 0 < w ∧
      (c d : ℝ) ≤ L * w / ((1/2:ℝ)^j)^2 ∧
      (c d : ℝ) ≤ L * Q * y * (1 + (j:ℝ)) / √w

theorem CellBudget.length {j k : ℕ} (hc : CellBudget L y Q j k)
    (hL : 1 ≤ L) (hy : 1 ≤ y) (hq : 1 ≤ q) (hr : 0 < r) (hr1 : r ≤ 1)
    (hq6 : q ^ 6 = Q) (hr6 : r ^ 6 = (1/2:ℝ)^j) :
    (k:ℝ) + 1 ≤ 6 * L * y * (1 + (j:ℝ)) ^ 2 * q ^ 4 / r ^ 4 := by
  obtain ⟨c, hk, h⟩ := hc.byDepth
  let J := 1 + (j:ℝ)
  have hj : 1 ≤ J := by unfold J; simp
  let A := L * y * J * q^4 / r^4
  have ha : 1 ≤ A := by
    apply (le_div_iff₀ (by positivity : 0 < r^4)).mpr
    rw [one_mul]
    exact (pow_le_one₀ hr.le hr1).trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hy) hj) (one_le_pow₀ hq))
  have hb (d : ℕ) (hd : d ∈ Finset.range (2*j+5)) : (c d:ℝ) ≤ A := by
    obtain ⟨w, hw, hE, hT⟩ := h d (Finset.mem_range.mp hd)
    rw [← hr6] at hE
    rw [← hq6] at hT
    exact interpolate_cells hL hy hj hq hr hw (by positivity) hE hT
  have hs := Finset.sum_le_sum hb
  rw [hk, Nat.cast_sum]
  refine (add_le_add hs ha).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  calc
    _ = (2 * (j:ℝ) + 6) * A := by ring
    _ ≤ 6 * J * A := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold J
      linarith [Nat.cast_nonneg (α := ℝ) j]
    _ = _ := by unfold A J; ring

private lemma entropy_parameter {k D : ℝ} (hL : 1 ≤ L) (hy : 1 ≤ y) (hJ : 1 ≤ J)
    (hq : 1 ≤ q) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : D ≤ L) (hk : 0 ≤ k)
    (h : k + 1 ≤ 6 * L * y * J ^ 2 * q ^ 4 / r ^ 4) :
    y + (D + 2) * (k + 1) * (y + J) ≤ 40 * (L^2 * y^2 * J^3) * q^4 / r^4 := by
  have hL' : 0 < L := by linarith
  have hy' : 0 < y := by linarith
  have hJ' : 0 < J := by linarith
  have hq' : 0 < q := by linarith
  have h₁ : D + 2 ≤ 3 * L := by linarith
  have h₂ : y + J ≤ 2 * y * J := by nlinarith
  have h₄ : y ≤ 4 * (L^2 * y^2 * J^3) * q^4 / r^4 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ y * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) hy'.le
      _ = 1 * (1^2 * y^1 * 1^3) * 1^4 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  calc
    _ ≤ 4 * (L^2 * y^2 * J^3) * q^4 / r^4 +
        3 * L * (6 * L * y * J^2 * q^4 / r^4) * (2 * y * J) := by
        exact add_le_add h₄ (mul_le_mul (mul_le_mul h₁ h (by positivity) (by positivity))
          h₂ (by positivity) (by positivity))
    _ = _ := by ring

private theorem boundary_power {x v ε B : ℝ}
    (hL : 1 ≤ L) (hB : L ≤ B) (hq : 1 ≤ q) (hr : 0 < r) (hr1 : r ≤ 1)
    (he : ε ≤ L * r^6) (hx : 0 ≤ x) (hx' : x ≤ 40 * B * q^4 / r^4)
    (hv : v ≤ 3 * L * q^6 * r^6) :
    boundary ε v x ≤ 44 * L * B * q^5 * r := by
  have hL' : 0 < L := by linarith
  have hB' : 0 < B := by linarith
  have hq' : 0 < q := by linarith
  have hs : √(2 * v * x) ≤ 16 * L * B * q^5 * r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2 * (3 * L * q^6 * r^6) * (40 * B * q^4 / r^4) :=
        mul_le_mul (by gcongr) hx' hx (by positivity)
      _ = 240 * L * B * q^10 * r^2 := by field_simp; norm_num
      _ ≤ 256 * L^2 * B^2 * q^10 * r^2 := by
        have hLB := hL.trans hB
        have h₁ : L ≤ L^2 := by nlinarith
        have h₂ : B ≤ B^2 := by nlinarith
        gcongr; norm_num
      _ = _ := by ring
  have hl : 2 * ε * x / 3 ≤ 28 * L * B * q^5 * r := by
    calc
      _ ≤ 2 * (L * r^6) * (40 * B * q^4 / r^4) / 3 := by
        exact div_le_div_of_nonneg_right (mul_le_mul (by gcongr) hx' hx (by positivity))
          (by norm_num)
      _ = (80/3) * L * B * q^4 * r^2 := by field_simp; ring
      _ ≤ _ := by
        have hr' : r^2 ≤ r := by nlinarith
        gcongr <;> norm_num
  unfold boundary
  linarith only [hs, hl]

/-- Match the scale and powers in the dyadic increment estimate exactly. -/
theorem CellBudget.bernstein {j k : ℕ} {D V ε : ℝ} (hc : CellBudget L y Q j k)
    (hL : 1 ≤ L) (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hd : D ≤ L)
    (he : ε ≤ L * (1/2:ℝ)^j) (hv : V ≤ L * Q * (1/2:ℝ)^j) :
    boundary ε (2 * V + (1/2:ℝ)^j) (y + (D+2) * ((k:ℝ)+1) * (y+j+1)) ≤
      44 * L^3 * y^2 * Q^(5/6:ℝ) * (1 + (j:ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^j := by
  let q := Q^(1/6:ℝ)
  let r := ((1/2:ℝ)^(1/6:ℝ))^j
  let J := 1 + (j:ℝ)
  have hJ : 1 ≤ J := by unfold J; simp
  have hq : 1 ≤ q := Real.one_le_rpow hQ (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by positivity)
    (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
  have hQ' : 0 < Q := by linarith
  have hq6 : q ^ 6 = Q := by
    unfold q
    rw [← Real.rpow_mul_natCast hQ'.le]
    norm_num
  have hq5 : q ^ 5 = Q ^ (5/6:ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast hQ'.le]
    norm_num
  have hr6 : r ^ 6 = (1/2:ℝ)^j := by
    unfold r
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have hv' : 2 * V + (1/2:ℝ)^j ≤ 3 * L * q^6 * r^6 := by
    rw [hq6, hr6]
    have h := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hL hQ)
      (by positivity : 0 ≤ (1/2:ℝ)^j)
    linarith only [hv, h]
  have hx := entropy_parameter hL hy hJ hq hr hr1 hd (Nat.cast_nonneg k)
    (hc.length hL hy hq hr hr1 hq6 hr6)
  have hL' : 0 < L := by linarith
  have hy' : 0 < y := by linarith
  have hJ' : 0 < J := by linarith
  have hB : L ≤ L^2 * y^2 * J^3 := by
    calc
      L ≤ L^2 := by nlinarith
      _ ≤ _ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ))
  rw [show y + j + 1 = y + J by unfold J; ring]
  refine (boundary_power hL hB hq hr hr1 (by rwa [hr6]) (by positivity) hx hv').trans_eq ?_
  rw [hq5]
  unfold r J
  ring

end OracleCount
