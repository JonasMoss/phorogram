module

public import GridH1.VisitCells

/-! # The sum over the cell sizes

The bound for visited cells of depth N in a set of share min(1, M 32^(-N)), summed over N, is a
constant times M^(1/10), because 1/8 > 1/10. -/

open Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem sum_eighth (k : ℕ) : ∑ i ∈ Finset.range k, (1/2:ℝ)^((i:ℝ)/8) ≤ 13 := by
  have h0 : (1/2:ℝ)^(1/8:ℝ) ≤ 12/13 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have h (i : ℕ) : (1/2:ℝ)^((i:ℝ)/8) ≤ (12/13)^i := by
    rw [show (i:ℝ)/8 = (1/8)*i by ring, rpow_mul (by norm_num), rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h0 i
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  have : (0:ℝ) ≤ (12/13)^k := by positivity
  linarith

/-- The sum over the cell sizes. -/
theorem sum_shares {M : ℝ} (hM : 0 < M) (Q : ℕ) :
    ∑ N ∈ Finset.range Q, √((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ) ≤ 19*M^(1/10:ℝ) := by
  let a := M^(1/5:ℝ)
  have ha : 0 < a := by positivity
  have ha5 : a^5 = M := by
    simp only [a]; rw [← rpow_natCast, ← rpow_mul hM.le]; norm_num
  have hsa : √a = M^(1/10:ℝ) := by
    simp only [a]; rw [sqrt_eq_rpow, ← rpow_mul hM.le]; norm_num
  rw [← hsa]
  have hex : ∃ N : ℕ, a ≤ 2^N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt a (show (1:ℝ) < 2 by norm_num)
    exact ⟨N, hN.le⟩
  classical
  let R := Nat.find hex
  have hR : a ≤ 2^R := Nat.find_spec hex
  have hle : ∑ N ∈ Finset.range Q, √((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ) ≤
      ∑ N ∈ Finset.range (R+Q), √((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun N _ _ => by positivity
  refine hle.trans ?_
  rw [Finset.sum_range_add]
  have h1 : ∑ N ∈ Finset.range R, √((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ) ≤ 6*√a := by
    refine (Finset.sum_le_sum (g := fun N => √((2:ℝ)^N)) fun N _ =>
      mul_le_of_le_one_right (sqrt_nonneg _)
        (rpow_le_one (by positivity) (min_le_left _ _) (by norm_num))).trans ?_
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0]; simp
    · have h2 : (2:ℝ)^(R-1) < a := not_le.mp (Nat.find_min hex (by omega : R-1 < R))
      have h3 : (2:ℝ)^R = 2*2^(R-1) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : √((2:ℝ)^R) ≤ 2*√a := by
        rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt ha.le, h3]; linarith
      linarith [geometric_sqrt R]
  have h2 : ∑ i ∈ Finset.range Q, √((2:ℝ)^(R+i))*(min 1 (M/32^(R+i)))^(1/8:ℝ) ≤ 13*√a := by
    have key (i : ℕ) : √((2:ℝ)^(R+i))*(min 1 (M/32^(R+i)))^(1/8:ℝ) ≤
        √a*(1/2:ℝ)^((i:ℝ)/8) := by
      set x : ℝ := 2^(R+i) with hx
      have hx0 : 0 < x := by positivity
      have hax : a*2^i ≤ x := by rw [hx, pow_add]; gcongr
      have e1 : M/32^(R+i) = (a/x)^5 := by
        rw [div_pow, ha5, hx, ← pow_mul, mul_comm (R+i) 5, pow_mul]; norm_num
      have h3 : (min 1 (M/32^(R+i)))^(1/8:ℝ) ≤ (a/x)^(5/8:ℝ) := by
        refine (rpow_le_rpow (by positivity) (min_le_right _ _) (by norm_num)).trans
          (le_of_eq ?_)
        rw [e1, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      have h4 : √x*(a/x)^(5/8:ℝ) = √a*(a/x)^(1/8:ℝ) := by
        have h5 : (a/x)^(5/8:ℝ) = √(a/x)*(a/x)^(1/8:ℝ) := by
          rw [sqrt_eq_rpow, ← rpow_add (by positivity)]; norm_num
        rw [h5, ← mul_assoc, ← sqrt_mul hx0.le, mul_div_cancel₀ _ hx0.ne']
      have h6 : a/x ≤ (1/2)^i := by
        rw [div_le_iff₀ hx0]
        calc a = (1/2)^i*(a*2^i) := by rw [mul_left_comm, ← mul_pow]; norm_num
          _ ≤ _ := by gcongr
      calc _ ≤ √x*(a/x)^(5/8:ℝ) := by gcongr
        _ = √a*(a/x)^(1/8:ℝ) := h4
        _ ≤ √a*((1/2:ℝ)^i)^(1/8:ℝ) := by gcongr
        _ = _ := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
    refine (Finset.sum_le_sum fun i _ => key i).trans ?_
    rw [← Finset.mul_sum, mul_comm 13]
    exact mul_le_mul_of_nonneg_left (sum_eighth Q) (sqrt_nonneg _)
  linarith

end OracleCount.GridH1
