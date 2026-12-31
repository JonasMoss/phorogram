module

public import JumpRisk.Weights.Near

/-! # The price of a tree

`cost_le`: for a tree with L pieces the price is at most 2L(K + 3 log(1+B)) plus a multiple of
P = 2^I, where B² = 2N/P³. The number t of a node of width w is at most a multiple of the variation
on the node, so its price is about log(1 + variation·√(Nw)). On a level the variations add up to at
most that of h. Above level I there are few nodes, and below it √(Nw) falls geometrically. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights

variable {h U : ℝ → ℝ} {c M a w η N K B P : ℝ}

theorem log_split {y Y : ℝ} (hy : 0 ≤ y) (hY : 0 < Y) :
    Real.log (1 + y) ≤ Real.log (1 + Y) + y / Y := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + Y))
  rw [Real.log_div (by linarith) (by linarith)] at h1
  have h2 : (1 + y) / (1 + Y) - 1 ≤ y / Y := by
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hY]
    nlinarith
  linarith

/-- The price of one number t. -/
theorem t_price (hN : 0 < N) (hw : 0 < w) (hNw : 1 ≤ N * w) {t V Q : ℝ} (ht : |t| ≤ V)
    (hQ : √(2 * N * w) ≤ Q) : |t| / noise N w ≤ V * Q := by
  have h1 : 1 / noise N w ≤ √(2 * N * w) := by
    rw [noise, one_div_one_div]; exact Real.sqrt_le_sqrt (by linarith)
  have := noise_pos hN.le hw.le
  rw [div_eq_mul_one_div]
  exact mul_le_mul ht (h1.trans hQ) (by positivity) ((abs_nonneg t).trans ht)

/-- **Small pieces.** -/
theorem cost_deep (s : Shape h U c M) (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) :
    ∀ (T : Tree) (d j : ℕ) (a w : ℝ), 0 ≤ a → 0 < w → a + w ≤ 1 → Fits (d+1) T → 2 ^ d ≤ N * w →
    √(2 * N * w) ≤ B * P * (3/4) ^ j →
    cost N K h T a w ≤ (2 * T.leaves - 1) * (K + 3 * Real.log (1 + B)) +
      12 * (3 / c * (U (a+w) - U a)) * P * (3/4) ^ j
  | T, d, j, a, w, ha, hw, h1, hf, hNw, hQ => by
    have hc := s.c0
    have hV := s.var_nonneg ha hw h1
    have hNw1 : 1 ≤ N * w := (one_le_pow₀ one_le_two).trans hNw
    have hn := noise_pos hN.le hw.le
    set V := 3 / c * (U (a+w) - U a) with hVd
    have hV0 : 0 ≤ V := by positivity
    have one : ∀ t : ℝ, |t| ≤ V → Real.log (1 + |t| / noise N w) ≤
        Real.log (1 + B) + V * P * (3/4) ^ j := fun t ht => by
      refine (log_split (by positivity) hB).trans (add_le_add_right ?_ _)
      rw [div_le_iff₀ hB]
      exact (t_price hN hw hNw1 ht hQ).trans_eq (by ring)
    match T, hf with
    | .leaf, _ =>
      have h2 := one _ ((tLeaf_le h a w).trans (s.tLine_abs ha hw h1))
      have : 0 ≤ V * P * (3/4) ^ j := by positivity
      simp only [cost, Tree.leaves, Nat.cast_one]
      linarith
    | .node l r, hf =>
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
        cases d with
        | zero => exact hf.1.elim
        | succ d => exact ⟨d, rfl⟩
      have h2 := one _ (s.tNode_abs ha hw h1)
      have hw2 : 2 ^ d ≤ N * (w/2) := by rw [pow_succ] at hNw; linarith
      have hQ' : √(2 * N * (w/2)) ≤ B * P * (3/4) ^ (j+1) := by
        have h3 : √(2 * N * (w/2)) ≤ 3/4 * √(2 * N * w) := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [mul_pos hN hw]
        rw [pow_succ]; linarith
      have l1 := cost_deep s hN hB hP l d (j+1) a (w/2) ha (half_pos hw) (by linarith) hf.1 hw2 hQ'
      have r1 := cost_deep s hN hB hP r d (j+1) (a + w/2) (w/2) (by linarith) (half_pos hw)
        (by linarith) hf.2 hw2 hQ'
      rw [show a + w/2 + w/2 = a + w by ring] at r1
      have e : 12 * (3 / c * (U (a + w/2) - U a)) * P * (3/4) ^ (j+1) +
          12 * (3 / c * (U (a+w) - U (a + w/2))) * P * (3/4) ^ (j+1) =
          9 * (V * P * (3/4) ^ j) := by rw [hVd]; ring
      simp only [cost, Tree.leaves, Nat.cast_add]
      linarith

/-- **Large pieces**, of width 2^m/P. -/
theorem cost_top (s : Shape h U c M) (hN : 0 < N) (hP : 0 < P) (hB : B = √(2 * N / P) / P) (m : ℕ) :
    ∀ (T : Tree) (d : ℕ) (a w : ℝ), 0 ≤ a → w * P = 2 ^ m → a + w ≤ 1 → Fits (d+1) T →
    2 ^ d ≤ N * w →
    cost N K h T a w ≤ (2 * T.leaves - 1) * (K + 3 * Real.log (1 + B)) +
      3 * (4 * 2 ^ m - 2 * m - 4) + 3 * (3 / c * (U (a+w) - U a)) * (6 * P - P / 2 ^ m) := by
  have hc := s.c0
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBP : B * P = √(2 * N / P) := by rw [hB]; field_simp
  induction m with
  | zero =>
    intro T d a w ha hw h1 hf hNw
    rw [pow_zero] at hw
    have hw0 : 0 < w := by by_contra h0; nlinarith
    have hV := s.var_nonneg ha hw0 h1
    have ew : w = 1 / P := by field_simp; exact hw
    have := cost_deep (K := K) s hN hB0 hP T d 0 a w ha hw0 h1 hf hNw (by
      rw [pow_zero, mul_one, hBP, ew]; exact le_of_eq (congrArg _ (by ring)))
    have h2 : 0 ≤ 3 / c * (U (a+w) - U a) * P := by positivity
    simp only [pow_zero, mul_one, Nat.cast_zero, div_one] at this ⊢
    linarith
  | succ m ih =>
    intro T d a w ha hw h1 hf hNw
    have hp : (0:ℝ) < 2 ^ (m+1) := by positivity
    have hw0 : 0 < w := by by_contra h0; nlinarith
    have hV := s.var_nonneg ha hw0 h1
    have hNw1 : 1 ≤ N * w := (one_le_pow₀ one_le_two).trans hNw
    have hn := noise_pos hN.le hw0.le
    set V := 3 / c * (U (a+w) - U a) with hVd
    have hV0 : 0 ≤ V := by positivity
    have hQ : √(2 * N * w) ≤ B * P * 2 ^ (m+1) := by
      have e : 2 * N * w = 2 * N / P * 2 ^ (m+1) := by rw [← hw]; field_simp
      rw [e, Real.sqrt_mul (by positivity), hBP]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left hp.le]
      exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
    have one : ∀ t : ℝ, |t| ≤ V → Real.log (1 + |t| / noise N w) ≤
        Real.log (1 + B) + 2 * (m+1 : ℕ) + V * (P / 2 ^ (m+1)) := fun t ht => by
      have h4 : (0:ℝ) < 4 ^ (m+1) := by positivity
      have h2 : Real.log (1 + B * 4 ^ (m+1)) ≤ Real.log (1 + B) + 2 * (m+1 : ℕ) := by
        have h3 : Real.log ((1 + B) * 4 ^ (m+1)) = Real.log (1 + B) + (m+1 : ℕ) * Real.log 4 := by
          rw [Real.log_mul (by positivity) h4.ne', Real.log_pow]
        have h5 : Real.log 4 ≤ 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have := Real.log_two_lt_d9
          push_cast; linarith
        have h6 : 1 + B * 4 ^ (m+1) ≤ (1 + B) * 4 ^ (m+1) := by
          have : (1:ℝ) ≤ 4 ^ (m+1) := one_le_pow₀ (by norm_num)
          linarith
        have h7 := Real.log_le_log (by positivity) h6
        have h8 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (m+1))
        linarith
      refine (log_split (by positivity) (by positivity : 0 < B * 4 ^ (m+1))).trans
        (add_le_add h2 ?_)
      rw [div_le_iff₀ (by positivity)]
      refine (t_price hN hw0 hNw1 ht hQ).trans_eq ?_
      rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]
      field_simp
    match T, hf with
    | .leaf, _ =>
      have h2 := one _ ((tLeaf_le h a w).trans (s.tLine_abs ha hw0 h1))
      have h3 : V * (P / 2 ^ (m+1)) ≤ V * P :=
        mul_le_mul_of_nonneg_left (div_le_self hP.le (one_le_pow₀ one_le_two)) hV0
      have h4 : (m:ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      have h5 : 0 ≤ V * P := by positivity
      have h6 : (m:ℝ) ≥ 0 := Nat.cast_nonneg m
      simp only [cost, Tree.leaves, Nat.cast_one, pow_succ] at h2 h3 ⊢
      push_cast at h2 ⊢
      nlinarith
    | .node l r, hf =>
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
        cases d with
        | zero => exact hf.1.elim
        | succ d => exact ⟨d, rfl⟩
      have h2 := one _ (s.tNode_abs ha hw0 h1)
      have hw2 : 2 ^ d ≤ N * (w/2) := by rw [pow_succ] at hNw; linarith
      have hw3 : w/2 * P = 2 ^ m := by rw [pow_succ] at hw; linarith
      have l1 := ih l d a (w/2) ha hw3 (by linarith) hf.1 hw2
      have r1 := ih r d (a + w/2) (w/2) (by linarith) hw3 (by linarith) hf.2 hw2
      rw [show a + w/2 + w/2 = a + w by ring] at r1
      have e : 3 * (3 / c * (U (a + w/2) - U a)) * (6 * P - P / 2 ^ m) +
          3 * (3 / c * (U (a+w) - U (a + w/2))) * (6 * P - P / 2 ^ m) =
          3 * V * (6 * P - P / 2 ^ m) := by rw [hVd]; ring
      have e2 : P / 2 ^ m = 2 * (P / 2 ^ (m+1)) := by rw [pow_succ]; field_simp
      rw [e2] at e l1 r1
      simp only [cost, Tree.leaves]
      push_cast at h2 ⊢
      rw [pow_succ] at *
      linarith

/-- **The price of a tree on (0,1].** -/
theorem cost_le (s : Shape h U c M) (hK : 0 ≤ K) {I d : ℕ} {T : Tree} (hf : Fits (d+1) T)
    (hN : 2 ^ d ≤ N) : cost N K h T 0 1 ≤
      2 * T.leaves * (K + 3 * Real.log (1 + √(2 * N / 2 ^ I) / 2 ^ I)) +
        (12 + 54 / c * (U 1 - U 0)) * 2 ^ I := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hc := s.c0
  have h2 := cost_top (K := K) s hN0 (by positivity : (0:ℝ) < 2 ^ I) rfl I T d 0 1 le_rfl (one_mul _)
    (by norm_num) hf (by simpa using hN)
  have hV := s.var_nonneg le_rfl one_pos (by norm_num)
  rw [zero_add] at h2 hV
  have h3 : 0 ≤ Real.log (1 + √(2 * N / 2 ^ I) / 2 ^ I) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h4 : 0 ≤ (I:ℝ) := Nat.cast_nonneg I
  have e : (54 / c * (U 1 - U 0)) * 2 ^ I = 3 * (3 / c * (U 1 - U 0)) * (6 * 2 ^ I) := by ring
  rw [div_self (by positivity)] at h2
  have h5 : 0 ≤ 3 / c * (U 1 - U 0) := by positivity
  rw [add_mul 12, e]
  nlinarith

end OracleCount.JumpRisk.Weights
