import MenuOrder.Fresh

/-! # The new noise in a calm window

At level m the blocks have 16^m cells and X is calm, that is, the noise of both blocks is at most
A 8^m. `fresh_noise` gives all moments of the new noise. It follows that k is not flagged with
probability 1/2 (`good_half`) and that level m-1 is seldom wild (`wild_le`). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {a b c d k m : ℕ} {A : ℝ}

theorem lsum (X : Fin n → ℝ) (N k R : ℕ) : ∑ l ∈ lblock k R, noi f X N l =
    dev f X (gp N (k-R)) (gp N k) / nu n N := by
  rw [lblock, Finset.sum_Ico_eq_sub _ (Nat.sub_le k R)]; exact psum_noi_sub X N (Nat.sub_le k R)

theorem rsum (X : Fin n → ℝ) (N k R : ℕ) : ∑ l ∈ rblock k R, noi f X N l =
    dev f X (gp N k) (gp N (k+R)) / nu n N := by
  rw [rblock, Finset.sum_Ico_eq_sub _ (Nat.le_add_right k R)]
  exact psum_noi_sub X N (Nat.le_add_right k R)

variable (w : Window f f' σ n N k (16^m)) (hA : 0 ≤ A) (hm : 1 ≤ m) {X : Fin n → ℝ}
  (hX : noi f X N ∈ calmL A k m)
include w hA hm hX

theorem fresh_noise (hcd : (c = k-16^m ∧ k = d) ∨ (k = c ∧ d = k+16^m)) (ha : c ≤ a) (hab : a < b)
    (hb : b ≤ d) : ∃ (S : (Fin n → ℝ × ℝ) → ℝ) (δ : ℝ), Measurable S ∧
      (∀ φ : ℝ → ℝ, Continuous φ → Integrable (fun Y => φ (S Y)) (freshLaw f n N k (16^m))) ∧
      |δ| ≤ 5/4 * (((b:ℝ) - a)/2^m) * A ∧
      (∀ p : ℕ, p ≠ 0 → ∫ Y, S Y ^ (2*p) ∂freshLaw f n N k (16^m) ≤
        (2*p).factorial * 3 * ((wid σ * (top f' + A)) * ((b:ℝ) - a))^p) ∧
      ∀ Y, Inside N k (16^m) Y → psum (noi f (fresh N k (16^m) X Y) N) b -
        psum (noi f (fresh N k (16^m) X Y) N) a = S Y + δ := by
  have hprob := w.fresh_prob
  obtain ⟨S, θ, v, hS, hv, hθ, hθR, hvle, hY⟩ := fresh_dev w hcd ha hab.le hb X
  have hν := nu_pos w.n_pos w.cells
  have hν1 := nu_wide w.cells w.many
  have hq := wid_ge σ
  have hν2 := nu_sq n N
  have hN' : (0:ℝ) < N := by exact_mod_cast w.cells
  have hw := len_pos hab
  have hw1 : 1 ≤ (b:ℝ) - a := by
    have : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hbN : b ≤ N := by have := w.left; have := w.right; omega
  set W := (b:ℝ) - a with hW
  set D := dev f X (gp N c) (gp N d) with hDdef
  have hD : |D| ≤ nu n N * (A*8^m) := by
    have h1 : |D / nu n N| ≤ A*8^m := by
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← lsum]; exact hX.1
      · rw [← rsum]; exact hX.2
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν] at h1
    linarith
  have e16 : ((16^m : ℕ):ℝ) = 2^m * 8^m := by push_cast; rw [← mul_pow]; norm_num
  have h2m : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
  have h8 : (0:ℝ) < 8^m := by positivity
  rw [e16] at hθR
  have hθ8 : θ * 8^m ≤ 5/4 * (W/2^m) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc θ * 8^m * 2^m = θ * (2^m*8^m) := by ring
      _ ≤ _ := hθR
  have hδ : θ * |D| ≤ nu n N * (5/4 * (W/2^m) * A) := by
    calc θ * |D| ≤ θ * (nu n N * (A*8^m)) := mul_le_mul_of_nonneg_left hD hθ
      _ = nu n N * (θ * 8^m * A) := by ring
      _ ≤ _ := by gcongr
  set K := wid σ * (top f' + A) with hK
  have htop := top_ge f'
  have hK1 : 1 ≤ nu n N ^ 2 * K := by
    rw [hK, ← mul_assoc]; exact one_le_mul_of_one_le_of_one_le hν1 (by linarith)
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKw : 1 ≤ nu n N ^ 2 * (K * W) := by
    rw [← mul_assoc]; exact one_le_mul_of_one_le_of_one_le hK1 hw1
  have hvK : v ≤ nu n N ^ 2 * (K * W) := by
    have h1 := cmean_le w.dens w.cells hab hbN
    rw [cmean, div_le_iff₀ hw] at h1
    have h2 : n * (prim f (gp N b) - prim f (gp N a)) ≤ nu n N ^ 2 * (top f' * W) := by
      rw [hν2, div_mul_eq_mul_div, le_div_iff₀ hN']
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have h3 : 5/4 * (W/2^m) * A ≤ W * A := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : nu n N * (5/4 * (W/2^m) * A) ≤ nu n N ^ 2 * wid σ * (W * A) := by
      have : nu n N ≤ nu n N ^ 2 * wid σ := by
        rcases le_total (nu n N) 1 with h | h
        · linarith
        · have := mul_le_mul_of_nonneg_left hq (sq_nonneg (nu n N))
          nlinarith
      exact mul_le_mul this h3 (by positivity) (by positivity)
    calc v ≤ _ := hvle
      _ ≤ nu n N ^ 2 * (wid σ * (top f' * W)) + nu n N ^ 2 * wid σ * (W * A) := by
          have : nu n N ^ 2 * (top f' * W) ≤ nu n N ^ 2 * (wid σ * (top f' * W)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact le_mul_of_one_le_left (by positivity) hq
          linarith
      _ = _ := by rw [hK]; ring
  refine ⟨fun Y => S Y / nu n N, θ * D / nu n N, hS.meas.div_const _, fun φ hφ =>
    hS.int (φ := fun y => φ (y / nu n N)) (by fun_prop), ?_, fun p hp => ?_, fun Y hin => ?_⟩
  · rw [abs_div, abs_mul, abs_of_nonneg hθ, abs_of_pos hν, div_le_iff₀ hν]
    linarith
  · have hs : 0 < √(K*W) := Real.sqrt_pos.2 (by positivity)
    have hs2 : √(K*W) ^ 2 = K*W := Real.sq_sqrt (by positivity)
    have hs1 : 1/(nu n N * √(K*W)) ≤ 1 := (div_le_one (by positivity)).2
      (by
        refine (one_le_sq_iff₀ (by positivity)).1 ?_
        rw [mul_pow, hs2]; exact hKw)
    have hc : v * (1/(nu n N * √(K*W)))^2 ≤ 1 := by
      rw [div_pow, mul_pow, hs2, one_pow, mul_one_div, div_le_one (by positivity)]; exact hvK
    have h1 := hS.pow_le (s := 1/(nu n N * √(K*W))) (by positivity) hs1 hv hc hp
    have e : (1/(nu n N * √(K*W)))^(2*p) = 1/(nu n N^(2*p) * (K*W)^p) := by
      rw [div_pow, one_pow, mul_pow, pow_mul (√(K*W)), hs2]
    simp only [div_pow (S _)]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [e, div_div_eq_mul_div, div_one]
    have h3 : Real.exp 1 * (v * (1/(nu n N * √(K*W)))^2) ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h4 := mul_le_mul_of_nonneg_left hc (Real.exp_pos 1).le
      linarith
    calc _ ≤ (2*p).factorial * 3 * (nu n N^(2*p) * (K*W)^p) := by gcongr
      _ = _ := by ring
  · rw [psum_noi_sub _ N hab.le, hY Y hin]; ring

/-- One cell. -/
theorem fresh_cell {l : ℕ} (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) :
    ∃ (S : (Fin n → ℝ × ℝ) → ℝ) (δ : ℝ), Measurable S ∧
      (∀ φ : ℝ → ℝ, Continuous φ → Integrable (fun Y => φ (S Y)) (freshLaw f n N k (16^m))) ∧
      |δ| ≤ 5/8 * A ∧
      (∀ p : ℕ, p ≠ 0 → ∫ Y, S Y ^ (2*p) ∂freshLaw f n N k (16^m) ≤
        (2*p).factorial * 3 * (wid σ * (top f' + A))^p) ∧
      ∀ Y, Inside N k (16^m) Y → noi f (fresh N k (16^m) X Y) N l = S Y + δ := by
  rw [Finset.mem_Ico] at hl
  have e : (((l+1:ℕ):ℝ) - l) = 1 := by push_cast; ring
  have h2m : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
  have hd : 5/4 * ((1:ℝ)/2^m) * A ≤ 5/8 * A := by
    refine mul_le_mul_of_nonneg_right ?_ hA
    have : (1:ℝ)/2^m ≤ 1/2 := one_div_le_one_div_of_le two_pos h2m
    linarith
  have key : ∃ (S : (Fin n → ℝ × ℝ) → ℝ) (δ : ℝ), Measurable S ∧
      (∀ φ : ℝ → ℝ, Continuous φ → Integrable (fun Y => φ (S Y)) (freshLaw f n N k (16^m))) ∧
      |δ| ≤ 5/4 * ((((l+1:ℕ):ℝ) - l)/2^m) * A ∧
      (∀ p : ℕ, p ≠ 0 → ∫ Y, S Y ^ (2*p) ∂freshLaw f n N k (16^m) ≤
        (2*p).factorial * 3 * ((wid σ * (top f' + A)) * (((l+1:ℕ):ℝ) - l))^p) ∧
      ∀ Y, Inside N k (16^m) Y → psum (noi f (fresh N k (16^m) X Y) N) (l+1) -
        psum (noi f (fresh N k (16^m) X Y) N) l = S Y + δ := by
    rcases lt_or_ge l k with h | h
    · exact fresh_noise w hA hm hX (Or.inl ⟨rfl, rfl⟩) hl.1 l.lt_succ_self h
    · exact fresh_noise w hA hm hX (Or.inr ⟨rfl, rfl⟩) h l.lt_succ_self hl.2
  obtain ⟨S, δ, h1, h2, h3, h4, h5⟩ := key
  rw [e] at h3
  simp only [e, mul_one] at h4
  exact ⟨S, δ, h1, h2, h3.trans hd, h4, fun Y hY => by rw [cell_eq]; exact h5 Y hY⟩

end OracleCount.MenuOrder
