module

public import TameBins.SureEnds
import Mathlib.Tactic

/-!
# The row of a critical end

`exists_row`: the shells up to the end of the row have `λ ≥ Λ`, and there are many of them. `row_sum`:
the sum of `λ^(2/3)` is bounded by the integral of the rate. `pole_mass`: beyond the row of a pole there
are many observations. `tail_mass`: the mass beyond the row is of the order of its length.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Sparse.Ends TameBins.Profile.Tails TameBins.Profile.Tails.CritRange TameBins.Total
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a Λ : ℝ} {n m N j p q : ℕ}

theorem vv_add (m j i : ℕ) : vv m (j + i) = vv m j + i * Real.log 2 := by
  unfold vv; push_cast; ring

theorem vv_zero_le (m j : ℕ) : vv m 0 ≤ vv m j := vv_mono (Nat.zero_le j)

/-- **The end of the row.** -/
theorem exists_row (h : Bal f e a) (hm : a ≤ vv m 0) (hΛ : 2 ≤ Λ) (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ N,
    1 ≤ N ∧ vv m N ≤ rowEnd (e.psi f) Λ (vv m 0) n ∧ rowEnd (e.psi f) Λ (vv m 0) n ≤ 2 * vv m N ∧
      Λ ≤ n * e.psi f (vv m N) ∧ (N : ℝ) ≤ 2 * rowEnd (e.psi f) Λ (vv m 0) n ∧
      32 * (B * Real.log n) ^ 2 < N := by
  set b := vv m 0 with hb
  have hb16 : 16 ≤ b := h.big.trans hm
  have hψ := h.crit.pos b hm
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl1 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have ev {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n :=
    tendsto_natCast_atTop_atTop.eventually h
  have e1 := ev ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
    (show 0 < 1 / (8 * (|B| + 1)) by positivity))
  set c := √(e.psi f b * b ^ 2 / Λ) with hc
  have hc0 : 0 < c := by positivity
  have e2 := ev (rpow_dom (show (1 / 4 : ℝ) < 1 / 2 by norm_num) 4 hc0)
  have e3 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (m + 2 : ℝ)
  have e4 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hψ |>.eventually_ge_atTop Λ
  filter_upwards [e1, e2, e3, e4, eventually_ge_atTop 1] with n e1 e2 e3 e4 hn
  simp only [Function.comp] at e3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  set U := rowEnd (e.psi f) Λ b n with hU
  have hbU : b ≤ U := le_stop _ _ _ _
  have hrow : 0 < CritRange.row (e.psi f) Λ b n := by
    by_contra h0
    have h1 := (h.from hm).stop_lt (by linarith : 0 < Λ) n
    rw [rowEnd, show CritRange.row (e.psi f) Λ b n = 0 by omega] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h1
    linarith
  have hstop : n * e.psi f U < Λ := by
    exact (h.from hm).stop_lt (by linarith : 0 < Λ) n
  set r := CritRange.row (e.psi f) Λ b n with hr
  have eU : U = b + r * (Real.log 2 / 2) := rfl
  set N := (r - 1) / 2 with hN
  have r1 : 2 * N < r := by omega
  have r2 : r ≤ 2 * N + 2 := by omega
  have r2' : (r : ℝ) ≤ 2 * N + 2 := by exact_mod_cast r2
  have r1' : 2 * (N : ℝ) + 1 ≤ r := by exact_mod_cast r1
  have eN : vv m N = b + N * Real.log 2 := by have := vv_add m 0 N; rwa [zero_add] at this
  have eb : b = m * Real.log 2 := by rw [hb, vv]; simp
  -- the row is long
  have hUn : c * (n : ℝ) ^ (1 / 2 : ℝ) ≤ U := by
    have h1 := h.ratio hm hbU
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at h1
    rw [← Real.sqrt_eq_rpow, hc, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ U ^ 2 := sq_nonneg U
    nlinarith [mul_le_mul_of_nonneg_right hstop.le h2, mul_le_mul_of_nonneg_left h1 hn'.le]
  have h5 : U ≤ 2 * (m + N) := by
    rw [eU, eb]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (1 : ℝ) ≤ m := by
      by_contra h0
      have : m = 0 := by
        have : (m : ℝ) < 1 := not_le.1 h0
        exact_mod_cast (Nat.lt_one_iff.1 (by exact_mod_cast this))
      rw [this] at eb; simp at eb; linarith
    nlinarith
  have h6 : (n : ℝ) ^ (1 / 4 : ℝ) + 2 ≤ N := by linarith
  have h7 : (1 : ℝ) ≤ N := by linarith [Real.rpow_nonneg hn'.le (1 / 4 : ℝ)]
  refine ⟨N, by exact_mod_cast h7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eN, eU]; nlinarith
  · rw [eN, eU]; nlinarith
  · have h8 := le_of_lt_row r1
    have : b + ((2 * N : ℕ) : ℝ) * step = vv m N := by
      rw [eN, step]; push_cast; ring
    rwa [this] at h8
  · rw [eU]; nlinarith
  · have h8 : |B| * |Real.log n| ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 8 := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at e1
      calc _ ≤ (|B| + 1) * (1 / (8 * (|B| + 1)) * (n : ℝ) ^ (1 / 8 : ℝ)) := by gcongr; linarith
        _ = _ := by field_simp
    have h9 : (B * Real.log n) ^ 2 ≤ ((n : ℝ) ^ (1 / 8 : ℝ) / 8) ^ 2 := by
      rw [← sq_abs, abs_mul]; exact pow_le_pow_left₀ (by positivity) h8 2
    have h10 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    rw [div_pow, h10] at h9
    linarith

/-- **The sum over the row.** -/
theorem Bal.row_sum (h : Bal f e a) (hm : a ≤ vv m 0) (n N : ℕ) :
    ∑ j ∈ Finset.range N, lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) ^ (2 / 3 : ℝ) ≤
      8 * ((n : ℝ) ^ (2 / 3 : ℝ) * ∫ u in vv m 0..vv m N, e.psi (rate f) u) := by
  have hl1 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hI {p q : ℕ} (hpq : p ≤ q) :
      IntervalIntegrable (e.psi (rate f)) volume (vv m p) (vv m q) :=
    (h.crit.cont.mono fun x hx => by
      rw [uIcc_of_le (vv_mono hpq)] at hx
      exact (hm.trans (vv_zero_le m p)).trans hx.1).intervalIntegrable
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hI (Nat.le_succ j),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : a ≤ vv m j := hm.trans (vv_zero_le m j)
  have hj16 : 16 ≤ vv m j := h.big.trans hj
  have hs : vv m (j + 1) = vv m j + Real.log 2 := by rw [vv_add]; simp
  have hψ := h.crit.pos _ hj
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have lower : ∀ u ∈ Icc (vv m j) (vv m (j + 1)), e.psi f (vv m j) ^ (2 / 3 : ℝ) / 4 ≤
      e.psi (rate f) u := by
    intro u hu
    have h1 := h.ratio hj hu.1
    have hu0 := h.crit.pos u (hj.trans hu.1)
    have h2 : u / vv m j ≤ 5 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hu.2]
    have h3 : (u / vv m j) ^ 2 ≤ 2 := by
      have : 0 ≤ u / vv m j := div_nonneg (by linarith [hu.1]) (by linarith)
      nlinarith
    have h4 : e.psi f (vv m j) ≤ 2 * e.psi f u := by nlinarith
    have h5 : e.psi f (vv m j) ^ (2 / 3 : ℝ) ≤ 2 * e.psi f u ^ (2 / 3 : ℝ) := by
      calc _ ≤ (2 * e.psi f u) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hψ.le h4 (by norm_num)
        _ = 2 ^ (2 / 3 : ℝ) * e.psi f u ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * e.psi f u ^ (2 / 3 : ℝ) := by
            gcongr
            exacts [by norm_num, by norm_num]
        _ = _ := by rw [Real.rpow_one]
    linarith [h.crit.lower u (hj.trans hu.1)]
  have h6 := intervalIntegral.integral_mono_on (vv_mono (m := m) (Nat.le_succ j)) intervalIntegrable_const
    (hI (Nat.le_succ j)) lower
  rw [intervalIntegral.integral_const, smul_eq_mul, hs, add_sub_cancel_left, ← hs] at h6
  have h7 := Real.rpow_le_rpow (by have := (h.lam_place hm n j).1; exact le_trans (mul_nonneg hn
    (h.crit.pos _ (hm.trans (vv_zero_le m _))).le) this) (h.lam_place hm n j).2
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  rw [Real.mul_rpow hn hψ.le] at h7
  refine h7.trans ?_
  have h8 : e.psi f (vv m j) ^ (2 / 3 : ℝ) ≤ 8 * ∫ u in vv m j..vv m (j + 1), e.psi (rate f) u := by
    have : 0 ≤ e.psi f (vv m j) ^ (2 / 3 : ℝ) := by positivity
    nlinarith
  calc _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (8 * ∫ u in vv m j..vv m (j + 1), e.psi (rate f) u) := by gcongr
    _ = _ := by ring

/-- The mass of shells from below. -/
theorem span_mass_ge {g : ℝ → ℝ} {J : ℤ} {k : Kind} (hg : Density g) (hs : Slow g (k.arm J)) (h : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, lam g n (place J k j) / 4 ≤
      mass g n (spanR J k p q) - mass g n (spanL J k p q) := by
  induction q, h using Nat.le_induction with
  | base => cases k <;> simp [spanL, spanR]
  | succ q h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have h1 := (Edge.Dense.shell_mass (n := n) hg hs (place_mem J k q) (two_place J k q)).1
    rw [← spanR_one] at h1
    rw [← spanL_one] at h1 ⊢
    cases k with
    | pole =>
      have e : spanL J .pole p q = spanR J .pole q (q + 1) := rfl
      have e1 : spanR J .pole p (q + 1) = spanR J .pole p q := rfl
      have e2 : spanL J .pole p (q + 1) = spanL J .pole q (q + 1) := rfl
      rw [e1, e2]; rw [e] at ih; linarith
    | tail =>
      have e : spanR J .tail p q = spanL J .tail q (q + 1) := rfl
      have e1 : spanL J .tail p (q + 1) = spanL J .tail p q := rfl
      have e2 : spanR J .tail p (q + 1) = spanR J .tail q (q + 1) := rfl
      rw [e1, e2]; rw [e] at ih; linarith

/-- **Beyond the row of a pole** there are at least `N / 8` expected observations. -/
theorem Bal.pole_mass (h : Bal f e a) (hm : a ≤ vv m 0) (hf : Density f) (hk : kd e = .pole) (hN : 1 ≤ N)
    (h2 : 2 ≤ n * e.psi f (vv m N)) :
    (N : ℝ) / 8 ≤ mass (vf f e.z e.σ) n (place (jd e m) .pole (N - 1)) := by
  have hg := view_density (z := e.z) e.dir hf
  have hs := h.slow hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := span_mass_ge (n := n) hg hs (show N ≤ 2 * N by omega)
  have ha : a ≤ vv m N := hm.trans (vv_zero_le m N)
  have h16 : 16 ≤ vv m N := h.big.trans ha
  have h3 : ∀ j ∈ Finset.Ico N (2 * N), 1 / 8 ≤
      lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) / 4 := by
    intro j hj
    obtain ⟨-, j2⟩ := Finset.mem_Ico.1 hj
    have h4 := h.ratio ha (vv_mono (m := m) (show N ≤ 2 * N by omega))
    have h5 : vv m (2 * N) / vv m N ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      unfold vv
      have := Real.log_nonneg one_le_two
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) this]
    have h6 : (vv m (2 * N) / vv m N) ^ 2 ≤ 4 := by
      have : 0 ≤ vv m (2 * N) / vv m N := div_nonneg (by linarith [vv_mono (m := m) (show N ≤ 2 * N by omega)]) (by linarith)
      nlinarith
    have h7 := h.crit.pos _ (hm.trans (vv_zero_le m (2 * N)))
    have h8 : e.psi f (vv m N) ≤ 4 * e.psi f (vv m (2 * N)) := by nlinarith
    have h9 : e.psi f (vv m (2 * N)) ≤ e.psi f (vv m (j + 1)) :=
      h.crit.antitone (hm.trans (vv_zero_le m _)) (hm.trans (vv_zero_le m _)) (vv_mono (by omega))
    have h10 := (h.lam_place hm n j).1
    have h11 : (n : ℝ) * e.psi f (vv m N) ≤ n * (4 * e.psi f (vv m (j + 1))) := by gcongr; linarith
    linarith
  have h4 := (Finset.sum_le_sum h3).trans h1
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N - N = N by omega, hk] at h4
  have h5 : spanR (jd e m) .pole N (2 * N) = place (jd e m) .pole (N - 1) := by
    simp only [spanR, place]; congr 1; omega
  have h6 : 0 ≤ mass (vf f e.z e.σ) n (spanL (jd e m) .pole N (2 * N)) := by
    have := Edge.mass_mono hg n (spanL_pos (J := jd e m) (k := .pole) (p := N) (q := 2 * N)).le
    simpa [mass] using this
  rw [h5] at h4; linarith

/-- **The mass beyond the row.** -/
theorem Bal.tail_mass (h : Bal f e a) (hm : a ≤ vv m 0) (hf : Density f) {U : ℝ} (n N : ℕ)
    (hU : vv m N ≤ U) (hU2 : U ≤ 2 * vv m N) (hs : n * e.psi f U ≤ Λ) :
    n * ∫ u in Ioi (vv m N), e.psi f u ≤ 16 * Λ * U := by
  have ha : a ≤ vv m N := hm.trans (vv_zero_le m N)
  set V := vv m N
  have hV : 16 ≤ V := h.big.trans ha
  have hV0 : 0 < V := by linarith
  have hψ := h.crit.pos V ha
  have h3 := tail_le (e := e) (c := V ^ (5 / 4 : ℝ) * e.psi f V) hf hV0
    (by norm_num : (1 : ℝ) < 5 / 4) fun u hu => by
      have hu0 : 0 < u := hV0.trans hu
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _), mul_comm]
      exact h.crit.anti ha (ha.trans (le_of_lt hu)) (le_of_lt hu)
  have h4 : V ^ (5 / 4 : ℝ) * V ^ (1 - 5 / 4 : ℝ) = V := by
    rw [← Real.rpow_add hV0]; norm_num
  have h5 : ∫ u in Ioi V, e.psi f u ≤ 4 * V * e.psi f V := by
    refine h3.trans (le_of_eq ?_)
    calc _ = 4 * (V ^ (5 / 4 : ℝ) * V ^ (1 - 5 / 4 : ℝ)) * e.psi f V := by norm_num; ring
      _ = _ := by rw [h4]
  have h6 := h.ratio ha hU
  have h7 : (U / V) ^ 2 ≤ 4 := by
    have h8 : U / V ≤ 2 := by rw [div_le_iff₀ hV0]; linarith
    have : 0 ≤ U / V := div_nonneg (by linarith) hV0.le
    nlinarith
  have h8 := h.crit.pos U (ha.trans hU)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h9 : (n : ℝ) * e.psi f V ≤ 4 * Λ := by
    calc _ ≤ (n : ℝ) * (e.psi f U * 4) := by gcongr; exact h6.trans (by gcongr)
      _ ≤ _ := by linarith
  calc _ ≤ (n : ℝ) * (4 * V * e.psi f V) := by gcongr
    _ = 4 * V * (n * e.psi f V) := by ring
    _ ≤ 4 * U * (4 * Λ) := by
        have : 0 ≤ U := hV0.le.trans hU
        gcongr
    _ = _ := by ring

end TameBins.Sure
