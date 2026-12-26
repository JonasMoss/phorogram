module

public import RegularSecond.LineValues.HighParts

/-! # The stage where $N^{1-δ}$ cells are equally good

One stage for both kinds of origin: with origin 0 an edge moves through each lens. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open Values (size size_bounds size_near)

variable {g g' : ℝ → ℝ} {δ ρ : ℝ}

/-- An error C/N³ is negligible. -/
theorem err_small {C : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 3 ≤ N) (h : (C / δ) ^ 2 ≤ N) :
    C / N ^ 3 ≤ δ * scale N := by
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ log (N:ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have h1 : C / δ ≤ √(N * log N) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [div_le_iff₀ hδ] at h1
  rw [scale, ← mul_div_assoc]
  gcongr; linarith

theorem card_cells {j s N : ℕ} (hδ : 0 < δ) (hj1 : (6:ℝ) ≤ j) (hs : s = ⌈3 / δ⌉₊ + 3)
    (hNR : (N:ℝ) = (j:ℝ) ^ s) : (N:ℝ) ^ (1 - δ) ≤ (j:ℝ) ^ (s - 3) := by
  rw [hNR, ← rpow_natCast, ← rpow_mul (by linarith), ← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le (by linarith) ?_
  have a2 : 3 / δ ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  rw [div_le_iff₀ hδ] at a2
  rw [Nat.cast_sub (by omega)]; push_cast; linarith

theorem top_cells {j N i : ℕ} (hj1 : (6:ℝ) ≤ j) (hN0 : 0 < N) (a1' : (j:ℝ) ^ 3 * i ≤ N) :
    Win N (1 / ((N + i : ℕ) : ℝ)) ∧
      |(j:ℝ) ^ 2 * (N * (1 / ((N + i : ℕ) : ℝ)) - 1)| ≤ 1 / 4 := by
  have p2 : (0:ℝ) < N := by exact_mod_cast hN0
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hm0 : (0:ℝ) < N + i := by linarith
  have b1 : 6 * ((j:ℝ) ^ 2 * i) ≤ j ^ 3 * i := by
    rw [show (j:ℝ) ^ 3 * i = j * (j ^ 2 * i) by ring]; gcongr
  have b2 : 36 * (i:ℝ) ≤ j ^ 2 * i := by gcongr; nlinarith
  push_cast
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [one_div_one_div, add_sub_cancel_left, abs_of_nonneg hi0]; linarith
  · have e : (j:ℝ) ^ 2 * (N * (1 / (N + i)) - 1) = -(j ^ 2 * i / (N + i)) := by field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hm0]
    linarith

theorem high_stage (H : Smooth g g') (hB : 0 < ∫ x, g' x ^ 2) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ), Stage (∫ x, g' x ^ 2) ρ δ r r' p N n ∧
      High (fun h a => rough g n h a + bias r h a) δ N := by
  obtain ⟨C₀, hC₀, hb⟩ := rough_base H hB
  obtain ⟨C, hC, hprof⟩ := exists_two
  set B := ∫ x, g' x ^ 2
  obtain ⟨s, hs⟩ : ∃ s, s = ⌈3 / δ⌉₊ + 3 := ⟨_, rfl⟩
  obtain ⟨j, e2⟩ := exists_nat_ge (6 + B * C ^ 2 / δ ^ 2 + 1 / δ + B / δ + 6 / ρ + (C₀ / δ) ^ 2)
  have q1 : 0 < B * C ^ 2 / δ ^ 2 := by positivity
  have q2 : 0 < 1 / δ := by positivity
  have q3 : 0 < B / δ := by positivity
  have q4 : 0 < 6 / ρ := by positivity
  have q5 : 0 < (C₀ / δ) ^ 2 := by positivity
  have hj6 : 6 ≤ j := by exact_mod_cast (by linarith : (6:ℝ) ≤ j)
  have hj1 : (6:ℝ) ≤ j := by linarith
  have p1 : (0:ℝ) < j := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = j ^ s := ⟨_, rfl⟩
  have hN3 : j ^ 3 ≤ N := hN ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hN3' : (j:ℝ) ^ 3 ≤ N := by exact_mod_cast hN3
  have hNR : (N:ℝ) = (j:ℝ) ^ s := by rw [hN]; push_cast; rfl
  have hjN : (j:ℝ) ≤ N := by rw [hNR]; exact le_self_pow₀ (by linarith) (by omega)
  have p2 : (0:ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast p2
  have hN6 : 6 ≤ N := by exact_mod_cast (by linarith : (6:ℝ) ≤ N)
  have hp : (0:ℝ) < j * N := by positivity
  set κ := √(B / (24 * N ^ 3 * j ^ 4)) with hκd
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ : κ ^ 2 = B / (24 * N ^ 3 * j ^ 4) := Real.sq_sqrt (by positivity)
  obtain ⟨θ, θ₁, θ₂, η, η₁, η₂, A1, A2⟩ := hprof (1 / (j:ℝ) ^ 2)
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
  have P : Pair C j θ θ₁ θ₂ η η₁ η₂ := ⟨hj6, A1, A2⟩
  have f2 := P.facts.2.1
  set p := ((j:ℝ) ^ 2 - 1) / (j * N) with hpd
  set q := (2 * (j:ℝ) ^ 2 + 1) / (j * N) with hqd
  have hq : q ≤ ρ / 2 := by
    have k1 : 6 / ρ ≤ j := by linarith
    rw [div_le_iff₀ hρ] at k1
    rw [hqd, div_le_iff₀ hp]
    have k2 : 3 * (j:ℝ) ^ 2 ≤ ρ / 2 * (j * j ^ 3) := by
      have : 0 ≤ (j:ℝ) ^ 2 * ((ρ * j) * j - 6) :=
        mul_nonneg (by positivity) (by nlinarith)
      nlinarith
    calc _ ≤ 3 * (j:ℝ) ^ 2 := by linarith
      _ ≤ _ := k2
      _ ≤ _ := by gcongr
  have hpq : p ≤ q := by rw [hpd, hqd]; gcongr ?_ / _; linarith
  have hfine : 5 / (N:ℝ) ≤ p := by
    rw [hpd, div_le_div_iff₀ p2 hp]; nlinarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hfine
  have sup {α β : ℝ → ℝ} (h1 : ∀ w, 1 < |w| → α w = 0) (h2 : ∀ w, 1 < |w| → β w = 0) (x : ℝ)
      (hx : x ∉ Icc p (ρ / 2)) : two α β j (LineValues.pos j N x) = 0 :=
    P.supp hN0 h1 h2 fun hc => hx ⟨hc.1, hc.2.trans hq⟩
  let φ : ℝ → ℝ := fun x => κ * two θ η j (LineValues.pos j N x)
  let r : ℝ → ℝ := fun x => κ * (j * N) * two θ₁ η₁ j (LineValues.pos j N x)
  let r' : ℝ → ℝ := fun x => κ * (j * N) * (j * N) * two θ₂ η₂ j (LineValues.pos j N x)
  have hr : Smooth r r' := P.smooth hN0 hC.le hκ0.le
  have hφ (x : ℝ) : HasDerivAt φ (r x) x := deriv_two A1.d1 A2.d1 κ j N x
  have r0 (x : ℝ) (hx : x ∉ Icc p (ρ / 2)) : r x = 0 := by
    simp only [r]; rw [sup (fun w h => (A1.z1 w h).1) (fun w h => (A2.z1 w h).1) x hx, mul_zero]
  have φ0 (x : ℝ) (hx : x ∉ Icc p (ρ / 2)) : φ x = 0 := by
    simp only [φ]; rw [sup (fun w h => A1.z w h.le) (fun w h => A2.z w h.le) x hx, mul_zero]
  have far (x : ℝ) (hx : ρ / 2 < |x|) : x ∉ Icc p (ρ / 2) := fun hc => by
    rw [abs_of_nonneg (hp0.le.trans hc.1)] at hx; linarith [hc.2]
  have hBC : B * C ^ 2 ≤ δ ^ 2 * j := by
    have : B * C ^ 2 / δ ^ 2 ≤ j := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  refine ⟨r, r', p, N, size B N, ⟨hr, mean_zero hφ hr.cont (R := ρ / 2) (fun x hx => φ0 x (far x hx))
    fun x hx => r0 x (far x hx), r0, hp0, hpq.trans hq, fun x => ?_, ?_, by omega, by linarith, ?_,
    Nat.ceil_pos.mpr (by positivity), ?_⟩, ?_⟩
  · have b : |two θ₁ η₁ j (LineValues.pos j N x)| ≤ 2 * C := by
      have k1 := A1.b1 (LineValues.pos j N x)
      have k2 := A2.b1 (LineValues.pos j N x - j ^ 2)
      rw [two]; exact (abs_add_le _ _).trans (by linarith)
    simp only [r]
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    refine le_of_sq_le_sq ?_ hδ.le
    calc _ = κ ^ 2 * (j * N) ^ 2 * (4 * C ^ 2) := by ring
      _ = B * C ^ 2 / (6 * N * j ^ 2) := by rw [hκ]; field_simp; norm_num
      _ ≤ δ ^ 2 * j / (6 * N * j ^ 2) := by gcongr
      _ ≤ δ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (j:ℝ) ≤ 6 * N * j ^ 2 := by nlinarith
        nlinarith [pow_pos hδ 2]
  · refine (P.energy hN0).trans ?_
    calc _ = B * C ^ 2 / (3 * j) := by rw [hκ]; field_simp; norm_num
      _ ≤ δ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 < δ ^ 2 * j := by positivity
        linarith
  · have e : 10 / 9 / (N:ℝ) = 2 / 9 * (5 / N) := by ring
    rw [e]; linarith
  · refine (size_near hB hN0).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : B / δ ≤ N := by linarith
    rw [div_le_iff₀ hδ] at this
    nlinarith
  -- the risk
  set K := ∫ x, r x ^ 2
  set l := B / (12 * N ^ 2) * (3 - 16 / (j:ℝ) ^ 4) + K
  have err : C₀ / N ^ 3 ≤ δ * scale N := err_small hδ (by omega) (by linarith)
  have main (h a : ℝ) (hw : Win N h) : |rough g (size B N) h a + bias r h a - (l + 2 * κ ^ 2 *
      (gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * h - 1)) -
        ∑' k : ℤ, two θ η j (LineValues.pos j N (a + k * h)) ^ 2) / h)| ≤ δ * scale N := by
    obtain ⟨hh, w1, w2, w3, w4⟩ := hw.bounds
    have t1 := hb N h a (by omega) hw
    have t2 := bias_deriv (a := a) hh hφ hr.cont (R := ρ / 2) fun x hx => r0 x (far x hx)
    have t3 := tsum_diff_sq (t := fun k : ℤ => φ (a + k * h))
      (summable_edges hh a (F := fun x => φ x ^ 2) (R := ρ / 2) fun x hx => by
        simp only [φ0 x (far x hx)]; norm_num) fun k => by
          simp only [φ]
          rw [mul_mul_mul_comm, P.neighbour w3 w4 a k, mul_zero]
    push_cast at t3
    have t4 : ∑' k : ℤ, φ (a + k * h) ^ 2 =
        κ ^ 2 * ∑' k : ℤ, two θ η j (LineValues.pos j N (a + k * h)) ^ 2 := by
      rw [← tsum_mul_left]; congr 1; ext k; simp only [φ]; ring
    have t5 := lead_gap (B := B) hN0 (by omega : 0 < j) hh
    rw [← hκ] at t5
    rw [t3, t4] at t2
    refine le_trans (le_of_eq ?_) (t1.trans err)
    rw [t2, show (∫ x, r x ^ 2) = K from rfl]
    congr 1
    simp only [l]
    linear_combination t5
  refine ⟨l, fun h a hw => ?_, (Finset.range (j ^ (s - 3) + 1)).image fun i => N + i, ?_,
    fun m hm => ?_⟩
  · obtain ⟨hh, w1, w2, w3, w4⟩ := hw.bounds
    have a1 := (abs_le.mp (main h a hw)).1
    have a2 := P.sum_le w3 hh hN0 a
    have a3 : 0 ≤ 2 * κ ^ 2 * (gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * h - 1)) -
        ∑' k : ℤ, two θ η j (LineValues.pos j N (a + k * h)) ^ 2) / h :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hh.le
    linarith
  · rw [Finset.card_image_of_injective _ (add_right_injective N), Finset.card_range]
    have a1 := card_cells hδ hj1 hs hNR
    refine a1.trans ?_
    push_cast; linarith
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hi' : i ≤ j ^ (s - 3) := by have := Finset.mem_range.mp hi; omega
    have a1 : j ^ 3 * i ≤ N := by
      calc _ ≤ j ^ 3 * j ^ (s - 3) := Nat.mul_le_mul_left _ hi'
        _ = N := by rw [← pow_add, hN]; congr 1; omega
    obtain ⟨hw, hs⟩ := top_cells hj1 hN0 (by exact_mod_cast a1)
    refine ⟨hw, ?_⟩
    have a4 := P.sum_ge hw.1 hN0 hs
    have a5 := (abs_le.mp (main _ 0 hw)).2
    have a6 : 2 * κ ^ 2 * (gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * (1 / ((N + i : ℕ) : ℝ)) - 1)) -
        ∑' k : ℤ, two θ η j (LineValues.pos j N (0 + k * (1 / ((N + i : ℕ) : ℝ)))) ^ 2) /
          (1 / ((N + i : ℕ) : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        hw.1.le
    linarith

end OracleCount.RegularSecond.LineValues
