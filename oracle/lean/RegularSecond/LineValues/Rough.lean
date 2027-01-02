module

public import RegularSecond.LineValues.Expand
public import RegularSecond.Values.Steps

/-! # The risk before a stage, and what a stage provides

Grids (h, a) have 1/h near N, and n is about 6N³/B with B the energy of the slope. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open Values (size size_bounds size_near)

variable {u u' g r T : ℝ → ℝ} {h a B δ p ρ : ℝ} {n N : ℕ} {R R' : ℝ → ℝ → ℝ}

/-- The scale of γ_n when m₀ is near N. -/
def scale (N : ℕ) : ℝ := √(N * log N) / N ^ 3

/-- 1/(nh) plus bias. The risk differs from it by a constant and by a negligible term. -/
def rough (u : ℝ → ℝ) (n : ℕ) (h a : ℝ) : ℝ := 1 / (n * h) + bias u h a

/-- Widths near 1/N. -/
def Win (N : ℕ) (h : ℝ) : Prop := 0 < h ∧ 10 * |1 / h - N| ≤ N

/-- The leading risk with n = 6N³/B. -/
def lead (B : ℝ) (N : ℕ) (h : ℝ) : ℝ := B / (12 * N ^ 2) * (2 / (N * h) + (N * h) ^ 2)

theorem Win.bounds (H : Win N h) : 0 < h ∧ 9 / 10 * (N:ℝ) ≤ 1 / h ∧
    1 / h ≤ 11 / 10 * N ∧ 10 / 11 ≤ N * h ∧ N * h ≤ 10 / 9 := by
  obtain ⟨hh, h1⟩ := H
  obtain ⟨h2, h3⟩ := abs_le.mp (show |1 / h - N| ≤ N / 10 by linarith)
  have a1 : 9 / 10 * (N:ℝ) ≤ 1 / h := by linarith
  have a2 : 1 / h ≤ 11 / 10 * N := by linarith
  refine ⟨hh, a1, a2, ?_, ?_⟩
  · rw [div_le_iff₀ hh] at a2; linarith
  · rw [le_div_iff₀ hh] at a1; linarith

theorem Win.le (H : Win N h) (hN : 0 < N) : h ≤ 10 / 9 / N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN']; linarith [(H.bounds).2.2.2.2]

theorem win_self (hN : 0 < N) : Win N (1 / N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  exact ⟨by positivity, by simp⟩

/-- Apart from a few cells, the risk is far above its value at (1/N, 0). -/
def Low (R : ℝ → ℝ → ℝ) (δ : ℝ) (N : ℕ) : Prop := ∃ S : Finset ℕ, log S.card ≤ δ * log N ∧
  ∀ h a, Win N h → (∀ m ∈ S, ¬((m:ℝ) ≤ 1 / h ∧ 1 / h < m + 1)) →
    R (1 / N) 0 + scale N / δ ≤ R h a

/-- $N^{1-δ}$ integers are equally good with origin 0, and no grid is better. -/
def High (R : ℝ → ℝ → ℝ) (δ : ℝ) (N : ℕ) : Prop := ∃ l : ℝ,
  (∀ h a, Win N h → l - δ * scale N ≤ R h a) ∧
  ∃ S : Finset ℕ, (N:ℝ) ^ (1 - δ) ≤ S.card ∧ ∀ m ∈ S, Win N (1 / m) ∧ R (1 / m) 0 ≤ l + δ * scale N

theorem scale_nonneg (N : ℕ) : 0 ≤ scale N := by unfold scale; positivity

theorem Low.robust (H : Low R δ N) (hδ : 0 < δ) (h1 : δ ≤ 1 / 2) (hN : 1 ≤ N)
    (h2 : ∀ h a, Win N h → R h a ≤ R' h a ∧ R' h a ≤ R h a + δ * scale N) : Low R' (2 * δ) N := by
  obtain ⟨S, h3, h4⟩ := H
  refine ⟨S, ?_, fun h a hw hS => ?_⟩
  · have : 0 ≤ δ * log (N:ℝ) := mul_nonneg hδ.le (log_nonneg (by exact_mod_cast hN))
    linarith
  · have b1 := h4 h a hw hS
    have b2 := (h2 h a hw).1
    have b3 := (h2 _ 0 (win_self hN)).2
    have b4 : δ * scale N + scale N / (2 * δ) ≤ scale N / δ := by
      have e : scale N / δ = scale N / (2 * δ) + 1 / (2 * δ) * scale N := by field_simp; ring
      rw [e, add_comm]
      have : δ ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_right this (scale_nonneg N)
      linarith
    linarith

theorem High.robust (H : High R δ N) (hδ : 0 < δ) (hN : 1 ≤ N)
    (h2 : ∀ h a, Win N h → R h a ≤ R' h a ∧ R' h a ≤ R h a + δ * scale N) : High R' (2 * δ) N := by
  obtain ⟨l, h3, S, h4, h5⟩ := H
  have := mul_nonneg hδ.le (scale_nonneg N)
  refine ⟨l, fun h a hw => ?_, S, le_trans ?_ h4, fun m hm => ⟨(h5 m hm).1, ?_⟩⟩
  · linarith [h3 h a hw, (h2 h a hw).1]
  · exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  · linarith [(h5 m hm).2, (h2 _ 0 (h5 m hm).1).2]

theorem Low.congr (H : Low R δ N) (hN : 0 < N) {K : ℝ} (h2 : ∀ h a, Win N h → R' h a = R h a + K) :
    Low R' δ N := by
  obtain ⟨S, h3, h4⟩ := H
  refine ⟨S, h3, fun h a hw hS => ?_⟩
  rw [h2 h a hw, h2 _ 0 (win_self hN)]
  linarith [h4 h a hw hS]

theorem lead_sub (hN : 0 < N) (hh : 0 < h) : lead B N h - B / (4 * N ^ 2) =
    B / (12 * N ^ 2) * ((N * h - 1) ^ 2 * (N * h + 2) / (N * h)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [lead]; field_simp; ring

theorem lead_ge (hB : 0 < B) (hN : 0 < N) (hh : 0 < h) : B / (4 * N ^ 2) ≤ lead B N h := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have := lead_sub (B := B) hN hh
  have h2 : 0 ≤ B / (12 * N ^ 2) * ((N * h - 1) ^ 2 * (N * h + 2) / (N * h)) := by positivity
  linarith

theorem lead_self (hN : 0 < N) : lead B N (1 / N) = B / (4 * N ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [lead]; field_simp; ring

/-- **The risk before the stage.** -/
theorem rough_base (H : Smooth u u') (hB : 0 < ∫ x, u' x ^ 2) : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (h a : ℝ), 2 ≤ N → Win N h →
      |rough u (size (∫ x, u' x ^ 2) N) h a - lead (∫ x, u' x ^ 2) N h| ≤ C / N ^ 3 := by
  obtain ⟨C, hC, hb⟩ := H.expansion
  set B := ∫ x, u' x ^ 2
  refine ⟨2 * C + B ^ 2, by positivity, fun N h a hN hw => ?_⟩
  have hN0 : 0 < N := by omega
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hh, w1, w2, w3, w4⟩ := hw.bounds
  obtain ⟨n1, n2⟩ := size_bounds hB hN0
  set n := size B N
  have hn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) n1
  have hhl := hw.le hN0
  have hh1 : h ≤ 1 := hhl.trans (by rw [div_le_one (by linarith)]; linarith)
  have t1 : |bias u h a - h ^ 2 / 12 * B| ≤ 2 * C / N ^ 3 := by
    refine (hb h a hh hh1).trans ?_
    calc _ ≤ C * (10 / 9 / N) ^ 3 := by gcongr
      _ = 1000 / 729 * (C / N ^ 3) := by ring
      _ ≤ 2 * (C / N ^ 3) := by gcongr; norm_num
      _ = _ := by ring
  have t2 : |1 / (n * h) - B / (6 * N ^ 3 * h)| ≤ B ^ 2 / N ^ 3 := by
    have e : 1 / (n * h) - B / (6 * N ^ 3 * h) =
        -(B / (6 * N ^ 3) * (1 / h) * ((n - 6 * (N:ℝ) ^ 3 / B) / n)) := by field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) hn.le))]
    calc _ ≤ B / (6 * N ^ 3) * (11 / 10 * N) * (1 / (6 * (N:ℝ) ^ 3 / B)) := by
          gcongr; linarith
      _ = 11 / 360 / N ^ 2 * (B ^ 2 / N ^ 3) := by field_simp; norm_num
      _ ≤ 1 * (B ^ 2 / N ^ 3) := by
        gcongr; rw [div_le_one (by positivity)]; nlinarith
      _ = _ := one_mul _
  have e : rough u n h a - lead B N h = (bias u h a - h ^ 2 / 12 * B) +
      (1 / (n * h) - B / (6 * N ^ 3 * h)) := by rw [rough, lead]; field_simp; ring
  rw [e, add_div]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- **Three parts that do not meet.** g is constant on [-1,ρ], r lives on [p,ρ/2] and T on [0,p/2]. -/
theorem bias_split (hg : Ev g) (hr : Ev r) (hT : Ev T) (hρ : ρ ≤ 1) (hpρ : p ≤ ρ / 2)
    {c : ℝ} (g0 : ∀ x ∈ Icc (-1) ρ, g x = c) (r0 : ∀ x ∉ Icc p (ρ / 2), r x = 0)
    (T0 : ∀ x ∉ Icc 0 (p / 2), T x = 0) (hh : 0 < h) (h1 : h < p / 2) (a : ℝ) :
    bias (fun x => g x + r x + T x) h a = bias g h a + bias r h a + bias T h a := by
  have hd (j : ℤ) {x y : ℝ} (hx : x ∈ cell h a j) (hy : y ∈ cell h a j) : |y - x| ≤ h :=
    mem_cell_near (a := a) hh (by rwa [(bin_eq_iff hh).mpr hx])
  rw [bias_add (hg.add hr) hT hh fun j => ?_, bias_add hg hr hh fun j => ?_]
  · by_cases hc : ∃ x ∈ cell h a j, r x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := hc
      have hx1 : x ∈ Icc p (ρ / 2) := by by_contra k; exact hx0 (r0 x k)
      refine .inl ⟨c, fun y hy => g0 y ?_⟩
      have := abs_le.mp (hd j hx hy)
      constructor <;> linarith [hx1.1, hx1.2]
    · push Not at hc
      exact .inr ⟨0, hc⟩
  · by_cases hc : ∃ x ∈ cell h a j, T x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := hc
      have hx1 : x ∈ Icc 0 (p / 2) := by by_contra k; exact hx0 (T0 x k)
      refine .inl ⟨c, fun y hy => ?_⟩
      have := abs_le.mp (hd j hx hy)
      rw [g0 y (by constructor <;> linarith [hx1.1, hx1.2]), r0 y fun k => ?_, add_zero]
      linarith [k.1, hx1.2]
    · push Not at hc
      exact .inr ⟨0, hc⟩

end OracleCount.RegularSecond.LineValues
