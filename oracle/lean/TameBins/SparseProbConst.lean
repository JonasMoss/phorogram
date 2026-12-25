module

public import TameBins.SparseProbFrame
import Mathlib.Tactic

/-!
# The sparse law, probability: the constants, and all count errors

The constants of section 1 of the note exist, `Large` holds for large `n` if `Y ≥ n^(9/10)`, and all
count errors are at most `4 n^(2/3)` with a high probability (P4).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

theorem decay_nonneg {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) : 0 ≤ decay δ u :=
  inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (by positivity)))

theorem decay_le {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) : decay δ u ≤ 6 * δ ^ 3 / u ^ 3 := by
  have h0 : 0 < u / δ := by positivity
  have h1 := Real.sum_le_exp_of_nonneg h0.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h2 : (u / δ) ^ 3 / 6 ≤ Real.exp (u / δ) - 1 := by nlinarith [sq_nonneg (u / δ)]
  refine (inv_anti₀ (by positivity) h2).trans_eq ?_
  field_simp

/-- The bounds (1.1) and (1.2) for all small `δ`. -/
theorem exists_delta {C ν μ : ℝ} (hC : 0 ≤ C) (hν : 0 < ν) (hμ : 0 < μ) :
    ∃ δ : ℝ, (0 < δ ∧ δ ≤ 1 / 2) ∧
      (∀ u, ν ≤ u → (C + 2 * u) ^ 2 * decay δ u ^ 2 + 2 * decay δ u * (3 * u + C + 1) ≤ μ / 2) ∧
      ∀ u, ν ≤ u → (C + 2 * u) ^ 2 * decay δ u + 2 * u ^ 2 * decay δ u ≤ ν := by
  set d := C / ν + 2
  set d' := 3 + (C + 1) / ν
  have hd : 0 < d := by positivity
  have hd' : 0 < d' := by positivity
  set L₁ := d ^ 2 * (6 / ν) * (6 / ν ^ 3) + 2 * d' * (6 / ν ^ 2)
  set L₂ := (d ^ 2 + 2) * (6 / ν)
  have hL₁ : 0 < L₁ := by positivity
  have hL₂ : 0 < L₂ := by positivity
  set δ := min (1 / 2) (min (μ / 2 / L₁) (ν / L₂))
  have hδ : 0 < δ := by positivity
  have h1 : δ ≤ 1 / 2 := min_le_left _ _
  have h2 : δ * L₁ ≤ μ / 2 := by
    rw [← le_div_iff₀ hL₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ * L₂ ≤ ν := by
    rw [← le_div_iff₀ hL₂]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h4 : δ ^ 3 ≤ δ := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ δ * 1 := by gcongr
      _ = δ := mul_one δ
  have fact : ∀ u, ν ≤ u → 0 ≤ decay δ u ∧ decay δ u ≤ 6 / ν ^ 3 ∧ u * decay δ u ≤ δ * (6 / ν ^ 2) ∧
      u ^ 2 * decay δ u ≤ δ * (6 / ν) := fun u hu => by
    have hu0 : 0 < u := hν.trans_le hu
    have h5 := decay_le hδ hu0
    have h6 : decay δ u ≤ 6 * δ / u ^ 3 := h5.trans (by gcongr)
    refine ⟨decay_nonneg hδ hu0.le, h6.trans ?_, ?_, ?_⟩
    · have : 6 * δ ≤ 6 := by linarith
      gcongr
    · calc u * decay δ u ≤ u * (6 * δ / u ^ 3) := by gcongr
        _ = δ * (6 / u ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    · calc u ^ 2 * decay δ u ≤ u ^ 2 * (6 * δ / u ^ 3) := by gcongr
        _ = δ * (6 / u) := by field_simp
        _ ≤ _ := by gcongr
  have lin : ∀ u, ν ≤ u → C + 2 * u ≤ d * u ∧ 3 * u + C + 1 ≤ d' * u := fun u hu => by
    have h5 : C ≤ C / ν * u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν]; gcongr
    have h6 : C + 1 ≤ (C + 1) / ν * u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν]; gcongr
    constructor
    · simp only [d]; linarith
    · simp only [d']; linarith
  refine ⟨δ, ⟨hδ, h1⟩, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨f0, f1, f2, f3⟩ := fact u hu
    obtain ⟨l1, l2⟩ := lin u hu
    have hu0 : 0 < u := hν.trans_le hu
    calc _ ≤ (d * u) ^ 2 * decay δ u ^ 2 + 2 * decay δ u * (d' * u) := by gcongr
      _ = d ^ 2 * (u ^ 2 * decay δ u) * decay δ u + 2 * d' * (u * decay δ u) := by ring
      _ ≤ d ^ 2 * (δ * (6 / ν)) * (6 / ν ^ 3) + 2 * d' * (δ * (6 / ν ^ 2)) := by gcongr
      _ = δ * L₁ := by simp only [L₁]; ring
      _ ≤ _ := h2
  · obtain ⟨f0, f1, f2, f3⟩ := fact u hu
    obtain ⟨l1, l2⟩ := lin u hu
    have hu0 : 0 < u := hν.trans_le hu
    calc _ ≤ (d * u) ^ 2 * decay δ u + 2 * u ^ 2 * decay δ u := by gcongr
      _ = (d ^ 2 + 2) * (u ^ 2 * decay δ u) := by ring
      _ ≤ (d ^ 2 + 2) * (δ * (6 / ν)) := by gcongr
      _ = δ * L₂ := by simp only [L₂]; ring
      _ ≤ _ := h3

/-- The constants of section 1 exist for every small `ε`. -/
theorem exists_constants {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 50) :
    ∃ (B M T K : ℕ) (μ₀ ν μ δ : ℝ), Constants ε B M T K μ₀ ν μ δ := by
  set c := ε ^ 4 / 24
  have hc : 0 < c := by positivity
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℕ, 1 ≤ B ∧ 36 * (2 / 3 : ℝ) ^ (B / 2 : ℝ) ≤ c := by
    have h1 := ((tendsto_rpow_atTop_of_base_lt_one (2 / 3 : ℝ) (by norm_num) (by norm_num)).comp
      (cast.atTop_div_const two_pos)).const_mul 36
    rw [mul_zero] at h1
    exact ((eventually_ge_atTop 1).and (h1.eventually (ge_mem_nhds hc))).exists
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈Real.exp (B + 3) * (3 / 2 : ℝ) ^ (B / 2 : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℕ, 4 * ((B + 3) * M) ≤ T ∧ 2 * Real.exp (-(T / 4 : ℝ)) ≤ c := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (cast.atTop_div_const (show (0 : ℝ) < 4 by norm_num))).const_mul 2
    rw [mul_zero] at h1
    exact ((eventually_ge_atTop _).and (h1.eventually (ge_mem_nhds hc))).exists
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 9 * (2 : ℝ)⁻¹ ^ K ≤ c := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul 9
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds hc)).exists
  set μ₀ := min (1 / 4) (c / (27 * T ^ 2 + 1))
  have hμ₀ : 0 < μ₀ := by positivity
  have hμ₁ : 27 * T ^ 2 * μ₀ ≤ c := by
    have h1 : μ₀ * (27 * T ^ 2 + 1) ≤ c := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  set ν := μ₀ / (2 * (K + 4 * T) + 6)
  have hν : 0 < ν := by positivity
  obtain ⟨δ, h1, h2, h3⟩ := exists_delta (C := K + 4 * T) (by positivity) hν
    (show 0 < ν / (T + 1) by positivity)
  exact ⟨B, M, T, K, μ₀, ν, ν / (T + 1), δ, ⟨hε, hε1⟩, ⟨hB1, hB⟩, hM, ⟨hT1, hT⟩, hK,
    ⟨hμ₀, min_le_left _ _, hμ₁⟩, rfl, rfl, h1,
    fun u hu => by have := h2 u hu; simpa only [add_assoc] using this, h3⟩

theorem const_pos {ε : ℝ} {B M T K : ℕ} {μ₀ ν μ δ : ℝ} (h : Constants ε B M T K μ₀ ν μ δ) :
    0 < ν ∧ 0 < μ := by
  have h1 := h.apart.1
  have h2 : 0 < ν := by rw [h.nu]; positivity
  exact ⟨h2, by rw [h.mu]; positivity⟩

/-! ### Large `n` -/

variable {Y : ℕ → ℝ}

theorem tendsto_length (hY : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) :
    Tendsto Y atTop atTop :=
  tendsto_atTop_mono' _ hY
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

theorem tendsto_decay (hY : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * decay δ (c * Y n)) atTop (𝓝 0) := by
  have h1 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6 * δ ^ 3 / c ^ 3)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [(tendsto_length hY).eventually_ge_atTop 0] with n hn
    exact mul_nonneg (sq_nonneg _) (decay_nonneg hδ (by positivity))
  · filter_upwards [hY, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    set x := (n : ℝ) ^ (9 / 10 : ℝ) with hx
    have hx0 : 0 < x := Real.rpow_pos_of_pos hn' _
    have hY0 : 0 < Y n := hx0.trans_le hn
    calc (n : ℝ) ^ 2 * decay δ (c * Y n) ≤ n ^ 2 * (6 * δ ^ 3 / (c * Y n) ^ 3) := by
          gcongr; exact decay_le hδ (by positivity)
      _ ≤ n ^ 2 * (6 * δ ^ 3 / (c * x) ^ 3) := by gcongr
      _ = 6 * δ ^ 3 / c ^ 3 * (n ^ 2 / x ^ 3) := by field_simp
      _ = _ := by
          congr 1
          change _ = (n : ℝ) ^ (-(7 / 10) : ℝ)
          rw [hx, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
            ← Real.rpow_sub hn']
          norm_num

theorem eventually_large (hY : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) {ε δ μ ν : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hμ : 0 < μ) (hν : 0 < ν) :
    ∀ᶠ n : ℕ in atTop, Large n ε δ μ ν (4 * (n : ℝ) ^ (2 / 3 : ℝ)) (Y n) := by
  have hT := tendsto_length hY
  have d1 := tendsto_decay hY hδ hε
  have d2 := tendsto_decay hY hδ (half_pos hε)
  have p1 := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 30 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hY, eventually_gt_atTop 0, d1.eventually (ge_mem_nhds (show 0 < min 1 (μ / 14) by
    positivity)), d1.eventually (ge_mem_nhds (show 0 < ν / 3 by positivity)),
    d2.eventually (ge_mem_nhds one_pos), p1.eventually_ge_atTop (24 / ε),
    hT.eventually_ge_atTop (δ / ε), hT.eventually_ge_atTop (12 / ε)] with n h1 h2 h3 h4 h5 h6 h7 h8
  have hn' : (0 : ℝ) < n := by exact_mod_cast h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hY0 : 0 < Y n := (Real.rpow_pos_of_pos hn' _).trans_le h1
  rw [div_le_iff₀ hε] at h7 h8
  have hρ := decay_nonneg hδ (show 0 ≤ ε * Y n by positivity)
  set ρ := decay δ (ε * Y n)
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_, by linarith, ?_⟩
  · have e : (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (7 / 30 : ℝ) := by
      rw [← Real.rpow_add hn']; norm_num
    have h9 : 24 / ε ≤ (n : ℝ) ^ (7 / 30 : ℝ) := h6
    rw [div_le_iff₀ hε] at h9
    have h10 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
    rw [e] at h1
    have h11 := mul_le_mul_of_nonneg_left h9 h10.le
    have h12 := mul_le_mul_of_nonneg_left h1 hε.le
    linarith
  · have e : ε * Y n / 2 = ε / 2 * Y n := by ring
    rw [e]
    have : 6 ≤ ε / 2 * Y n := by linarith
    nlinarith
  · have h9 := h3.trans (min_le_left _ _)
    have h10 := h3.trans (min_le_right _ _)
    have h11 : n * ρ ≤ n ^ 2 * ρ := by nlinarith [mul_nonneg hn'.le hρ]
    have h12 : ρ ≤ n * ρ := by nlinarith
    have h13 : 0 ≤ n * ρ := by positivity
    have h14 : (n * ρ) ^ 2 ≤ n * ρ := by nlinarith
    nlinarith
  · have h9 : 1 ≤ ε * Y n / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith [Real.add_one_le_exp (ε * Y n / δ)]

/-! ### All count errors -/

/-- **P4.** -/
theorem err_fail {f : ℝ → ℝ} (hf : Density f) {n : ℕ} (hn : 0 < n) (r₀ : ℝ) :
    (samples f n).real {X | ¬∀ a b, a < b → |n * sampleMass X a b -
      (place f n r₀ b - place f n r₀ a)| ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)} ≤
        2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * Real.exp (-2 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have := hf.tail
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x := (n : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hn' _
  have hx3 : x ^ 3 = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hx2 : (n : ℝ) ^ (2 / 3 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hN : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
  have hN1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have h := cdf_uniform hf n hN (ε := 1 / x) (by positivity)
  have e1 : -2 * (n : ℝ) * (1 / x) ^ 2 = -2 * x := by rw [← hx3]; field_simp
  rw [e1] at h
  rw [hx2, samples_eq_tail]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun X hX => ?_)).trans (h.trans ?_)
  · intro hgood
    refine hX fun a b hab => ?_
    have g1 := hgood a
    have g2 := hgood b
    have g3 := massErr_below hf hn X hab.le
    have g4 : (n : ℝ) * (1 / ⌈x⌉₊ + 1 / x) ≤ 2 * x ^ 2 := by
      have : 1 / (⌈x⌉₊ : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hN1
      calc _ ≤ (n : ℝ) * (1 / x + 1 / x) := by gcongr
        _ = _ := by rw [← hx3]; field_simp; ring
    have g5 : n * sampleMass X a b - (place f n r₀ b - place f n r₀ a) = n * massErr f X a b := by
      rw [massErr, prim_diff hf.integrable, place_eq hf, place_eq hf, ← hf.cdf_diff]; ring
    rw [g5, g3]
    refine (abs_sub _ _).trans ?_
    linarith
  · have h1 := (Nat.ceil_lt_add_one hx0.le).le
    gcongr

theorem err_tendsto : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) *
    Real.exp (-2 * (n : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h1.const_mul_atTop two_pos
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h2 |>.const_mul 2)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp, pow_one, pow_zero, one_mul, neg_mul]
  ring

end TameBins.Sparse.Prob
