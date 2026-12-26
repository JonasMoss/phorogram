module

public import TameBins.SureBlocksMain
public import TameBins.EdgeDenseSlow
import Mathlib.Tactic

/-!
# The blocks of a dyadic shell

A shell `[T,2T]` with `λ = T n f(T)` is one zone with about `λ^(1/3)` units. If it is divided into `q`
equal parts, each part is a block of the size at most `3 λ^(2/3) / q` (`shell_part`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Zone (IsZone units unit logs unit_cube unit_pos units_eight)
open Edge (Slow lam)
open Edge.Dense (off shell_zone lam_eq)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {T φ s a b α β ρ x : ℝ}

theorem zone_sub (h : IsZone f φ s a b) (h1 : a ≤ α) (h2 : α < β) (h3 : β ≤ b) :
    IsZone f φ s α β := by
  have hs : Icc α β ⊆ Icc a b := Icc_subset_Icc h1 h3
  exact ⟨h2, h.slope_pos, fun x hx => h.low x (hs hx), fun x hx => h.top x (hs hx),
    h.slope.imp (fun h x hx y hy => h x (hs hx) y (hs hy)) fun h x hx y hy => h x (hs hx) y (hs hy)⟩

/-- **A part of a shell is a block.** -/
theorem shell_part (hf : Density f) (hs : Slow f I) (hn : 0 < n) (hT : T ∈ off I) (hT2 : 2 * T ∈ I)
    (hI : (law f).real I ≤ 1 / 2) {q : ℝ} (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hq' : 25 * (q * (n : ℝ) ^ ρ) ^ 3 ≤ lam f n T) (h1 : T ≤ α) (h2 : α + T / q ≤ 2 * T) :
    Blk f n ρ (f T) (f T / (5 * T)) α (α + T / q) ∧
      esize n (f T) (8 * (f T / (5 * T))) α (α + T / q) ≤ 3 * lam f n T ^ (2 / 3 : ℝ) / q := by
  have hT0 : 0 < T := hT.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hφ := hs.pos T hT.1 hT0
  have hZ := shell_zone hs hT hT2
  have q0 : 0 < q := by linarith
  have hlt : α < α + T / q := by have : 0 < T / q := by positivity
                                 linarith
  have hs0 := hZ.slope_pos
  have hu := unit_pos hn hφ hs0
  have hu3 := unit_cube hn hφ hs0
  set φ := f T
  set s := φ / (5 * T) with hsd
  set K := units n φ s T (2 * T) with hK
  set l := lam f n T with hl
  have eK : l = 25 * K ^ 3 := lam_eq hs hn hT hT2
  have K0 : 0 ≤ K := div_nonneg (by linarith) hu.le
  have eU : units n φ s α (α + T / q) = K / q := by
    rw [hK, units, units, show α + T / q - α = T / q by ring, show 2 * T - T = T by ring]
    field_simp
  have hp : 0 < (n : ℝ) ^ ρ := Real.rpow_pos_of_pos hn' _
  have hp1 : 1 ≤ (n : ℝ) ^ ρ := Real.one_le_rpow hn1 hρ
  have hKq : q * (n : ℝ) ^ ρ ≤ K := by
    refine (pow_le_pow_iff_left₀ (by positivity) K0 three_ne_zero).1 ?_
    linarith
  have hKn : (n : ℝ) ^ ρ ≤ K / q := by rw [le_div_iff₀ q0]; linarith
  have hKq1 : 1 ≤ K / q := hp1.trans hKn
  have K1 : 0 < K := by
    have : 0 < q * (n : ℝ) ^ ρ := by positivity
    linarith
  have l0 : 0 < l := by rw [eK]; positivity
  have hsub : Icc α (α + T / q) ⊆ I := (Icc_subset_Icc h1 h2).trans fun x hx =>
    hs.interval.out hT.1 hT2 hx
  have := hf.prob
  refine ⟨⟨zone_sub hZ h1 hlt h2, (measureReal_mono hsub (measure_ne_top _ _)).trans hI,
    by rw [eU]; exact hKn, ?_⟩, ?_⟩
  · -- `n φ unit ≥ 1`
    have h3 : 1 ≤ n * φ * unit n φ s := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      have e : (n * φ * unit n φ s) ^ 3 = 25 * l ^ 2 := by
        have h4 : unit n φ s ^ 3 * (n * s ^ 2) = φ := by linarith [hu3]
        have h5 : s * (5 * T) = φ := by rw [hsd]; field_simp
        have h6 : unit n φ s ^ 3 * (n * φ) = 25 * T ^ 2 := by
          have h7 : unit n φ s ^ 3 * (n * s ^ 2) * (25 * T ^ 2) = φ * (25 * T ^ 2) := by rw [h4]
          have h8 : unit n φ s ^ 3 * (n * φ) * φ = 25 * T ^ 2 * φ := by
            calc _ = unit n φ s ^ 3 * n * (s * (5 * T)) ^ 2 := by rw [h5]; ring
              _ = unit n φ s ^ 3 * (n * s ^ 2) * (25 * T ^ 2) := by ring
              _ = _ := by rw [h7]; ring
          exact mul_right_cancel₀ hφ.ne' h8
        calc _ = unit n φ s ^ 3 * (n * φ) * (n * φ) ^ 2 := by ring
          _ = _ := by rw [h6, hl, lam]; ring
      rw [e, one_pow]
      have h9 : 1 ≤ K := by
        have : 1 * 1 ≤ q * (n : ℝ) ^ ρ := by gcongr
        linarith
      have : 1 ≤ K ^ 3 := one_le_pow₀ h9
      nlinarith
    have h4 : 1 / (φ * unit n φ s) ≤ n := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [logs]
    have h5 : Real.posLog (1 / (φ * unit n φ s)) ≤ n - 1 := by
      refine max_le (by linarith) ?_
      calc Real.log (1 / (φ * unit n φ s)) ≤ Real.log n := Real.log_le_log (by positivity) h4
        _ ≤ _ := Real.log_le_sub_one_of_pos hn'
    linarith
  · have e8 := units_eight hn hφ hs0 α (α + T / q)
    rw [esize, e8, eU, show α + T / q - α = T / q by ring]
    have hr : (l ^ (2 / 3 : ℝ)) ^ 2 = l * l ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul l0.le, ← Real.rpow_one_add' l0.le (by norm_num)]
      norm_num
    have hK3 : K ≤ l ^ (1 / 3 : ℝ) := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      rw [← Real.rpow_natCast (l ^ (1 / 3 : ℝ)), ← Real.rpow_mul l0.le]
      norm_num
      rw [eK]; nlinarith [pow_pos K1 3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : n * φ * (T / q) = l / q := by rw [hl, lam]; ring
    rw [e1, div_pow, mul_pow, hr]
    have e2 : 1 + 4 * (K / q) ≤ 9 * (K / q) := by linarith
    calc _ ≤ 9 * (K / q) * (l / q) := by gcongr
      _ = 9 * (l * K) / q ^ 2 := by ring
      _ ≤ 9 * (l * l ^ (1 / 3 : ℝ)) / q ^ 2 := by gcongr
      _ = _ := by norm_num

end TameBins.Sure
