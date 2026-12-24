module

public import StringSlope.Sharp
public import SlopeRule.InProb
import Mathlib.Tactic

/-! # The procedure of the program

`string_program`: take any taut string of radius r/√n, its slope `stringSlope`, and any partition
with ends on a dyadic grid that minimizes the criterion among those with bins of length at most
`dataWidth a X s`, up to o(n^{-2/3}). There is no guard. The loss is that of the best histogram for
the same sample, without a grid, plus a term of smaller order than n^{-2/3} in probability.
`program_width`: for n < 2^48 the bound on the bins is a n^{-1/3}. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString SharpCount SharpRisk SlopeRule FrequencyRule
variable {f : ℝ → ℝ} {k : ℕ → ℕ} {z r : ℝ}

/-- The rule without a guard, for any rich family of partitions. -/
theorem string_prob {𝒜 : ℕ → Bins → Prop} (hA : Rich f 𝒜) {a : ℝ} (ha : 1 ≤ a) (h : H1Density f)
    (hz : 0 ≤ z) (hr : 0 < r) (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (r/√n) (k n) z (s n X))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      FitOn (𝒜 n) X (dataWidth a X (s n X)) (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) := by
  classical
  let u (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ :=
    if IsStringSlope X (r/√n) (k n) z (s n X) then s n X else 0
  have hu {n : ℕ} {X : Fin n → ℝ} (hX : IsStringSlope X (r/√n) (k n) z (s n X)) :
      u n X = s n X := ite_eq_left hX
  refine fit_prob hA ha h (s := u) (fun n X => ?_) (fun η hη => ?_) hτ ?_ hη
  · simp only [u]
    split_ifs with hX
    · obtain ⟨S, m, t, w, -, e⟩ := hX
      rw [e]; exact stringSlope_memLp X (k n) z m t w
    · exact MemLp.zero
  · refine string_slope_consistent h hz hr hk1 hk2 (hs.mono fun n hn => ?_) hη
    filter_upwards [hn] with X hX
    rwa [hu hX]
  · filter_upwards [hs, hB] with n h1 h2
    filter_upwards [h1, h2] with X hX hF
    rwa [hu hX]

/-- **The procedure of the program**: r = 1/2, z = 1, k = n^{1/6}, rounded, on a dyadic grid. -/
theorem string_program (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (1/2/√n) (sixth n) 1 (s n X))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      FitOn (PartitionOn (OnGrid (2 ^ b n))) X (dataWidth a X (s n X)) (s n X) (τ n) (B n X))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) :=
  string_prob (Rich.grid h hG) ha h zero_le_one (by norm_num) window_ok.1 window_ok.2 hs hτ hB hη

/-- The grid of the program: the least power of two that is at least 32 √n. -/
def gridExp (n : ℕ) : ℕ := Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊

theorem gridExp_ok : Tendsto (fun n : ℕ => ((2 ^ gridExp n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 32 * √(n:ℝ) ≤ ((2 ^ gridExp n : ℕ):ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  rw [le_div_iff₀ (by positivity), ← Real.rpow_add hn0]
  have h3 : (n:ℝ)^(1/6+1/3:ℝ) = √(n:ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [h3]
  linarith [Real.sqrt_nonneg (n:ℝ)]

/-- For n < 2^48 the bound on the bins is a n^{-1/3}, as in the program. -/
theorem program_width {n : ℕ} (hn : 1 ≤ n) (h : n < 2 ^ 48) (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    dataWidth a X s = a / (n:ℝ)^(1/3:ℝ) := by
  rw [dataWidth_small hn h, mul_one_div]; rfl

end OracleCount.StringSlope
