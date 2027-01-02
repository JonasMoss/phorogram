module

public import PseudoRegular.EnvScore
public import PseudoRegular.PathSandwich
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}
variable {τ : ℝ} {K k : ℕ} {W : ℝ → ℝ} {B : Bins} {Z : Set ℝ}

/-- A single unit charge contributes √τ/√N under the cost normalization. -/
theorem thin_charge_scale (hN : 0 < N) (hτ : 0 < τ) :
    (τ/N)^3 / (τ/N)^(5/2:ℝ) = √τ/√N := by
  rw [← Real.sqrt_div hτ.le,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_sub (div_pos hτ hN)]
  norm_num

theorem thinCost_tile_scale (r : Bool) (hN : 0 < N) (hτ : 0 < τ)
    (a : ℝ) (Y : Path) :
    thinCost r ((τ/N)^3) ((fun t => τ*t+a) '' pathZeros Y) / (τ/N)^(5/2:ℝ) =
      √τ * thinLocal r N Y := by
  have he : (τ/N)^3 = τ^3*(1/N^3) := by rw [div_pow,mul_one_div]
  rw [he,thinCost_scale r _ hτ,thinLocal]
  calc
    _ = ((τ/N)^3 / (τ/N)^(5/2:ℝ)) * (N^3 * thinCost r (1/N^3) (pathZeros Y)) := by
      rw [div_pow τ]
      field_simp
    _ = _ := by rw [thin_charge_scale hN hτ]; ring

theorem thinCost_tile_cap (r : Bool) (hN : 0 < N) (hτ : 0 < τ) (hZ : IsCompact Z) (k : ℕ) :
    thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ) ≤ √τ * thinEnvCap N := by
  have hc : IsCompact (thinTile Z 0 τ k) := hZ.inter_right isClosed_Icc
  have ht := thinCost_le_visit r (show 0 ≤ (τ/N)^3 by positivity)
    (t := 0+k*τ) (d := τ) hc inter_subset_right
  refine (div_le_div_of_nonneg_right (ht.trans (mul_le_of_le_one_right (by positivity)
    (thinVisit_le_one _))) (by positivity)).trans_eq ?_
  rw [thinEnvCap]
  calc
    _ = ((τ/N)^3/(τ/N)^(5/2:ℝ)) * (N^3 * (1/12 + 1/N^3)) := by
      rw [div_pow τ]
      field_simp
    _ = _ := by rw [thin_charge_scale hN hτ]; ring

theorem thinCost_tile_sum (r : Bool) (hN : 0 < N) (hτ : 0 < τ) (K : ℕ)
    (hZ : IsCompact Z) (hi : Z ⊆ Icc 0 (K*τ)) :
    |thinCost r ((τ/N)^3) Z / (τ/N)^(5/2:ℝ) -
      ∑ k ∈ Finset.range K, thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ)| ≤
      (7/√N)*√τ * ∑ k ∈ Finset.range K, thinVisit (thinTile Z 0 τ k) := by
  have he : Z ∩ Icc 0 (0+K*τ) = Z := by rw [zero_add,inter_eq_left.mpr hi]
  have ht := thinCost_tile_abs r (show 0 ≤ (τ/N)^3 by positivity) 0 hτ.le K
    (Z := Z) (by rwa [he])
  rw [he] at ht
  have hp : 0 < (τ/N)^(5/2:ℝ) := by positivity
  rw [← Finset.sum_div,← sub_div,abs_div,abs_of_pos hp]
  apply (div_le_div_of_nonneg_right ht hp.le).trans_eq
  rw [mul_div_right_comm, mul_div_assoc, thin_charge_scale hN hτ]
  ring

theorem pathContact_tile_sum (r : Bool) (hN : 0 < N) (hτ : 0 < τ) (K : ℕ)
    (hW : ContinuousOn W (Icc 0 (K*τ))) (B : Bins) :
    let Z := pathContact W B (K*τ)
    |thinCost r ((τ/N)^3) Z / (τ/N)^(5/2:ℝ) -
      ∑ k ∈ Finset.range K, thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ)| ≤
      (7/√N)*√τ * ∑ k ∈ Finset.range K, thinVisit (thinTile Z 0 τ k) :=
  thinCost_tile_sum r hN hτ K (pathContact_compact hW B) (fun _ ht => ht.1)

theorem normWindow_eval_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal U P) (τ : ℝ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ u : I, normWindow h (k*τ) τ ω u =
      (√τ)⁻¹ * (U (k*τ+τ*u.val).toNNReal ω - U (k*τ).toNNReal ω) := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => windowMk_ae h (k*τ) τ)] with ω hω k u
  simp only [normWindow,smul_apply,smul_eq_mul,hω k]

end OracleCount.PseudoRegular
