module

public import PseudoRegular.ThinNormalize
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

/-- Actual perturbation of the normalized increment path after rounding
the initial offset to x. -/
def contactShift (B : Bins) (W : ℝ → ℝ) (τ : ℝ) (k : ℕ) (x : ℝ) : Path :=
  ⟨fun t => x - (W (k*τ) - mergeCurve B W (k*τ+τ*t.val))/√τ, by
    have := mergeCurve_continuous B W
    fun_prop⟩

theorem contactTile_eq (B : Bins) (x : ℝ) (hτ : 0 < τ) (hk : k < K)
    (hX : ∀ u : I, X u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ))) :
    thinTile (pathContact W B (K*τ)) 0 τ k =
      (fun t => τ*t+k*τ) '' pathZeros (ContinuousMap.const I x + X - contactShift B W τ k x) := by
  have hp := sqrt_pos.mpr hτ
  let Y := ContinuousMap.const I x + X - contactShift B W τ k x
  have he (u : I) : Y u = 0 ↔ W (k*τ+τ*u.val) = mergeCurve B W (k*τ+τ*u.val) := by
    change x + X u - (x - (W (k*τ) - mergeCurve B W (k*τ+τ*u.val))/√τ) = 0 ↔ _
    rw [hX u]
    field_simp
    constructor <;> intro h <;> linarith
  unfold thinTile
  rw [zero_add]
  ext t
  constructor
  · rintro ⟨⟨_,ht⟩,hl,hr⟩
    let u : I := ⟨(t-k*τ)/τ, div_nonneg (sub_nonneg.mpr hl) hτ.le,
      (div_le_iff₀ hτ).mpr (by linarith)⟩
    have hu : τ*u.val + k*τ = t := by
      change τ*((t-k*τ)/τ)+k*τ=t
      field_simp
      ring
    exact ⟨_,⟨u,(he u).mpr (by rwa [add_comm _ (τ*u.val),hu]),rfl⟩,hu⟩
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have hu' := (he u).mp hu
  dsimp only
  rw [add_comm (τ*u.val)]
  have hl : k*τ ≤ k*τ + τ*u.val := le_add_of_nonneg_right (mul_nonneg hτ.le u.property.1)
  have hr : k*τ + τ*u.val ≤ k*τ + τ :=
    add_le_add_right (mul_le_of_le_one_right hτ.le u.property.2) _
  have hm : k*τ + τ ≤ K*τ := by
    simpa only [add_mul,one_mul] using (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k:ℝ)+1 ≤ K) hτ.le)
  exact ⟨⟨⟨le_trans (by positivity) hl,hr.trans hm⟩,hu'⟩,hl,hr⟩

theorem contactShift_mem (hτ : 0 < τ) (k : ℕ) (u : I) :
    k*τ + τ*u.val ∈ Icc (k*τ) (k*τ+τ) :=
  ⟨le_add_of_nonneg_right (mul_nonneg hτ.le u.property.1),
    add_le_add_right (mul_le_of_le_one_right hτ.le u.property.2) _⟩

theorem contactShift_norm (hτ : 0 < τ) (hδ : 0 < δ)
    (hx : |(W (k*τ) - mergeCurve B W (k*τ))/√τ - x| ≤ 3*δ)
    (ho : ∀ t ∈ Icc (k*τ) (k*τ+τ),
      |mergeCurve B W t - mergeCurve B W (k*τ)| ≤ δ*√τ) :
    ‖contactShift B W τ k x‖ ≤ 4*δ := by
  have hp := sqrt_pos.mpr hτ
  refine (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4*δ)).mpr fun u => ?_
  rw [Real.norm_eq_abs]
  have hu := (div_le_iff₀ hp).mpr (ho _ (contactShift_mem hτ k u))
  rw [← abs_of_pos hp,← abs_div] at hu
  change |x - (W (k*τ) - mergeCurve B W (k*τ+τ*u.val))/√τ| ≤ 4*δ
  rw [show x - (W (k*τ) - mergeCurve B W (k*τ+τ*u.val))/√τ =
    -((W (k*τ) - mergeCurve B W (k*τ))/√τ-x) +
    (mergeCurve B W (k*τ+τ*u.val)-mergeCurve B W (k*τ))/√τ by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

theorem contactShift_small (hτ : 0 < τ) (hδ : 0 < δ)
    (hn : ‖contactShift B W τ k x‖ ≤ 4*δ)
    (hl : ∀ s ∈ Icc (k*τ) (k*τ+τ), ∀ t ∈ Icc (k*τ) (k*τ+τ),
      |mergeCurve B W s - mergeCurve B W t| ≤ δ/√τ * |s-t|) :
    smallShift (4*δ) (contactShift B W τ k x) := by
  have hp := sqrt_pos.mpr hτ
  constructor
  · intro t
    rw [← Real.norm_eq_abs]
    exact ((contactShift B W τ k x).norm_coe_le_norm t).trans hn
  intro s t
  let z := fun u : I => k*τ+τ*u.val
  have he : contactShift B W τ k x s - contactShift B W τ k x t =
      (mergeCurve B W (z s)-mergeCurve B W (z t))/√τ := by
    simp only [contactShift,ContinuousMap.coe_mk,z]
    ring
  rw [he,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (hl _ (contactShift_mem hτ k s)
    _ (contactShift_mem hτ k t)) hp.le).trans ?_
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hτ]
  have he' : δ/√τ * (τ*|s.val-t.val|)/√τ = δ*|s.val-t.val| := by
    field_simp
    rw [Real.sq_sqrt hτ.le]
  rw [he']
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end OracleCount.PseudoRegular
