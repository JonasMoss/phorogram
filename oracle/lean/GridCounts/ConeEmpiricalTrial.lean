module
public import GridCounts.ConeDensityGuard
import Mathlib.Tactic

/-! # Central count walk in normalized histogram coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. The
recentered histogram uses the observation at spatial zero. The walk for
the cone estimate starts at the first central site. Comparing differences
removes both choices of origin, leaving a scale factor of √u.
-/

open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {S : Set ℝ} {g : ℕ → ℝ} {L N : ℕ} {u x₀ h m M : ℝ}

theorem physical_grid_mono (x₀ : ℝ) (hh : 0 < h) (hg : Monotone g) :
    Monotone (fun j => x₀+h*g j) :=
  fun _ _ hij => add_le_add_right (mul_le_mul_of_nonneg_left (hg hij) hh.le) _

namespace SpikeGrid
variable (d : SpikeGrid S g L u)
include d

theorem empirical_central [IsProbabilityMeasure (densLaw f)]
    (cover : ∀ z ∈ S, |z-1/2| ≤ 1/10^11 → ∃ j ≤ L, g j = z)
    (hh : 0 < h) (hsite : ∀ z ∈ S, x₀+h*z ∈ Icc 0 1) :
    CentralGrid S g L u (√u)
      (relativeCounts (densLaw f) N (√(1/((N:ℝ)*h*f x₀))) (fun z => x₀+h*z))
      (empirical (densLaw f) N (fun j => x₀+h*g j) (√(1/((N:ℝ)*h*u*f x₀)))) := by
  refine ⟨sqrt_pos.mpr d.mesh,d.mesh,cover,fun i hi j hj => (d.width i hi j hj).le,?_⟩
  intro b i hi j hj
  let y := fun z => centeredCount (densLaw f) N (√(1/((N:ℝ)*h*f x₀))) 0 (x₀+h*z) b
  let X := empirical (densLaw f) N (fun j => x₀+h*g j) (√(1/((N:ℝ)*h*u*f x₀)))
  have hscale : √(1/((N:ℝ)*h*f x₀)) = √u * √(1/((N:ℝ)*h*u*f x₀)) := by
    rw [← Real.sqrt_mul d.mesh.le,
      show (N:ℝ)*h*u*f x₀ = u*((N:ℝ)*h*f x₀) by ring,
      one_div,one_div,mul_inv u,← mul_assoc u,mul_inv_cancel₀ d.mesh.ne',one_mul]
  have he (k) (hk : k ≤ L) : y (g k)-y (g 0) = √u * X k b := by
    have h0 := (hsite _ (d.mem 0 (Nat.zero_le _))).1
    have hle : g 0 ≤ g k := by
      rw [d.regular k hk]
      exact le_add_of_nonneg_right (mul_nonneg d.mesh.le (Nat.cast_nonneg _))
    unfold y X
    rw [centeredCount_sub h0 (add_le_add_right (mul_le_mul_of_nonneg_left hle hh.le) _),
      centeredCount,empirical,hscale,mul_assoc]
  change (y (g j)-y 0)-(y (g i)-y 0) = √u * (X j b-X i b)
  rw [sub_sub_sub_cancel_right,mul_sub,← he j hj,← he i hi,sub_sub_sub_cancel_right]

end SpikeGrid
end OracleCount.GridCone
