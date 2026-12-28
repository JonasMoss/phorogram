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

/-- On a block of k central cells the walk variance lies between k m/M
and k M/m. Both inequalities use the same reference density f(x₀). -/
theorem empirical_mass (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hh : 0 < h) (hN : 0 < (N:ℝ)*h*u) (hx : x₀ ∈ Icc (0:ℝ) 1)
    (hsite : ∀ z ∈ S, x₀+h*z ∈ Icc 0 1) :
    ComparableMass (densLaw f) N L (fun j => x₀+h*g j) (√(1/((N:ℝ)*h*u*f x₀))) (M/m) := by
  intro i j hij hj
  have hi := hij.le.trans hj
  have hmes := d.mesh
  have hn := pos_of_mul_pos_left (pos_of_mul_pos_left hN hmes.le) hh.le
  have hfr := hm.trans_le (hl x₀ hx)
  have hM := hfr.trans_le (hu x₀ hx)
  let k := ((j-i : ℕ):ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hlen : (x₀+h*g j)-(x₀+h*g i) = h*u*k := by
    rw [d.regular j hj,d.regular i hi,show k = (j:ℝ)-i from Nat.cast_sub hij.le]
    ring
  have hle := sub_nonneg.mp (hlen.symm ▸ mul_nonneg (mul_nonneg hh.le hmes.le) hk :
    0 ≤ (x₀+h*g j)-(x₀+h*g i))
  have h₀ := (hsite _ (d.mem i hi)).1
  have h₁ := (hsite _ (d.mem j hj)).2
  have hlo := densLaw_lower hf hm hl h₀ hle h₁
  have hhi := densLaw_upper hf (fun x hx' => hm.le.trans (hl x hx')) hu h₀ hle h₁
  rw [hlen] at hlo hhi
  have ht : 0 ≤ 1/((N:ℝ)*h*u*f x₀) := by positivity
  have hscale (v : ℝ) :
      (N:ℝ)*(h*u*k*v) * (1/((N:ℝ)*h*u*f x₀)) = v/f x₀*k := by field_simp
  rw [Real.sq_sqrt ht]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hn.le) ht)
    rw [hscale,show ((j-i : ℕ):ℝ)/(M/m) = m/M*k by change k/(M/m) = _; field_simp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hm.le hfr (hu x₀ hx)) hk
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hn.le) ht) ?_
    rw [hscale]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hM.le hm (hl x₀ hx)) hk

end SpikeGrid
end OracleCount.GridCone
