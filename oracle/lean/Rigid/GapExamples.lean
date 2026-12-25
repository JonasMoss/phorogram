module

public import Rigid.GapInterface
public import CountClt.AnalyticClass
public import CountClt.PeakClass
import Mathlib.Tactic

/-!
# Densities with a small gap

Two simple conditions for `Arcs`: the second derivative does not vanish at the zeros of the first
one, or the density is analytic and not constant on [0,1]. A density of `FreeCuts` is zero outside
[0,1]. So "analytic" means that it agrees on [0,1] with a function that is analytic on a
neighbourhood of [0,1].
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts
open OracleCount.CLT (Bumpy exists_off bumpy_of_deriv bumpy_of_analytic)

variable {f f' f'' h : ℝ → ℝ} {a b : ℝ}

/-- Strictly monotone where the derivative has no zero inside. -/
theorem strict_of_deriv_ne (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (ha : 0 ≤ a) (hb : b ≤ 1) (h0 : ∀ x ∈ Ioo a b, f' x ≠ 0) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  have hs : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hc : ContinuousOn f (Icc a b) := fun x hx => ((h1 x (hs hx)).mono hs).continuousWithinAt
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx =>
    ((h1 x (hs (Ioo_subset_Icc_self hx))).mono hs).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun x hx => (hd x hx).hasDerivWithinAt) h0 with k | k
  · refine .inr (strictAntiOn_of_deriv_neg (convex_Icc a b) hc fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact k x hx
  · refine .inl (strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact k x hx

/-- The densities of the class `Bumpy` with a continuous derivative are in `Arcs`. -/
theorem arcs_of_bumpy (hB : Bumpy f)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hc : ContinuousOn f' (Icc 0 1)) : Arcs f := by
  obtain ⟨Z, hZ, hK⟩ := hB.crit
  refine ⟨hB.pos, ⟨f', hc, h1⟩, hB.mass, Z, hZ, fun a b ha _ hb hab => ?_⟩
  refine strict_of_deriv_ne h1 ha hb fun x hx => ?_
  obtain ⟨ϑ, hϑ, hxϑ⟩ := exists_off fun hxZ => hab x hxZ hx
  obtain ⟨κ, Λ, hκ, hΛ, h2⟩ := hK ϑ hϑ
  exact h2.deriv_ne hκ (by linarith) h1 hc ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩ hxϑ

/-- **Nondegenerate critical points.** -/
theorem arcs_of_second_deriv (hf : Smooth2 f f' f'')
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, f' x = 0 → f'' x ≠ 0) : Arcs f :=
  arcs_of_bumpy (bumpy_of_deriv hf.pos hf.density.total hf.one hf.two h0) hf.one
    fun x hx => (hf.two x hx).continuousWithinAt

/-- **Analytic densities** are smooth, and in `Arcs` if they are not constant on [0,1]. -/
theorem smooth_arcs_of_analytic (hf : IsDensity f) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x)
    (hh : AnalyticOnNhd ℝ h (Icc 0 1)) (hfh : ∀ x ∈ Icc (0 : ℝ) 1, f x = h x)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, f x ≠ f y) :
    Smooth2 f (deriv h) (deriv (deriv h)) ∧ Arcs f := by
  have d {k : ℝ → ℝ} (hk : AnalyticOnNhd ℝ k (Icc 0 1)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt k (deriv k x) (Icc 0 1) x :=
    (hk x hx).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hs : Smooth2 f (deriv h) (deriv (deriv h)) :=
    ⟨hf, hpos, fun x hx => (d hh x hx).congr hfh (hfh x hx), d hh.deriv,
      hh.deriv.deriv.continuousOn⟩
  have hB : Bumpy h := by
    refine bumpy_of_analytic hh (fun x hx => by rw [← hfh x hx]; exact hpos x hx) ?_ ?_
    · refine (intervalIntegral.integral_congr fun x hx => (hfh x ?_).symm).trans hf.total
      rwa [uIcc_of_le zero_le_one] at hx
    · by_contra! h1
      obtain ⟨x, hx, y, hy, hxy⟩ := hne
      exact hxy (by rw [hfh x hx, hfh y hy, h1 x hx, h1 y hy])
  exact ⟨hs, arcs_of_bumpy (hB.congr hfh) hs.one fun x hx => (hs.two x hx).continuousWithinAt⟩

/-- **A small gap for nondegenerate critical points.** Let `f > 0` be twice continuously
differentiable on [0,1], with `f'' ≠ 0` at all zeros of `f'`. -/
theorem small_gap_of_second_deriv (hE' : SmallGap) (hf : Smooth2 f f' f'')
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, f' x = 0 → f'' x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (sampleLaw f n) ∧
      ∫ X, ((mMax f X : ℝ) - mMin f X) ∂sampleLaw f n ≤ (n : ℝ) ^ (1/2 - ε : ℝ) :=
  hE' f f' f'' hf (arcs_of_second_deriv hf h0)

/-- **A small gap for analytic densities.** Let the density `f` be positive and not constant on
[0,1], and equal there to a function that is analytic on a neighbourhood of [0,1]. -/
theorem small_gap_of_analytic (hE' : SmallGap) (hf : IsDensity f)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) (hh : AnalyticOnNhd ℝ h (Icc 0 1))
    (hfh : ∀ x ∈ Icc (0 : ℝ) 1, f x = h x)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, f x ≠ f y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (sampleLaw f n) ∧
      ∫ X, ((mMax f X : ℝ) - mMin f X) ∂sampleLaw f n ≤ (n : ℝ) ^ (1/2 - ε : ℝ) :=
  have h1 := smooth_arcs_of_analytic hf hpos hh hfh hne
  hE' f _ _ h1.1 h1.2

end Rigid
