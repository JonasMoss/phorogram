module
public import GridCounts.RatioCover
public import GridCounts.PriceSpread
import Mathlib.Tactic

/-! # Choosing the cover before the comparison price

For oracle/notes/ratio-one-general.md §§3 and 5, conclusion of Theorem 2.
Use half the slope cutoff for the reference estimate, since the rounded
tiles retain only this much of the slope bound at their centres.
-/

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem price_cover {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {G : ℕ → ℕ} {b : ℕ → ℝ} {ε η : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hg : SampleRegime cubeTime (fun n => G n))
    (hsmall : (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    (hspread : PriceSpread f (fun n => G n)) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∃ ζ > (0:ℝ), ∃ R > (0:ℝ), ∃ h > (0:ℝ),
      ∀ᶠ n in atTop, HasRatioCover f n (G n) (b n) δ ζ R ε η ∧
        ∀ w : CountWindow (cubeTime n) (G n/cubeTime n) (R+1),
          w.x ∈ Ioo (0:ℝ) 1 → δ/2 ≤ |deriv f w.x| →
          |w.priceReference f (-2*h) - w.priceReference f (2*h)| ≤ ε*(2*R) := by
  let P (δ R : ℝ) := ∃ h > (0:ℝ), ∀ᶠ n in atTop,
    ∀ w : CountWindow (cubeTime n) (G n/cubeTime n) (R+1),
      w.x ∈ Ioo (0:ℝ) 1 → δ/2 ≤ |deriv f w.x| →
      |w.priceReference f (-2*h) - w.priceReference f (2*h)| ≤ ε*(2*R)
  have hP (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R in atTop, P δ R := by
    obtain ⟨R₀,_,hR₀⟩ := hspread _ (half_pos hδ) ε hε
    exact (eventually_ge_atTop R₀).mono hR₀
  obtain ⟨δ,hδ,ζ,hζ,R,hR,⟨h,hh,hs⟩,hc⟩ :=
    ratio_cover_when (P := P) hf hp hg hsmall hb hnb hε hη hP
  exact ⟨δ,hδ,ζ,hζ,R,hR,h,hh,hc.and hs⟩

end OracleCount.GridCone
