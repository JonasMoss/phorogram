module
public import GridCounts.LongComparison
public import GridCounts.LongPathPartition
public import GridCounts.VisitExample
import Mathlib.Tactic

/-! # Long bins for the density 1/2 + x

For oracle/notes/ratio-one-general.md, §2. On the unshifted integer
grid, a whole-sample fit exists and every oracle fit obeys the bound
on each fixed interior interval.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem integer_grid_fit {G : ℕ} (hg : 0 < (G:ℝ)) (F : ℝ → ℝ → ℝ) :
    ∃ (x : ℕ → ℝ) (j : ℕ), x 0 = 0 ∧ x j = 1 ∧
      BestPath (latticeSites 0 (1/(G:ℝ))) F x j := by
  have h₀ : 0 ∈ latticeSites 0 (1/(G:ℝ)) := ⟨0, by simp⟩
  have h₁ : 1 ∈ latticeSites 0 (1/(G:ℝ)) := by
    refine ⟨(G : ℤ),?_⟩
    simp only [Int.cast_natCast,zero_add]
    exact div_mul_cancel₀ _ hg.ne'
  have hf := latticeSites_finite 0 0 1 (one_div_pos.mpr hg)
  rw [zero_add] at hf
  exact finite_best_path _ h₀ h₁ zero_lt_one hf

theorem linear_long_bins {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw linearLaw n).real bad ≤ η ∧ ∀ z ∉ bad,
        let fit := BestPath (latticeSites 0 (1/visitGrid n))
          (windowFee z (cubeTime n) (visitGrid n) density 0)
        (∃ x j, x 0 = 0 ∧ x j = 1 ∧ fit x j) ∧
        ∀ x j, fit x j → x 0 = 0 → x j = 1 → ∀ i < j,
          (Icc (x i) (x (i+1)) ∩ Icc ζ (1-ζ)).Nonempty →
            x (i+1)-x i < 4*(log (n:ℝ)/cubeTime n) := by
  have : IsProbabilityMeasure (densLaw density) := inferInstanceAs (IsProbabilityMeasure linearLaw)
  have hs : SteepOn 0 1 1 density := by
    refine ⟨by unfold density; fun_prop,by unfold density; fun_prop,Or.inl ?_⟩
    intro t _
    have hd : HasDerivAt density 1 t := (hasDerivAt_id' t).const_add _
    rw [hd.deriv]
  obtain ⟨ρ,hρ,_,_,hw⟩ := sample_long_bins (f := density) (by unfold density; fun_prop)
    (fun x hx => by unfold density; linarith [hx.1]) integer_sample_regime
    (M := 0) le_rfl (δ := 1) zero_lt_one hζ
  filter_upwards [hw hη,integer_sample_regime.size] with n hn hg
  change 0 < visitGrid n at hg
  obtain ⟨bad,hb,hm,he⟩ := hn 0
  refine ⟨bad,hb,hm,?_⟩
  intro z hz
  refine ⟨integer_grid_fit (G := ⌊cubeTime n ^ 2⌋₊) hg _,?_⟩
  intro x j hx hx₀ hx₁ i hi ht
  have hsub := (hx.knots_subset hx₀ hx₁).trans inter_subset_right
  apply he z hz (LongPilot.oracle density le_rfl hρ.le) (x := x) (j := j) _ hsub i hi
  · obtain ⟨t,ht,ht'⟩ := ht
    exact ⟨t,ht,0,1,le_rfl,le_rfl,hs,by simpa using ht'⟩
  · simpa [windowFee,samplePrice,visitGrid] using hx

end OracleCount.GridCone
