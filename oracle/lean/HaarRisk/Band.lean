module
public import HaarRisk.Floor
import Mathlib.Tactic

/-! A strong converse using only a description of one fixed band.
The description need only give a representative tree with the correct band
score. No joint measurability of the representative is necessary. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk
open Information GeneralPilot
variable {f : ℝ → ℝ} {η : ℝ}

/-- For any desired strict gain there is one band and a positive information
price per unit success probability. A can be any measurable success event. -/
public theorem band_converse (hf : H1Density f) (hη : 0 < η) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {Y : Type} [MeasurableSpace Y] (ρ : Measure ((Fin n → ℝ) × Y)) [IsProbabilityMeasure ρ],
    ρ.fst = iidLaw (densLaw (ext f)) n → mutualInfo ρ ≠ ⊤ →
    ∀ A : Set ((Fin n → ℝ) × Y), MeasurableSet A →
    (∀ y : Y, ∃ T : Tree, T.Valid η 0 1 ∧ T.Fine (widthScale n) (1/b) 0 1 ∧
      ∀ X, (X,y) ∈ A → T.score (ext f) (widthScale n) (1/b) b (b^5) X 0 1 / widthScale n <
        haarK * J f - ε) →
    ρ.real A ≤ ((mutualInfo ρ).toReal + Real.log 2) / (δ * widthScale n) := by
  obtain ⟨b,hb,hband⟩ := haar_floor hf hη (ε/2) (half_pos he)
  let c := bandConst η (1/b) b (b^5)
  have hc : 0 < c := by unfold c bandConst; positivity
  refine ⟨b,hb,2*(ε/2)^2/c^2,by positivity,?_⟩
  filter_upwards [hband,eventually_gt_atTop 0] with n hfloor hn
  intro Y _ ρ _ hx hk A hA hy
  let m := widthScale n
  have hm : 0 < m := by unfold m widthScale; positivity
  have hm3 : m^3 = n := scale_cube _
  have ha : 0 < 1/b := by positivity
  have hM := (pow_pos hb 5).le
  apply (le_div_iff₀ (show 0 < 2*(ε/2)^2/c^2*m by positivity)).mpr
  refine Information.selection_event (ρ := ρ) (A := A) (t := 2*(ε/2)^2/c^2*m) hA hk ?_
  intro y
  obtain ⟨T,hv,ht,hscore⟩ := hy y
  have := hf.dens.prob
  rw [hx]
  let S := fun X : Fin n → ℝ => T.score (ext f) m (1/b) b (b^5) X 0 1 / m
  have hB (X) : |S X| ≤ b^5 * (m*(1-0)/(η*(1/b))) / m := by
    unfold S
    rw [abs_of_nonneg (div_nonneg (HaarRisk.score_nonneg hf.dens.cont hv hM) hm.le)]
    exact div_le_div_of_nonneg_right (score_upper hv hη hm ha hM) hm.le
  have tail := lower_tail (P := densLaw (ext f)) (f := S)
    ((score_measurable _ _ _ _ _ _ _ _ _).div_const _) hB
    (d := c*m/n) (by positivity) (fun i _ _ h => band_change hv hη hm ha hb hM hm3 i h)
    (half_pos he).le
  refine le_trans (measureReal_mono ?_) (tail.trans_eq ?_)
  · intro X hX
    exact (hscore X hX).le.trans ((show haarK * J f - ε ≤ haarK * J f - ε/2 - ε/2 by
      linarith).trans (sub_le_sub_right (hfloor T hv ht) _))
  · congr 1
    rw [← hm3]
    field_simp
end OracleCount.HaarRisk
