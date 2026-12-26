module

public import RegularSecond.Aggregate.PhaseUnion

/-! # Transferring anchored regret to the jointly selected grid -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f f' : ℝ → ℝ} {F : Set (ℝ × ℝ)}

/-- The deterministic risk benchmark may include additional widths or origins. -/
theorem transfer_gain (hF : Covers F)
    (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hi : ∀ n, Integrable (bestLoss F f (n := n)) (sampleLaw f n))
    (ha : Tendsto (fun n => (∫ X, atPhase f 0 X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    ∀ G, F ⊆ G → G ⊆ freeGrids →
      Tendsto (fun n => (bestRisk G f n - ∫ X, selected f X ∂sampleLaw f n) /
        lineScale f f' n) atTop (𝓝 1) := by
  obtain ⟨v,C,hD,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at hD
  have hr := regret_transfer hF hf hD hv (frozen_drift hD)
    (curvature_for hf hs hD hv hF) hi ha
  refine ⟨hr, fun G hFG hG => ?_⟩
  have hI : integerGrids ⊆ G := by
    rintro _ ⟨m,hm,rfl⟩
    exact hFG (by simpa [edge] using hF m hm 0)
  have ht : Tendsto (fun n => (bestRisk G f n - ∫ X, atPhase f 0 X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) := by
    simp only [at_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (frozen_line_family_gain domain hf hs (𝒢 := freeGrids) (Or.inl ⟨rfl,rfl⟩))
      (frozen_line_gain domain hf hs) ?_ ?_
    · filter_upwards [hf.scale_facts domain 1] with n ⟨_,_,_,_,hp⟩
      have : Nonempty G := ⟨⟨_,hFG (hF 1 one_pos 0)⟩⟩
      have h : bestRisk freeGrids f n ≤ bestRisk G f n :=
        le_ciInf fun g : G => bestRisk_le f n (hG g.2)
      exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hp.le
    · filter_upwards [hf.scale_facts domain 1] with n ⟨_,_,_,_,hp⟩
      have : Nonempty integerGrids := ⟨⟨_,1,one_pos,rfl⟩⟩
      have h : bestRisk G f n ≤ bestRisk integerGrids f n :=
        le_ciInf fun g : integerGrids => bestRisk_le f n (hI g.2)
      exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hp.le
  have hu := (ht.add ha).sub hr
  rw [add_zero,sub_zero] at hu
  apply hu.congr'
  filter_upwards [fixed_integrable hf 0, selected_integrable hf] with n hj hw
  rw [integral_sub hj (hi n),integral_sub hw (hi n)]
  ring

/-- No log moment is needed against hindsight over all integer counts
and eight phases. The gain also holds against unrestricted fixed risk. -/
theorem eight_phase_discrete (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, selected f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) ∧
    Tendsto (fun n => gain eightGrids f n / lineScale f f' n) atTop (𝓝 1) := by
  have hsub : eightGrids ⊆ freeGrids := by
    intro G hG
    obtain ⟨p,h⟩ := mem_iUnion.mp hG
    exact phase_subset _ h
  obtain ⟨hr,hg⟩ := transfer_gain eight_covers hf hs (eight_integrable hf)
    (anchor_eight_regret hf hs)
  refine ⟨hr,hg freeGrids hsub (Subset.refl _),?_⟩
  have ht := (hg eightGrids (Subset.refl _) hsub).add hr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [selected_integrable hf] with n hi
  dsimp only [gain]
  rw [integral_sub hi (eight_integrable hf n)]
  ring

end OracleCount.RegularSecond.Aggregate.Phases
