module
public import GridCounts.TieGap

/-! # Measurability and expectation of the near-tie count

For oracle/notes/ratio-one-general.md, §5, Step 3a(b,d).
The candidate edge families are deterministic and finite. Measurability
is only required on edges that can actually occur in a route.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set ℝ} {l r p d ε : ℝ}
  {F : Ω → ℝ → ℝ → ℝ}

theorem measurable_routeMinimum (hs : (S ∩ Icc l r).Finite)
    (hF : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => F ω u v))
    (P : (ℕ → ℝ) → ℕ → Prop) :
    Measurable (fun ω => sInf (routeCosts S l r P (F ω))) := by
  have := (edgeFamily_finite hs P).to_subtype
  simp_rw [routeCosts,sInf_image']
  apply Measurable.iInf
  rintro ⟨_,x,j,hx,_,rfl⟩
  apply Finset.measurable_sum
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hij := (Finset.mem_Ico.mp hi).2
  exact hF _ (hx.site hij.le) _ (hx.site hij) (hx.inc _ hij)

theorem measurableSet_siteTie (hs : (S ∩ Icc l r).Finite)
    (hF : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => F ω u v)) :
    MeasurableSet {ω | SiteTie S l r p d ε (F ω)} := by
  have ht := measurable_routeMinimum hs hF (through p d)
  have ha := measurable_routeMinimum hs hF (avoiding p)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_le (continuous_abs.measurable.comp (ht.sub ha)) measurable_const))

omit [MeasurableSpace Ω] in
theorem tieSites_card (hs : (S ∩ Icc l r).Finite) (d ε : ℝ) (F : Ω → ℝ → ℝ → ℝ) (ω : Ω) :
    ((tieSites hs d ε (F ω)).card : ℝ) =
      ∑ p ∈ hs.toFinset, {w | SiteTie S l r p d ε (F w)}.indicator (fun _ => (1:ℝ)) ω := by
  simp [tieSites,Set.indicator]

theorem measurable_tieSites_card (hs : (S ∩ Icc l r).Finite)
    (hF : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => F ω u v)) :
    Measurable (fun ω => ((tieSites hs d ε (F ω)).card : ℝ)) := by
  simp_rw [tieSites_card hs d ε F]
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_const.indicator (measurableSet_siteTie hs hF)

theorem integrable_tieSites_card (hs : (S ∩ Icc l r).Finite)
    (hF : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => F ω u v))
    (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun ω => ((tieSites hs d ε (F ω)).card : ℝ)) P := by
  simp_rw [tieSites_card hs d ε F]
  exact integrable_finsetSum _ fun _ _ =>
    (integrable_const _).indicator (measurableSet_siteTie hs hF)

theorem integral_tieSites_card (hs : (S ∩ Icc l r).Finite)
    (hF : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => F ω u v))
    (P : Measure Ω) [IsFiniteMeasure P] :
    ∫ ω, ((tieSites hs d ε (F ω)).card : ℝ) ∂P =
      ∑ p ∈ hs.toFinset, P.real {ω | SiteTie S l r p d ε (F ω)} := by
  simp_rw [tieSites_card hs d ε F]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_indicator_one (measurableSet_siteTie hs hF)
  · exact fun _ _ => (integrable_const _).indicator (measurableSet_siteTie hs hF)

end OracleCount.GridCone
