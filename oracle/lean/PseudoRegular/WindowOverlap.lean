module

public import PseudoRegular.TimeGrid
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

namespace TimeGrid
variable {K J : Type} [TopologicalSpace K] [CompactSpace K] [Fintype J] {n : ℕ}
    (g : TimeGrid K J n)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X H L : Ω → WindowVec n} {G : Ω → Fin n → ℝ}

local notation "V" => (Fin n → ℝ)
local notation "Win" => (WindowVec n)


def commonRange (p : (Win × Win) × V) : Set V :=
  (range (g.field p.1.1)) ∩
    ((fun z => z + ((fun i => p.1.2 i 1) + p.2)) ⁻¹' range (g.field p.1.2))

theorem common_meas : Measurable (fun p => volume (g.commonRange p)) := by
  have hs : MeasurableSet {p : Win × V | p.2 ∈ range (g.field p.1)} :=
    g.image_graph (ContinuousMap.id K)
  have ht : Measurable (fun p : ((Win × Win) × V) × V =>
      (p.1.1.2,p.2 + ((fun i => p.1.1.2 i 1) + p.1.2))) :=
    (show Continuous _ by fun_prop).measurable
  have hh : MeasurableSet {p : ((Win × Win) × V) × V | p.2 ∈ g.commonRange p.1} :=
    ((measurable_fst.fst.fst.prodMk measurable_snd) hs).inter (ht hs)
  exact measurable_measure_prodMk_left hh

theorem common_pos (hh : Measurable H) (hl : Measurable L) (hg : Measurable G)
    {ν : Measure V} [SFinite ν] (hn : volume ≪ ν)
    (hprod : P.map (fun ω => ((H ω,L ω), G ω)) =
      ((P.map H).prod (P.map L)).prod ν)
    (hH : 0 < P {ω | 0 < g.mass (H ω)}) (hL : 0 < P {ω | 0 < g.mass (L ω)}) :
    0 < P {ω | 0 < volume (g.commonRange ((H ω,L ω), G ω))} := by
  have hs : MeasurableSet {x : Win | 0 < g.mass x} :=
    measurableSet_lt measurable_const g.mass_meas
  have hU : ∀ x : Win, MeasurableSet (range (g.field x)) :=
    fun x => measurable_prodMk_left (x := x) (g.image_graph (ContinuousMap.id K))
  have h1 : 0 < P.map H {x : Win | 0 < g.mass x} := by rwa [Measure.map_apply hh hs]
  have h2 : 0 < P.map L {x : Win | 0 < g.mass x} := by rwa [Measure.map_apply hl hs]
  have he : MeasurableSet {p | 0 < volume (g.commonRange p)} :=
    measurableSet_lt measurable_const g.common_meas
  change 0 < P ((fun ω => ((H ω,L ω),G ω)) ⁻¹' {p | 0 < volume (g.commonRange p)})
  rw [← Measure.map_apply ((hh.prodMk hl).prodMk hg) he,hprod]
  exact positive_overlap_prod hU hU h1 h2 hn (fun p i => p.2 i 1)


omit [CompactSpace K] in
theorem shift_image (X L : Win) (j : J) (t : V)
    (he : ∀ k, g.field X (g.child j k) = g.field L k + t) :
    (fun z => z + t) ⁻¹' range (g.field X ∘ g.child j) = range (g.field L) := by
  ext y
  simp [mem_range,he]

variable {U : J → Ω → WindowVec n} {T : J → Ω → Fin n → ℝ}

theorem null_mass (hx : Measurable X) (hu : ∀ j, Measurable (U j)) (hg : Measurable G)
    (hi : Integrable (fun ω => ‖X ω‖^n) P)
    (hs : ∀ j, P.map (U j) = P.map fun ω => (1/2:ℝ) • X ω)
    (ht : ∀ᵐ ω ∂P, ∀ j k, g.field (X ω) (g.child j k) = g.field (U j ω) k + T j ω)
    (hd : ∀ᵐ ω ∂P, T g.hi ω = ((fun i => U g.lo ω i 1) + G ω) + T g.lo ω)
    {ν : Measure V} [SFinite ν] (hn : volume ≪ ν)
    (hprod : P.map (fun ω => ((U g.hi ω,U g.lo ω), G ω)) =
      ((P.map (U g.hi)).prod (P.map (U g.lo))).prod ν) :
    ∀ᵐ ω ∂P, g.mass (X ω) = 0 := by
  let B := fun j ω => range (g.field (X ω) ∘ g.child j)
  let : Nonempty J := ⟨g.lo⟩
  have hB : ∀ j, MeasurableSet {p : Ω × V | p.2 ∈ B j p.1} :=
    fun j => ((hx.comp measurable_fst).prodMk measurable_snd) (g.image_graph (g.child j))
  have hA : MeasurableSet {p : Ω × V | p.2 ∈ range (g.field (X p.1))} :=
    ((hx.comp measurable_fst).prodMk measurable_snd) (g.image_graph (ContinuousMap.id K))
  refine critical_volume_scaled (A := fun ω => range (g.field (X ω))) (B := B)
    ?_ hA hB (g.finite_mass hi) ?_ ?_
  · filter_upwards with ω
    rintro _ ⟨k,rfl⟩
    obtain ⟨j,y,rfl⟩ := g.cover k
    exact mem_iUnion.mpr ⟨j,y,rfl⟩
  · intro j
    refine Eq.trans ?_ (g.scaled_mean hx (hu j) (hs j))
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with ω hw
    exact (measure_preimage_add_right volume (T j ω) (B j ω)).symm.trans
      (congrArg volume (g.shift_image _ _ _ _ (hw j)))
  · intro hp
    have hp' : 0 < ∫⁻ ω, g.mass (X ω) ∂P := by
      have hm : Measurable (fun ω => g.mass (X ω)) := g.mass_meas.comp hx
      rw [lintegral_pos_iff_support hm]
      simpa [Function.support, pos_iff_ne_zero, mass] using hp
    have hpos (j : J) : 0 < P {ω | 0 < g.mass (U j ω)} := by
      have hh : 0 < ∫⁻ ω, g.mass (U j ω) ∂P := by
        rw [g.scaled_mean hx (hu j) (hs j)]
        exact ENNReal.div_pos hp'.ne' (ENNReal.natCast_ne_top _)
      have hm : Measurable (fun ω => g.mass (U j ω)) := g.mass_meas.comp (hu j)
      rw [lintegral_pos_iff_support hm] at hh
      simpa [Function.support, pos_iff_ne_zero] using hh
    refine ⟨g.hi,g.lo,g.ne.symm,?_⟩
    refine lt_of_lt_of_eq (g.common_pos (hu _) (hu _) hg hn hprod (hpos _) (hpos _))
      (measure_congr ?_)
    filter_upwards [ht,hd] with ω hw hgap
    have he : (fun z => z + T g.hi ω) ⁻¹' (B g.hi ω ∩ B g.lo ω) =
        g.commonRange ((U g.hi ω,U g.lo ω), G ω) := by
      rw [preimage_inter, show (fun z => z + T g.hi ω) ⁻¹' B g.hi ω = _ from
        g.shift_image _ _ _ _ (hw g.hi)]
      unfold commonRange
      dsimp
      congr 1
      rw [hgap, ← g.shift_image _ _ _ _ (hw g.lo)]
      ext x
      simp only [mem_preimage,add_assoc,B]
    simp only [← he,measure_preimage_add_right]

end TimeGrid
end OracleCount.PseudoRegular
