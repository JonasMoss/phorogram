module

public import PseudoRegular.ZeroBoxes
public import PseudoRegular.CriticalVolume
public import PseudoRegular.PositiveOverlap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    {n : ℕ}

local notation "V" => (Fin n → ℝ)
local notation "X" => C(K, V)

local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

/-- For two separated children the overlap probability can be computed by
independently sampling the two pieces and a Gaussian gap. The shift c may
use both pieces. -/
def CriticalBox (P : Measure Ω) (Z : Ω → K → Fin n → ℝ) : Prop :=
  ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ) (Y : Ω → X × V),
    AEMeasurable Y P ∧ P.map Y ≪ μ.prod volume ∧
    (∀ᵐ ω ∂P, ∀ k, Z ω k = (Y ω).1 k - (Y ω).2) ∧
    (∫⁻ x, volume (range (x : X)) ∂μ) ≠ ∞ ∧
    ∃ (m : ℕ) (B : Fin m → X → Set V),
      (∀ᵐ x ∂μ, range (x : X) ⊆ ⋃ i, B i x) ∧
      (∀ i, MeasurableSet {p : X × V | p.2 ∈ B i p.1}) ∧
      (∀ i, (∫⁻ x, volume (B i x) ∂μ) = (∫⁻ x, volume (range (x : X)) ∂μ) / m) ∧
      ∃ (i j : Fin m) (v : Fin n → ℝ≥0) (c : X × X → V),
        i ≠ j ∧ (∀ k, v k ≠ 0) ∧
        μ {x | 0 < volume (B i x ∩ B j x)} =
          ((μ.prod μ).prod (Measure.pi fun k => gaussianReal 0 (v k)))
            {p | 0 < volume (B i p.1.1 ∩
              ((fun z => z + (c p.1 + p.2)) ⁻¹' B j p.1.2))}


theorem CriticalBox.avoids {Z : Ω → K → Fin n → ℝ} (h : CriticalBox P Z) :
    ∀ᵐ ω ∂P, ∀ k, Z ω k ≠ 0 := by
  obtain ⟨μ,hμ,Y,hy,hd,hz,hf,m,B,hc,hb,he,i,j,v,c,hij,hv,ho⟩ := h
  let : Nonempty (Fin m) := ⟨i⟩
  have hs : MeasurableSet {p : X × V | p.2 ∈ range p.1} := by
    let S := {q : (X × V) × K | q.1.1 q.2 = q.1.2}
    have hS : IsClosed S := isClosed_eq (continuous_fst.fst.eval continuous_snd) continuous_fst.snd
    convert (isClosedMap_fst_of_compactSpace S hS).measurableSet using 1
    ext p
    simp [S, Set.mem_image, Set.mem_range]
  have hn : ∀ᵐ x : X ∂μ, volume (range x) = 0 := by
    refine critical_volume_scaled hc hs hb hf (by simpa using he) ?_
    intro hp
    have hp' : 0 < ∫⁻ x : X, volume (range x) ∂μ := by
      have hm : Measurable (fun x : X => volume (range x)) := measurable_measure_prodMk_left hs
      rw [lintegral_pos_iff_support hm]
      simpa [Function.support, pos_iff_ne_zero] using hp
    have hpos (k : Fin m) : 0 < μ {x | 0 < volume (B k x)} := by
      have hh : 0 < ∫⁻ x, volume (B k x) ∂μ := by
        rw [he]
        exact ENNReal.div_pos hp'.ne' (ENNReal.natCast_ne_top _)
      have hm : Measurable (fun x : X => volume (B k x)) := measurable_measure_prodMk_left (hb k)
      rw [lintegral_pos_iff_support hm] at hh
      simpa [Function.support, pos_iff_ne_zero] using hh
    refine ⟨i,j,hij,?_⟩
    rw [ho]
    exact positive_overlap_prod (fun x => measurable_prodMk_left (x := x) (hb i))
      (fun x => measurable_prodMk_left (x := x) (hb j)) (hpos i) (hpos j)
      (gap_equivalent 0 hv).1 c
  have hm := miss_image (F := fun (x : X) (k : K) => x k)
    (continuous_fst.eval continuous_snd) hy hd hn
  filter_upwards [hm,hz] with ω hw heq k
  rw [heq, sub_ne_zero]
  exact hw k


/-- Once the separated-window decompositions are available, the same
exceptional null set works for every finite choice of knots. -/
theorem critical_patterns {W : Ω → ℝ → ℝ}
    (ht : ∀ b r : ℚ, 0 < (r:ℝ) → (r:ℝ) < b → CriticalBox P (twoBox W b r))
    (hf : ∀ a b r : ℚ, 0 < (a:ℝ) → 0 < (r:ℝ) → 3*(r:ℝ) < b →
      CriticalBox P (fourBox W a b r)) :
    ∀ᵐ ω ∂P, let Z := {x | 0 ≤ x ∧ W ω x = 0}
      NoFour Z ∧ ∀ B, KnotsIn B Z → 2 * runs B = B.card + (singleBins B).card := by
  filter_upwards [noFour_of_boxes (fun b r hr hb => (ht b r hr hb).avoids)
    (fun a b r ha hr hb => (hf a b r ha hr hb).avoids)] with ω hw
  exact ⟨hw,fun _ h => hw.runs_eq h⟩

end OracleCount.PseudoRegular
