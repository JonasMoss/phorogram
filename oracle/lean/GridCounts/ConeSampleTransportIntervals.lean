module
public import GridCounts.ConeSampleTransport
import Mathlib.Tactic

/-! # The common knot in a physical histogram fit

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Transfer both
admissible interval conditions to the normalized trial and return
the forced site to physical coordinates. The comparison treats the
entire physical lattice as available to competitors.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a δ A B x₀ h k : ℝ} {M f q Y : ℝ → ℝ} {price s t : ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem normalize_fit_intervals (hh : 0 < h)
    (hfit : (A ≤ x 0 ∧ x n ≤ B) ∨
      (A+(B-A)/4 ≤ x₀+h*(-256) ∧ x₀+h*257 ≤ B-(B-A)/4 ∧
      ∀ i < n, x i ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (i+1) → x (i+1)-x i ≤ (B-A)/4)) :
    let L := (A-x₀)/h
    let U := (B-x₀)/h
    let y := fun i => (x i-x₀)/h
    (L ≤ y 0 ∧ y n ≤ U) ∨ (L+(U-L)/4 ≤ -256 ∧ 257 ≤ U-(U-L)/4 ∧
      ∀ i < n, y i ≤ U-(U-L)/4 → L+(U-L)/4 ≤ y (i+1) → y (i+1)-y i ≤ (U-L)/4) := by
  dsimp only
  rcases hfit with ⟨hl,hr⟩ | ⟨hl,hr,hw⟩
  · exact Or.inl ⟨(div_le_div_iff_of_pos_right hh).mpr (sub_le_sub_right hl _),
      (div_le_div_iff_of_pos_right hh).mpr (sub_le_sub_right hr _)⟩
  right
  rw [show ((B-x₀)/h-(A-x₀)/h)/4 = ((B-A)/4)/h by ring,
    show (A-x₀)/h+((B-A)/4)/h = (A+(B-A)/4-x₀)/h by ring,
    show (B-x₀)/h-((B-A)/4)/h = (B-(B-A)/4-x₀)/h by ring]
  refine ⟨(div_le_iff₀ hh).mpr (by linarith), (le_div_iff₀ hh).mpr (by linarith),?_⟩
  intro i hi hl' hr'
  rw [← sub_div,sub_sub_sub_cancel_right,div_le_div_iff_of_pos_right hh]
  exact hw i hi (by linarith only [(div_le_div_iff_of_pos_right hh).mp hl'])
    (by linarith only [(div_le_div_iff_of_pos_right hh).mp hr'])

/-- Only centering, slopes and prices are checked in normalized units.
The sites, fitted interval, long-bin hypothesis and loss refer to the
original physical grid. -/
theorem ReferenceSpike.physical_knot
    (e : ReferenceSpike (latticeSites ((a-x₀)/h) (δ/h) ∩ Icc ((A-x₀)/h) ((B-x₀)/h)) Y t)
    (hh : 0 < h) (hk : 0 < k) (hu : 0 < δ/h) (hfine : δ/h ≤ 1/10^11)
    (hA : A ≤ x₀+h*(-256)) (hB : x₀+h*257 ≤ B)
    (hcenter : CentredOn (latticeSites ((a-x₀)/h) (δ/h) ∩ Icc ((A-x₀)/h) ((B-x₀)/h))
      (fun z => k*M (x₀+h*z)) (fun z => k*h*f (x₀+h*z)) Y)
    (hs : |s| = 1)
    (hf : SlopeOn ((A-x₀)/h) ((B-x₀)/h) s (fun z => k*h*f (x₀+h*z)))
    (hq : SlopeOn ((A-x₀)/h) ((B-x₀)/h) s (fun z => k*h*q (x₀+h*z)))
    (hl : -(δ/h/10^13) ≤ k^2*h*price) (hp : k^2*h*price ≤ 1/10^26)
    (hx : BestPath (latticeSites a δ) (histogramFee M q price) x n)
    (ha : x 0 ≤ x₀+h*(-256)) (hb : x₀+h*257 ≤ x n)
    (hfit : (A ≤ x 0 ∧ x n ≤ B) ∨
      (A+(B-A)/4 ≤ x₀+h*(-256) ∧ x₀+h*257 ≤ B-(B-A)/4 ∧
      ∀ i < n, x i ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (i+1) → x (i+1)-x i ≤ (B-A)/4)) :
    ∃ i, 0 < i ∧ i < n ∧ x i = x₀+h*t := by
  have hL : (A-x₀)/h ≤ -256 := (div_le_iff₀ hh).mpr (by linarith)
  have hU : 257 ≤ (B-x₀)/h := (le_div_iff₀ hh).mpr (by linarith)
  obtain ⟨i,hi,hi',he⟩ := e.common_knot_intervals (sampleSites_dense _ hu hfine hL hU)
    hu (fun v hv w hw => lattice_sep _ hu v hv.1 w hw.1)
    hcenter hs hf hq hl hp (hx.normalize_histogram x₀ hh hk)
    ((div_le_iff₀ hh).mpr (by linarith)) ((le_div_iff₀ hh).mpr (by linarith))
    (normalize_fit_intervals hh hfit)
  exact ⟨i,hi,hi',by linarith only [(div_eq_iff hh.ne').mp he]⟩

end OracleCount.GridCone
