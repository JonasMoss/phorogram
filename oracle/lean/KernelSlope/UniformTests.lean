module
public import KernelSlope.UniformScale
public import KernelSlope.UniformTail
import Mathlib.Tactic

/-! # Simultaneous control of the centered score

For oracle/notes/ratio-one-general.md, §1. The second moment, absolute
envelope and spatial Lipschitz constant may all grow like b⁻³.
Only the first two are used for the pointwise concentration bound.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

def centeredScore (P : Measure ℝ) (Y : ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (x : ℝ) :=
  (∑ i, Y x (X i))/(n:ℝ) - ∫ t, Y x t ∂P

theorem uniform_tests {P : Measure ℝ} [IsProbabilityMeasure P] {b : ℕ → ℝ}
    {Y : ℝ → ℝ → ℝ → ℝ} {C D ε : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hY : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : ℝ, Continuous (Y r x) ∧
      (∀ t, |Y r x t| ≤ C/r^3) ∧ (∫ t, (Y r x t)^2 ∂P) ≤ C/r^3)
    (hl : ∀ {r : ℝ}, 0 < r → ∀ {n : ℕ} (X : Fin n → ℝ) (x y : ℝ),
      |centeredScore P (Y r) X x - centeredScore P (Y r) X y| ≤ D/r^3*|x-y|)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw P n).real bad ≤ 4/(n:ℝ) ∧
      ∀ X ∉ bad, ∀ x ∈ Icc (0:ℝ) 1, |centeredScore P (Y (b n)) X x| ≤ ε := by
  obtain ⟨c,hc,ht⟩ := uniform_tail (P := P) (half_pos he)
  filter_upwards [slope_mesh_scale hb hnb (show 1 ≤ C+1 by linarith) hc hD he] with n hn
  obtain ⟨hn,hp,hb',hV,hw,hp'⟩ := hn
  let V := (C+1)/b n^3
  have hv : C/b n^3 ≤ V := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hfix (x : ℝ) :
      (iidLaw P n).real {X | ε/2 < |centeredScore P (Y (b n)) X x|} ≤ 2*Real.exp (-c*n/V) := by
    obtain ⟨hy,ha,hs⟩ := hY hp hb' x
    exact ht hn hV hy (fun t => (ha t).trans hv) (hs.trans hv)
  have hm (x : ℝ) : Measurable fun X : Fin n → ℝ => centeredScore P (Y (b n)) X x := by
    have hy := (hY hp hb' x).1
    unfold centeredScore
    fun_prop
  obtain ⟨bad,hme,hprob,he'⟩ := slope_mesh_union hn (by positivity) hw (hl hp) hm hfix
  exact ⟨bad,hme,hprob.trans hp',he'⟩

end OracleCount.KernelSlope
