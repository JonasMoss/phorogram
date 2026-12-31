module
public import GridCounts.StableRimSites
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Testing contacts near the ends of arbitrary bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The endpoint test is invariant under recentering. The time margin
can be chosen after the height coefficient and the probability factor.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a u s h : ℝ}

theorem rimContact_trace {a d b c : ℝ} (hu : 0 < u) (hb : b ∈ Icc a d) (hc : c ∈ Icc a d)
    (p : Path × Path) :
    rimContact u s h (slopeTrace a d p) b c ↔ rimContact u s h (linePath p) b c := by
  unfold rimContact
  refine exists_congr fun z => and_congr_right fun hz => and_congr_right fun _ => ?_
  have h : z ∈ Icc a d := by
    obtain ⟨_,h₁,h₂⟩ := hz
    exact ⟨by linarith [hb.1],by linarith [hc.2]⟩
  have ht (v) (hv : v ∈ Icc a d) : slopeTrace a d p v = linePath p v - linePath p a :=
    by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
  rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
  ring_nf

theorem rimContact_rule {A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ s > (0:ℝ), ∀ {u t : ℝ}, 0 < t → 0 < u → u*t^5 = 1 →
      SideRule a (rimContact u (s/t^2) (A/t^4)) := by
  let s := (a/(16*A))^2
  have hs : 0 < s := by unfold s; positivity
  have hsmall : 16*A*√s ≤ a := by
    unfold s
    rw [sqrt_sq (by positivity)]
    exact (mul_div_cancel₀ a (by positivity : 16*A ≠ 0)).le
  refine ⟨s,hs,?_⟩
  intro u t ht hu hut
  exact ⟨fun _ _ => measurableSet_rimContact hu _ _ _ _,
    fun hb hc => rimContact_trace hu hb hc,
    fun hl hbc => rim_contact_bound ht hu hut ha hs hA hsmall hl hbc⟩

end OracleCount.GridCone
