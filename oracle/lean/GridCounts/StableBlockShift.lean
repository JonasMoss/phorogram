module
public import GridCounts.StableBlock
import Mathlib.Tactic

/-! # One fewer contact in a block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The shift leaves the path's knot heights unchanged. It removes exactly
one contact from the narrow strip and none from the wide strip. Every
later block in the test is disjoint from the changed bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


namespace BlockSpec

variable {P : BlockSpec} {k i j r : ℕ} {z h d : ℝ} {W V : ℝ → ℝ} {x : ℕ → ℝ}

private theorem points_away (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hV : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), V a = raiseSite z d W a)
    (ho : ¬ UsesSite x j z) (hi : i+P.d ≤ j) {w : ℝ} (hw : w ≠ z) :
    w ∈ P.points h V x i ↔ w ∈ P.points h W x i := by
  unfold points
  simp only [mem_biUnion,stripPoints,mem_filter]
  refine exists_congr fun v => and_congr_right fun hv => and_congr_right fun hg => ?_
  have hv' := (mem_Ico.mp hv).2.trans_le hi
  have ha (t) (ht : t ≤ j) : V (x t) = W (x t) := by
    rw [hV _ (hx.site ht)]
    simp [raiseSite,show x t ≠ z from fun e => ho ⟨t,ht,e⟩]
  obtain ⟨hs,h₁,h₂⟩ := stripGrid_mem P.hu hg
  have hb : w ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k) :=
    ⟨hs,by linarith [P.hu,(hx.site hv'.le).2.1],by linarith [P.hu,(hx.site hv').2.2]⟩
  simp only [splitChord,hV _ hb,raiseSite,ite_eq_right hw,add_zero,ha v hv'.le,ha (v+1) hv']

theorem shift_points (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hV : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), V a = raiseSite z d W a)
    (hi : i+P.d ≤ j) (hz : z ∈ P.points P.H W x i)
    (hd : 2*P.H < d) (hd' : P.H+d ≤ P.wide) :
    P.points P.H V x i = (P.points P.H W x i).erase z ∧
    P.points P.wide V x i = P.points P.wide W x i ∧ z ∈ P.points P.wide V x i ∧
    ∀ b, i+P.d ≤ b → b+P.d ≤ j → P.points P.H V x b = P.points P.H W x b := by
  obtain ⟨a,ha,hb,hs,hl,hr,hc⟩ := points_mem hz
  have hj := hb.trans_le hi
  have ho := hx.skips_site hj hl hr
  have hZ : z ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k) :=
    ⟨hs,(hx.site hj.le).2.1.trans hl.le,hr.le.trans (hx.site hj).2.2⟩
  have hg : z ∈ stripGrid P.hu (x a) (x (a+1)) := by
    have h₁ := lattice_sep 0 P.hu _ (hx.mem a hj.le) _ hs hl
    have h₂ := lattice_sep 0 P.hu _ hs _ (hx.mem _ hj) hr
    exact (sampleSites_finite _ _ _ P.hu).mem_toFinset.mpr ⟨hs,by constructor <;> linarith⟩
  have he : V z - splitChord V z (x a) (x (a+1)) =
      W z - splitChord W z (x a) (x (a+1)) + d := by
    simp only [splitChord,hV z hZ,hV _ (hx.site hj.le),hV _ (hx.site hj),
      raiseSite,ite_true,ite_eq_right hl.ne,ite_eq_right hr.ne']
    ring
  have hH := (abs_nonneg _).trans hc
  have hv : P.H < |V z - splitChord V z (x a) (x (a+1))| ∧
      |V z - splitChord V z (x a) (x (a+1))| ≤ P.wide := by
    rw [he,abs_of_pos (by linarith only [hd,abs_le.mp hc,hH] :
      0 < W z - splitChord W z (x a) (x (a+1)) + d)]
    constructor <;> linarith only [hd,hd',abs_le.mp hc]
  have h₁ : z ∈ P.points P.wide V x i := mem_biUnion.mpr
    ⟨a,mem_Ico.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨hg,hv.2⟩⟩
  have h₂ : z ∈ P.points P.wide W x i := mem_biUnion.mpr
    ⟨a,mem_Ico.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨hg,hc.trans (hv.1.le.trans hv.2)⟩⟩
  have unique {v} (h : v < j) (h₁ : x v < z) (h₂ : z < x (v+1)) : v = a :=
    hx.refine_unique h hj h₁.le h₂ hl.le hr
  refine ⟨?_,?_,h₁,?_⟩
  · ext w
    by_cases hw : w = z
    · subst w
      rw [mem_erase]
      refine iff_of_false ?_ (fun h => h.1 rfl)
      intro h
      obtain ⟨v,_,h',_,h₃,h₄,h₅⟩ := points_mem h
      obtain rfl := unique (h'.trans_le hi) h₃ h₄
      exact hv.1.not_ge h₅
    rw [mem_erase,and_iff_right hw]
    exact points_away hx hV ho hi hw
  · ext w
    by_cases hw : w = z
    · subst w; exact iff_of_true h₁ h₂
    exact points_away hx hV ho hi hw
  intro b h₃ h₄
  ext w
  by_cases hw : w = z
  · subst w
    have hn (U : ℝ → ℝ) : z ∉ P.points P.H U x b := by
      intro h
      obtain ⟨v,hb',h',_,h₅,h₆,_⟩ := points_mem h
      have ht := unique (h'.trans_le h₄) h₅ h₆
      omega
    exact iff_of_false (hn V) (hn W)
  exact points_away hx hV ho h₄ hw

end BlockSpec
end OracleCount.GridCone
