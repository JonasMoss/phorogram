module
public import GridCounts.StableVisitEndRule
import Mathlib.Tactic

/-! # Conditional control of increments at interior contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At each lattice site first reveal the height, then test the two
subinterval bridges. Sum the conditional bound against the Gaussian
contact probabilities. This sum stays bounded as the mesh shrinks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Set
variable {u H α t Q A D : ℝ}

theorem measurableSet_visitRough (hu : 0 < u) (D A H b c : ℝ) :
    MeasurableSet {W : ℝ → ℝ | visitRough u D A H W b c} := by
  by_cases h : c-b ≤ D
  · simp only [visitRough,h,true_and]
    rw [ofPred_exists]
    simp_rw [← exists_prop,ofPred_exists]
    refine MeasurableSet.biUnion (sampleSites_finite 0 (b+u) (c-u) hu).countable ?_
    intro z _
    have hm : MeasurableSet {W : ℝ → ℝ | |W z - splitChord W z b c| ≤ A} :=
      measurableSet_le (by unfold splitChord; fun_prop) measurable_const
    simp only [exists_prop]
    exact hm.inter ((measurableSet_visitEnd u H b z).union (measurableSet_visitEnd u H z c))
  simp [visitRough,h]

theorem visitRough_trace {l r b c : ℝ} (hu : 0 < u) (hb : b ∈ Icc l r) (hc : c ∈ Icc l r)
    (p : Path × Path) :
    visitRough u D A H (slopeTrace l r p) b c ↔ visitRough u D A H (linePath p) b c := by
  unfold visitRough
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun hz => ?_
  have h : z ∈ Icc l r := by
    obtain ⟨_,h₁,h₂⟩ := hz
    exact ⟨by linarith [hb.1],by linarith [hc.2]⟩
  refine and_congr ?_ (or_congr (visitEnd_trace hu hb h p) (visitEnd_trace hu h hc p))
  have ht (v) (hv : v ∈ Icc l r) : slopeTrace l r p v = linePath p v - linePath p l :=
    by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
  rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
  ring_nf

private theorem visit_rough_site {l b z c : ℝ} (h : visitTailRule α u H)
    (ha : 0 < α) (hl : l ≤ b) (hb : b < z) (hc : z < c) (hA : 0 < A)
    (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    let G := {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E}
    let F := {p | p ∈ G ∧ |linePath p z - splitChord (linePath p) z b c| ≤ A}
    lineLaw.real {p | p ∈ F ∧ (visitEnd u H (linePath p) b z ∨ visitEnd u H (linePath p) z c)} ≤
      lineLaw.real G * (2*α) * (2*A / √((z-b)*(c-z)/(c-b))) := by
  intro G F
  let T (d e : ℝ) := {p | p ∈ F ∧ visitEnd u H (linePath p) d e}
  have hT {d e : ℝ} (hd : b ≤ d) (hde : d < e) (he : e ≤ c)
      (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hz : ∀ W : ℝ → ℝ, f (W d-W b,W e-W b) = W z-W b) :
      lineLaw.real (T d e) ≤ lineLaw.real F * α := by
    let V := {w : (ℝ → ℝ) × ℝ × ℝ × ℝ | (w.1,w.2.1) ∈ E ∧
      |f w.2.2 - (z-b)/(c-b)*w.2.1| ≤ A}
    have hV : MeasurableSet V := (hE.preimage
      (show Measurable (fun w : (ℝ → ℝ) × ℝ × ℝ × ℝ => (w.1,w.2.1)) by fun_prop)).inter
      (show MeasurableSet {w : (ℝ → ℝ) × ℝ × ℝ × ℝ | |f w.2.2 - (z-b)/(c-b)*w.2.1| ≤ A}
        from measurableSet_le (by fun_prop) measurable_const)
    have heq : {p | (slopeTrace l b p, linePath p c-linePath p b,
        linePath p d-linePath p b, linePath p e-linePath p b) ∈ V} = F := by
      ext p
      simp only [V,F,G,mem_ofPred_eq,hz,splitChord]
      ring_nf
    have hh := h hl hd hde he V hV
    dsimp only at hh
    rw [heq] at hh
    exact hh
  have h₁ := hT le_rfl hb hc.le Prod.snd measurable_snd (fun _ => rfl)
  have h₂ := hT hb.le hc le_rfl Prod.fst measurable_fst (fun _ => rfl)
  refine (measureReal_mono (s₂ := T b z ∪ T z c) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · rintro p ⟨hp,hp'|hp'⟩
    · exact .inl ⟨hp,hp'⟩
    exact .inr ⟨hp,hp'⟩
  have hf : lineLaw.real F ≤ _ := side_bridge hl hb hc hA.le E hE
  exact (add_le_add (mul_le_mul_of_nonneg_right hf ha.le)
    (mul_le_mul_of_nonneg_right hf ha.le)).trans_eq (by ring)

theorem visitTailRule.rough (h : visitTailRule α u H) (ha : 0 < α) (ht : 0 < t)
    (hu : 0 < u) (hut : u*t^5 = 1) (hQ : 0 < Q) (hA : 0 < A) :
    SideRule (2*α*(16*A*√Q)) (visitRough u (Q/t^2) (A/t^4) H) := by
  refine ⟨fun _ _ => measurableSet_visitRough hu _ _ _ _ _,
    fun hb hc => visitRough_trace hu hb hc,?_⟩
  intro l b c hl hbc E hE
  by_cases hs : c-b ≤ Q/t^2
  · let S := sampleSites_finite 0 (b+u) (c-u) hu
    let I := S.toFinset
    let G := {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E}
    let F (z : ℝ) := {p | (p ∈ G ∧ |linePath p z - splitChord (linePath p) z b c| ≤ A/t^4) ∧
      (visitEnd u H (linePath p) b z ∨ visitEnd u H (linePath p) z c)}
    have hI {z} (hz : z ∈ I) := S.mem_toFinset.mp hz
    have hd (z) (hz : z ∈ I) : u ≤ min (z-b) (c-z) ∧ min (z-b) (c-z) ≤ Q/t^2 := by
      obtain ⟨_,h₁,h₂⟩ := hI hz
      exact ⟨le_min (by linarith) (by linarith),(min_le_left _ _).trans (by linarith)⟩
    have hf (z) (hz : z ∈ I) : lineLaw.real (F z) ≤
        lineLaw.real G * (2*α) * (2*(A/t^4)/√((z-b)*(c-z)/(c-b))) := by
      obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (hu.trans_le (hd z hz).1)
      exact visit_rough_site h ha hl (sub_pos.mp hz₁) (sub_pos.mp hz₂) (by positivity) E hE
    refine (measureReal_mono (μ := lineLaw) (s₂ := ⋃ z ∈ I, F z) ?_ (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le I F).trans ((Finset.sum_le_sum hf).trans ?_))
    · rintro p ⟨hp,_,z,hz,hr,hz'⟩
      exact mem_biUnion (S.mem_toFinset.mpr hz) ⟨⟨hp,hr⟩,hz'⟩
    rw [← Finset.mul_sum,← mul_assoc _ (2*α) (16*A*√Q)]
    exact mul_le_mul_of_nonneg_left (rim_sum ht hu hut hQ hA hbc I
      (fun z hz v hv => lattice_sep 0 hu _ (hI hz).1 _ (hI hv).1) hd)
      (mul_nonneg measureReal_nonneg (by positivity))
  simp only [visitRough,hs,false_and,and_false,ofPred_false,measureReal_empty]
  exact mul_nonneg measureReal_nonneg (by positivity)

end OracleCount.GridCone
