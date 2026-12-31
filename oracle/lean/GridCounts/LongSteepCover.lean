module
public import GridCounts.LongTiling
public import GridCounts.LongCover
public import GridCounts.LongExample
import Mathlib.Tactic

/-! # A cover for densities steep on the whole interval

For oracle/notes/ratio-one-general.md, §§2–3. The windows cover
[3ζ,1-3ζ]. Only two endpoint intervals need the short-gap bound.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem sample_steep_cover {T G : ℕ → ℝ} {f : ℝ → ℝ} {δ ζ R : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (h : SampleRegime T G)
    (hd : 0 < δ) (hz : 0 < ζ) (hz' : 6*ζ ≤ 1) (hR : 0 < R) (hs : SteepOn 0 1 δ f) :
    ∀ᶠ n in atTop, ∀ a, ∃ k : ℕ, 0 < k ∧
      ∃ v : GuardedCover n k 2 0 (T n) (G n) a δ ζ R f,
        (∑ i, (1 + T n*(v.U i-v.L i))) = 2 + 6*ζ*T n := by
  filter_upwards [sample_steep_tiles hf h hd hz hR,h.long_width hz] with n hn hm
  intro a
  obtain ⟨d,_,_,hd',ht⟩ := hn
  obtain ⟨w⟩ := ht a 0 1 le_rfl le_rfl hs
  have hcov : Icc (3*ζ) (1-3*ζ) ⊆ ⋃ i, Icc (w.W i).L (w.W i).U :=
    (Icc_subset_Icc (by linarith [hm.2.1,hm.2.2.1]) (by linarith)).trans w.cover
  obtain ⟨i,_⟩ := mem_iUnion.mp (hcov (left_mem_Icc.mpr (by linarith)))
  let L : Fin 2 → ℝ := ![0,1-3*ζ]
  let U : Fin 2 → ℝ := ![3*ζ,1]
  have hshort : ∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1 := by
    intro j
    fin_cases j <;> simp [L,U] <;> constructor <;> linarith
  have hgap : Icc (0:ℝ) 1 \ (⋃ i, Icc (w.W i).L (w.W i).U) ⊆ ⋃ i, Icc (L i) (U i) := by
    rintro t ⟨⟨hl,hu⟩,ht⟩
    by_cases he : t ≤ 3*ζ
    · exact mem_iUnion.mpr ⟨0,hl,he⟩
    · exact mem_iUnion.mpr ⟨1,le_of_not_gt (fun hh => ht (hcov ⟨le_of_not_ge he,hh.le⟩)),hu⟩
  refine ⟨w.k,Nat.zero_lt_of_lt i.isLt,
    ⟨w.W,L,U,Fin.elim0,Fin.elim0,hR,w.ordered,w.guard,hshort,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,hgap.trans subset_union_left⟩,?_⟩
  change (∑ i, (1 + T n*(U i-L i))) = _
  simp [Fin.sum_univ_two,L,U]
  ring

theorem linear_guarded_cover {δ ζ R : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : 0 < ζ) (hz' : 6*ζ ≤ 1) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ a, ∃ k : ℕ, 0 < k ∧
      ∃ v : GuardedCover n k 2 0 (cubeTime n) (visitGrid n) a δ ζ R density,
        (∑ i, (1 + cubeTime n*(v.U i-v.L i))) = 2 + 6*ζ*cubeTime n := by
  apply sample_steep_cover (by unfold density; fun_prop) integer_sample_regime hd hz hz' hR
  refine ⟨by unfold density; fun_prop,by unfold density; fun_prop,Or.inl ?_⟩
  intro t _
  have ht : HasDerivAt density 1 t := (hasDerivAt_id' t).const_add _
  exact ht.deriv.symm ▸ hd'

end OracleCount.GridCone
