module
public import GridCounts.PathEmpirical
import Mathlib.Tactic

/-! # A dense grid controls the full window path

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
A strict-left count for a finite sample is constant immediately
before each point, including the point itself. Take limits along
the grid from the left and check the left endpoint separately.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

private theorem path_count_before {l r : ℝ} (w : Batch) (x : Icc l r) :
    ∀ᶠ y in 𝓝[<] x, localRecord (Ico l r) w ⟨Ico l y.val,measurableSet_Ico⟩ =
      localRecord (Ico l r) w ⟨Ico l x.val,measurableSet_Ico⟩ := by
  have h (i : Fin w.1) : ∀ᶠ y in 𝓝[<] x, w.2 i < y.val ↔ w.2 i < x.val := by
    rcases lt_or_ge (w.2 i) x.val with hi | hi
    · have hlt : ∀ᶠ y : Icc l r in 𝓝 x, w.2 i < y.val :=
        continuous_subtypeVal.continuousAt.tendsto.eventually (lt_mem_nhds hi)
      filter_upwards [hlt.filter_mono nhdsWithin_le_nhds] with y hy
      exact iff_of_true hy hi
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact iff_of_false (not_lt.mpr ((show y.val < x.val from hy).le.trans hi)) (not_lt.mpr hi)
  filter_upwards [eventually_all.mpr h] with y hy
  unfold localRecord countIn
  simp only [mem_inter_iff,mem_Ico,hy]

theorem path_dense_bound {f : ℝ → ℝ} (hf : H1Density f) {l r T ρ : ℝ} {n : ℕ}
    (hl : 0 ≤ l) (hr : r ≤ 1) {d : ℕ → Icc l r} (hd : DenseRange d)
    (h0 : ∃ i, (d i).val = l) (w : Batch) (g : C(↥(Icc l r),ℝ))
    (h : ∀ i, |windowPath (densLaw f) n T l (localRecord (Ico l r) w) (d i).val - g (d i)| ≤ ρ)
    (x : Icc l r) :
    |windowPath (densLaw f) n T l (localRecord (Ico l r) w) x.val - g x| ≤ ρ := by
  obtain ⟨i,hi⟩ := h0
  rcases x.property.1.eq_or_lt with he | hx
  · rw [← (Subtype.ext (hi.trans he) : d i = x)]
    exact h i
  have hix : d i < x := show (d i).val < x.val from hi.trans_lt hx
  let F (y : Icc l r) :=
    |windowPath (densLaw f) n T l (localRecord (Ico l r) w) y.val - g y|
  let k := localRecord (Ico l r) w ⟨Ico l x.val,measurableSet_Ico⟩
  let G (y : Icc l r) :=
    |((k:ℝ) - n * (prim (ext f) y.val - prim (ext f) l)) / T - g y|
  have hg : Continuous G := by
    have := prim_cont hf.dens.cont
    unfold G
    fun_prop
  have heq (y : Icc l r) (hy : localRecord (Ico l r) w ⟨Ico l y.val,measurableSet_Ico⟩ = k) :
      F y = G y := by
    unfold F G windowPath
    rw [path_mass hf hl y.property.1 (y.property.2.trans hr),hy]
  change F x ≤ ρ
  rw [heq x rfl]
  by_contra! hlt
  have hgt : ∀ᶠ y in 𝓝 x, ρ < G y := hg.continuousAt.tendsto.eventually (lt_mem_nhds hlt)
  have hbad : ∀ᶠ y in 𝓝[<] x, ρ < F y := by
    filter_upwards [path_count_before w x,hgt.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact hy'.trans_eq (heq y hy).symm
  obtain ⟨u,hu,hu'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hix).mp hbad
  obtain ⟨j,hj⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hu)
  exact (hu' hj).not_ge (h j)

end OracleCount.GridCone
