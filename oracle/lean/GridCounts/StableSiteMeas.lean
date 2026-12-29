module
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # Measurability of the forced-site and split-shell tests

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Use a finite list of candidate edge sets independent of the heights.
No tie breaking or measurability outside the lattice is required.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ → ℝ}

private theorem measurable_optimal_edges (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a))
    (P : (ℕ → ℝ) → ℕ → Prop) {Q : Ω → Finset (ℝ × ℝ) → Prop}
    (hq : ∀ E ∈ edgeFamily S l r P, MeasurableSet {ω | Q ω E}) :
    MeasurableSet {ω | ∀ ⦃x j⦄, Route S l r x j → P x j →
      BestPath S (fee (W ω) id 0) x j → Q ω (routeEdges x j)} := by
  let F := fun ω => fee (W ω) id 0
  let C := fun (E : Finset (ℝ × ℝ)) ω => ∑ e ∈ E, F ω e.1 e.2
  let M := fun ω => sInf (routeCosts S l r (fun _ _ => True) (F ω))
  have hF (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      Measurable (fun ω => F ω a b) := by
    have h₁ := hw a ha
    have h₂ := hw b hb
    unfold F fee energy
    fun_prop
  have hm : Measurable M := measurable_routeMinimum hs hF _
  have hc (E : edgeFamily S l r P) : Measurable (C E) := by
    obtain ⟨_,x,j,hx,_,rfl⟩ := E
    refine Finset.measurable_sum _ ?_
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hij := (Finset.mem_Ico.mp hi).2
    exact hF _ (hx.site hij.le) _ (hx.site hij) (hx.inc _ hij)
  have he (ω : Ω) :
      (∀ ⦃x j⦄, Route S l r x j → P x j → BestPath S (F ω) x j → Q ω (routeEdges x j)) ↔
        ∀ E : edgeFamily S l r P, C E ω = M ω → Q ω E := by
    constructor
    · rintro h ⟨_,x,j,hx,hp,rfl⟩ hcost
      change (∑ e ∈ routeEdges x j, F ω e.1 e.2) = M ω at hcost
      rw [hx.sum_edges] at hcost
      refine h hx hp ⟨hx.mem,hx.inc,?_⟩
      intro y m h₀ h₁ hy hi
      rw [hcost]
      exact (hx.minimum (P := fun _ _ => True) trivial hs (F ω)).2
        (mem_routeCosts.mpr ⟨y,m,⟨h₀.trans hx.left,h₁.trans hx.right,hy,hi⟩,trivial,rfl⟩)
    · intro h x j hx hp hb
      refine h ⟨_,x,j,hx,hp,rfl⟩ ?_
      change (∑ e ∈ routeEdges x j, F ω e.1 e.2) = M ω
      rw [hx.sum_edges]
      have hmin := hx.minimum (P := fun _ _ => True) trivial hs (F ω)
      obtain ⟨y,m,hy,_,hc'⟩ := mem_routeCosts.mp hmin.1
      exact le_antisymm
        ((hb.best y m (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm)
          hy.mem hy.inc).trans_eq hc')
        (hmin.2 (mem_routeCosts.mpr ⟨x,j,hx,trivial,rfl⟩))
  have := (edgeFamily_finite hs P).to_subtype
  change MeasurableSet {ω | ∀ ⦃x j⦄, Route S l r x j → P x j →
    BestPath S (F ω) x j → Q ω (routeEdges x j)}
  simp_rw [he]
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun E => (measurableSet_eq_fun (hc E) hm).imp (hq E E.property)

theorem measurableSet_splitUsed (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p : ℝ) :
    MeasurableSet {ω | splitUsed S l r p (W ω)} := by
  have h := measurable_optimal_edges hs hw (avoiding p) (Q := fun _ _ => False)
    (fun _ _ => MeasurableSet.const _)
  refine h.congr ?_
  ext ω
  simp only [mem_ofPred_eq,avoiding,splitUsed]
  constructor
  · intro ha x j hx hb
    exact by_contra fun hn => ha hx hn hb
  · intro ha x j hx hn hb
    exact hn (ha hx hb)

theorem measurableSet_splitShell (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p D η : ℝ) :
    MeasurableSet {ω | splitShell S l r p D η (W ω)} := by
  by_cases hp : p ∈ S ∩ Ioo l r
  · have hwp := hw p ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
    let Q := fun ω (E : Finset (ℝ × ℝ)) => ∃ e : E, splitBand (W ω) p D η e.val.1 e.val.2
    have hq (E) (hE : E ∈ edgeFamily S l r (fun _ _ => True)) :
        MeasurableSet {ω | Q ω E} := by
      obtain ⟨x,j,hx,_,rfl⟩ := hE
      unfold Q
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      rintro ⟨e,he⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have hij := (Finset.mem_Ico.mp hi).2
      have hm : Measurable (fun ω => |W ω p - splitChord (W ω) p (x i) (x (i+1))|) := by
        have h₁ := hw _ (hx.site hij.le)
        have h₂ := hw _ (hx.site hij)
        unfold splitChord
        fun_prop
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter ((measurableSet_le measurable_const hm).inter
          (measurableSet_le hm measurable_const))))
    have h := measurable_optimal_edges hs hw (fun _ _ => True) hq
    refine h.congr ?_
    ext ω
    simp only [mem_ofPred_eq,splitShell,hp,true_and]
    constructor
    · intro ha x j hx hb
      obtain ⟨⟨e,he⟩,hband⟩ := ha hx trivial hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨i,(Finset.mem_Ico.mp hi).2,hband⟩
    · intro ha x j hx _ hb
      obtain ⟨i,hi,hband⟩ := ha hx hb
      exact ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨Nat.zero_le _,hi⟩,rfl⟩⟩,hband⟩
  · simp [splitShell,hp]

end OracleCount.GridCone
