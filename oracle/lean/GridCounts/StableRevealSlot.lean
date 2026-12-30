module
public import GridCounts.StableRevealPivot
import Mathlib.Tactic

/-! # A signed bridge with a predicted endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Given an observation time, the zero-price optimum on the exterior
determines the endpoint by an arbitrary rule. Compare all possible
signed chords predicting a split using the same bridge.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

def revealChoice (S : Set ℝ) (L a c b e s g : ℝ) (rule : ℝ → Finset ℝ → ℝ)
    (W : ℝ → ℝ) : Prop :=
  revealPivot S L a c b s g W ∧ tollTailChoice (S \ Set.Ioo b c) 0 L b e rule W

def revealSlot (S : Set ℝ) (L a c b e s g u r η v : ℝ) (N : ℕ) (rule : ℝ → Finset ℝ → ℝ) :
    Set (Path × Path) :=
  {p | revealChoice S L a c b e s g rule (outsideTrace b c p) ∧
    (∃ A ∈ S ∩ Icc 0 e, ∃ B ∈ S ∩ Icc 0 e,
      signedReady S b c u r η v N b A B ∧
      signedContact S e b c u r η v N b A B (outsideTrace b c p)) ∧
    ¬ signedHit S e b c v p}

theorem measurableSet_revealChoice (hs : (S ∩ Icc 0 L).Finite) (a c b e s g : ℝ)
    (rule : ℝ → Finset ℝ → ℝ) :
    MeasurableSet {W | revealChoice S L a c b e s g rule W} :=
  (measurableSet_revealPivot hs a c b s g).inter (measurableSet_tollTailChoice (Y:=id)
    (hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))
    (fun t _ => measurable_pi_apply t) b e rule)

private theorem revealContact_measurable (hs : (S ∩ Icc 0 e).Finite) :
    MeasurableSet {W | signedContact S e b c u r η v N b A B W} := by
  have hm : MeasurableSet {W | signedCross S e b c A B v W} := by
    let Q (x : ℕ → ℝ) (j : ℕ) := ∃ i < j, x i = A ∧ x (i+1) = B
    have hf : ((S \ Set.Ioo b c) ∩ Icc 0 e).Finite :=
      hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    exact measurableSet_signed_best (Y:=id) hf (fun z _ => measurable_pi_apply z) Q v
  unfold signedContact
  simp only [Set.ofPred_and]
  refine hm.inter ((measurableSet_le ?_ measurable_const).inter
    (measurableSet_le ?_ measurable_const))
  · unfold splitChord
    fun_prop
  unfold splitChord
  fun_prop

theorem reveal_slot_bound (hs : (S ∩ Icc 0 L).Finite) (hb : 0 ≤ b) (he : e ≤ L)
    (hu : 0 < u) (hr : 0 ≤ r) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hn : 0 < N) (hc : √(2*π*u) ≤ 2*η*r*√N) (rule : ℝ → Finset ℝ → ℝ) :
    MeasurableSet (revealSlot S L a c b e s g u r η v N rule) ∧
      lineLaw.real (revealSlot S L a c b e s g u r η v N rule) ≤
        8*η*lineLaw.real {p | revealChoice S L a c b e s g rule (outsideTrace b c p)} := by
  have hf := hs.subset (Set.inter_subset_inter_right S (Set.Icc_subset_Icc le_rfl he))
  let J := hf.toFinset
  let I := (J ×ˢ J).filter (fun t => signedReady S b c u r η v N b t.1 t.2)
  let E (t : ℝ × ℝ) := {W | revealChoice S L a c b e s g rule W ∧
    signedContact S e b c u r η v N b t.1 t.2 W}
  let V := {p | signedHit S e b c v p}
  let U := ⋃ t ∈ I, outsideTrace b c ⁻¹' E t
  have hu' : revealSlot S L a c b e s g u r η v N rule = U \ V := by
    ext p
    constructor
    · rintro ⟨hp,⟨A,hA,B,hB,ht,hw⟩,hn⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr
        ⟨hf.mem_toFinset.mpr hA,hf.mem_toFinset.mpr hB⟩,ht⟩,hp,hw⟩,hn⟩
    rintro ⟨hp,hn⟩
    obtain ⟨⟨A,B⟩,ht,hp,hw⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hj,ht⟩ := mem_filter.mp ht
    exact ⟨hp,⟨A,hf.mem_toFinset.mp (mem_product.mp hj).1,
      B,hf.mem_toFinset.mp (mem_product.mp hj).2,ht,hw⟩,hn⟩
  have hV : MeasurableSet V := measurableSet_signedHit hf _ _ _
  have hE (i : ℝ × ℝ) (_ : i ∈ I) : MeasurableSet (E i) :=
    (measurableSet_revealChoice hs _ _ _ _ _ _ rule).inter (revealContact_measurable hf)
  rw [hu']
  refine ⟨(MeasurableSet.biUnion I.countable_toSet fun i hi =>
    (hE i hi).preimage (measurable_outsideTrace _ _)).diff hV,?_⟩
  refine le_trans (longBridge_union (s:=fun _ => b) (c:=c) (K:=8*η) ?_ hb hE hV ?_)
    (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))
  · intro i hi
    exact ⟨le_rfl,(mem_filter.mp hi).2.2.1⟩
  · rintro ⟨A,B⟩ hi Q hQ hsub
    obtain ⟨_,hbc,hN,hl,hh,hz⟩ := (mem_filter.mp hi).2
    exact signed_chord_visit hf le_rfl hb hbc hu hr hη hη' hn hN hc hl hh hz hQ
      (fun _ h => (hsub h).2.1) (fun _ h => (hsub h).2.2.1) (fun _ h => (hsub h).2.2.2)
  intro p hp
  obtain ⟨_,_,h⟩ := Set.mem_iUnion₂.mp hp.1
  exact h.1

end OracleCount.GridCone
