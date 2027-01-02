module
public import GridCounts.StableLongBridgeUnion
public import GridCounts.StableSlideHitSum
import Mathlib.Tactic

/-! # An avoided cell with an exterior near contact

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Range over all possible crossing edges and test sites at once. No bound
on the number of choices is needed, even in a tie.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def longBridgeReady (S : Set ℝ) (a c u r η : ℝ) (N : ℕ) (b A B : ℝ) :=
  a ≤ b ∧ b < c ∧ (N:ℝ)*u ≤ η*(c-b) ∧ A < b ∧ c ≤ B ∧
  ∀ i : ℕ, i < N → b+(i+1:ℝ)*u ∈ S ∧ r < splitRadius (b+(i+1:ℝ)*u) A B

def longBridgeContact (S : Set ℝ) (L a c u r η : ℝ) (N : ℕ) (b A B : ℝ) (W : ℝ → ℝ) :=
  longBridgeCross S L a c A B W ∧
  (|splitChord W b A B - W b| + r)^2 ≤ η/4*u ∧
  (splitChord W c A B - W c)^2*(N*u) ≤ η/4*(c-b)^2

def longBridgeCell (S : Set ℝ) (L a c u r η : ℝ) (N : ℕ) : Set (Path × Path) :=
  {p | (∃ b ∈ S ∩ Icc 0 L, ∃ A ∈ S ∩ Icc 0 L, ∃ B ∈ S ∩ Icc 0 L,
      longBridgeReady S a c u r η N b A B ∧
      longBridgeContact S L a c u r η N b A B (outsideTrace b c p)) ∧
    ¬ slideHit S L a c 0 p}

variable {S : Set ℝ} {a b c A B L u r η : ℝ} {N : ℕ}

private theorem contact_measurable (hs : (S ∩ Icc 0 L).Finite) :
    MeasurableSet {W | longBridgeContact S L a c u r η N b A B W} := by
  have hm : MeasurableSet {W | longBridgeCross S L a c A B W} := by
    let Q (_ : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) := ∃ i < j, x i = A ∧ x (i+1) = B
    have hf : ((S \ Set.Ioo a c) ∩ Icc 0 L).Finite :=
      hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    refine measurableSet_optimal_route (W:=id) hf (fun z _ => measurable_pi_apply z) Q
      (fun x j _ => MeasurableSet.const _) ?_
    rintro x y j _ _ he W ⟨i,hi,ha,hb⟩
    exact ⟨i,hi,(he i hi.le).symm.trans ha,(he (i+1) hi).symm.trans hb⟩
  unfold longBridgeContact
  simp only [Set.ofPred_and]
  refine hm.inter ((measurableSet_le ?_ measurable_const).inter
    (measurableSet_le ?_ measurable_const))
  · unfold splitChord
    fun_prop
  unfold splitChord
  fun_prop

theorem longBridge_cell_bound (hs : (S ∩ Icc 0 L).Finite)
    (ha : 0 ≤ a) (hu : 0 < u) (hr : 0 ≤ r) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hn : 0 < N) (hc : √(2*π*u) ≤ 2*η*r*√N) :
    MeasurableSet (longBridgeCell S L a c u r η N) ∧
      lineLaw.real (longBridgeCell S L a c u r η N) ≤
        8*η*lineLaw.real {p | slideHit S L a c 0 p} := by
  let J := hs.toFinset
  let I := (J ×ˢ J ×ˢ J).filter (fun e =>
    longBridgeReady S a c u r η N e.1 e.2.1 e.2.2)
  let E := fun e : ℝ × ℝ × ℝ =>
    {W | longBridgeContact S L a c u r η N e.1 e.2.1 e.2.2 W}
  let V := {p | slideHit S L a c 0 p}
  let U := ⋃ e ∈ I, outsideTrace e.1 c ⁻¹' E e
  have he : longBridgeCell S L a c u r η N = U \ V := by
    ext p
    refine and_congr_left' ?_
    constructor
    · rintro ⟨b,hb,A,hA,B,hB,hg,hw⟩
      exact Set.mem_iUnion₂.mpr ⟨(b,A,B),mem_filter.mpr ⟨mem_product.mpr
        ⟨hs.mem_toFinset.mpr hb,mem_product.mpr
          ⟨hs.mem_toFinset.mpr hA,hs.mem_toFinset.mpr hB⟩⟩,hg⟩,hw⟩
    intro hp
    obtain ⟨⟨b,A,B⟩,hm,hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hj,hg⟩ := mem_filter.mp hm
    obtain ⟨hb,hz⟩ := mem_product.mp hj
    exact ⟨b,hs.mem_toFinset.mp hb,A,hs.mem_toFinset.mp (mem_product.mp hz).1,
      B,hs.mem_toFinset.mp (mem_product.mp hz).2,hg,hp⟩
  have hV : MeasurableSet V := measurableSet_slideHit hs _ _ _
  have hE (i : ℝ × ℝ × ℝ) (_ : i ∈ I) : MeasurableSet (E i) := contact_measurable hs
  rw [he]
  constructor
  · exact (MeasurableSet.biUnion I.countable_toSet fun i hi =>
      (hE i hi).preimage (measurable_outsideTrace _ _)).diff hV
  refine le_trans (longBridge_union (s:=Prod.fst) (c:=c) (K:=8*η) ?_ ha hE hV ?_)
    (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) (by positivity))
  · intro e he
    exact ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).2.2.1⟩
  rintro ⟨b,A,B⟩ hi Q hQ hsub
  obtain ⟨hab,hbc,hN,hl,hu',hz⟩ := (mem_filter.mp hi).2
  exact longBridge_chord_visit hs hab (ha.trans hab) hbc hu hr hη hη' hn hN hc hl hu' hz
    hQ (fun _ h => (hsub h).1) (fun _ h => (hsub h).2.1) (fun _ h => (hsub h).2.2)

end OracleCount.GridCone
