module
public import GridCounts.StableLongBridgeUnion
public import GridCounts.StableSignedChord
import Mathlib.Tactic

/-! # An avoided cell at a fixed signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first-contact comparison applies at either sign when each trial can
pay the extra price from the improvement in splitting the crossing bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def signedReady (S : Set ℝ) (a c u r η v : ℝ) (N : ℕ) (b A B : ℝ) :=
  a ≤ b ∧ b < c ∧ (N:ℝ)*u ≤ η*(c-b) ∧ A < b ∧ c ≤ B ∧
  ∀ i : ℕ, i < N → b+(i+1:ℝ)*u ∈ S ∧ r < splitRadius (b+(i+1:ℝ)*u) A B ∧
    v + (B-A)/((b+(i+1:ℝ)*u-A)*(B-(b+(i+1:ℝ)*u))) *
      (r^2 - (splitRadius (b+(i+1:ℝ)*u) A B)^2) < 0

def signedContact (S : Set ℝ) (L a c u r η v : ℝ) (N : ℕ) (b A B : ℝ) (W : ℝ → ℝ) :=
  signedCross S L a c A B v W ∧
  (|splitChord W b A B - W b| + r)^2 ≤ η/4*u ∧
  (splitChord W c A B - W c)^2*(N*u) ≤ η/4*(c-b)^2

def signedCell (S : Set ℝ) (L a c u r η v : ℝ) (N : ℕ) : Set (Path × Path) :=
  {p | (∃ b ∈ S ∩ Icc 0 L, ∃ A ∈ S ∩ Icc 0 L, ∃ B ∈ S ∩ Icc 0 L,
      signedReady S a c u r η v N b A B ∧
      signedContact S L a c u r η v N b A B (outsideTrace b c p)) ∧
    ¬ signedHit S L a c v p}

variable {S : Set ℝ} {a b c A B L u r η v : ℝ} {N : ℕ}

private theorem signedContact_measurable (hs : (S ∩ Icc 0 L).Finite) :
    MeasurableSet {W | signedContact S L a c u r η v N b A B W} := by
  have hm : MeasurableSet {W | signedCross S L a c A B v W} := by
    let Q (x : ℕ → ℝ) (j : ℕ) := ∃ i < j, x i = A ∧ x (i+1) = B
    have hf : ((S \ Set.Ioo a c) ∩ Icc 0 L).Finite :=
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

theorem signed_cell_bound (hs : (S ∩ Icc 0 L).Finite)
    (ha : 0 ≤ a) (hu : 0 < u) (hr : 0 ≤ r) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hn : 0 < N) (hc : √(2*π*u) ≤ 2*η*r*√N) :
    MeasurableSet (signedCell S L a c u r η v N) ∧
      lineLaw.real (signedCell S L a c u r η v N) ≤
        8*η*lineLaw.real {p | signedHit S L a c v p} := by
  let J := hs.toFinset
  let I := (J ×ˢ J ×ˢ J).filter (fun e =>
    signedReady S a c u r η v N e.1 e.2.1 e.2.2)
  let E := fun e : ℝ × ℝ × ℝ =>
    {W | signedContact S L a c u r η v N e.1 e.2.1 e.2.2 W}
  let V := {p | signedHit S L a c v p}
  let U := ⋃ e ∈ I, outsideTrace e.1 c ⁻¹' E e
  have he : signedCell S L a c u r η v N = U \ V := by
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
  have hV : MeasurableSet V := measurableSet_signedHit hs _ _ _
  have hE (i : ℝ × ℝ × ℝ) (_ : i ∈ I) : MeasurableSet (E i) := signedContact_measurable hs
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
  exact signed_chord_visit hs hab (ha.trans hab) hbc hu hr hη hη' hn hN hc hl hu' hz
    hQ (fun _ h => (hsub h).1) (fun _ h => (hsub h).2.1) (fun _ h => (hsub h).2.2)

end OracleCount.GridCone
