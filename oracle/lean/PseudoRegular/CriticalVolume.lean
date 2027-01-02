module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Zero volume at the critical exponent

At the critical scaling, total expected child volume equals expected parent volume.
Hence distinct children overlap in zero volume almost surely. The only probabilistic
input still needed for a null parent is a positive chance of overlap for one pair
whenever the parent has positive expected volume. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι]
    {P : Measure Ω} {μ : Measure X}

/-- Excess in the sum of a finite cover pays for each pairwise intersection. -/
theorem volume_cover_overlap {A : Set X} {B : ι → Set X} {i j : ι}
    (hc : A ⊆ ⋃ k, B k) (hi : MeasurableSet (B i)) (hne : i ≠ j) :
    μ A + μ (B i ∩ B j) ≤ ∑ k, μ (B k) := by
  classical
  let I := Finset.univ.erase i
  let S := ⋃ k ∈ I, B k
  have ha : A ⊆ B i ∪ S := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hc hx)
    by_cases h : k = i
    · exact Or.inl (h ▸ hk)
    · exact Or.inr (mem_biUnion (by simp [I,h] : k ∈ I) hk)
  have hj : B j ⊆ S := fun _ hx => mem_biUnion (by simp [I,hne.symm] : j ∈ I) hx
  calc
    _ ≤ μ (B i ∪ S) + μ (B i ∩ S) :=
      add_le_add (measure_mono ha) (measure_mono (inter_subset_inter_right _ hj))
    _ = μ (B i) + μ S := measure_union_add_inter' hi S
    _ ≤ μ (B i) + ∑ k ∈ I, μ (B k) := by
      exact add_le_add le_rfl (measure_biUnion_finset_le I B)
    _ = _ := Finset.add_sum_erase _ (fun k => μ (B k)) (Finset.mem_univ i)

variable {A : Ω → Set X} {B : ι → Ω → Set X}

/-- The child and parent images may be arbitrary random sets. No joint
measurability of the intersection volumes is required. -/
theorem critical_overlap_null
    (hc : ∀ᵐ ω ∂P, A ω ⊆ ⋃ k, B k ω)
    (hm : ∀ i, ∀ᵐ ω ∂P, MeasurableSet (B i ω))
    (hv : ∀ i, Measurable fun ω => μ (B i ω))
    (hf : (∫⁻ ω, μ (A ω) ∂P) ≠ ∞)
    (he : ∑ i, (∫⁻ ω, μ (B i ω) ∂P) ≤ ∫⁻ ω, μ (A ω) ∂P)
    {i j : ι} (hne : i ≠ j) :
    ∀ᵐ ω ∂P, μ (B i ω ∩ B j ω) = 0 := by
  let G := fun ω => ∑ i, μ (B i ω)
  have hg : Measurable G := Finset.measurable_fun_sum _ (f := fun i ω => μ (B i ω)) fun i _ => hv i
  have hg' : (∫⁻ ω, G ω ∂P) ≤ ∫⁻ ω, μ (A ω) ∂P := by
    simpa only [G, lintegral_finsetSum _ (f := fun i ω => μ (B i ω)) (fun i _ => hv i)] using he
  have hb : ∀ᵐ ω ∂P, μ (A ω) + μ (B i ω ∩ B j ω) ≤ G ω := by
    filter_upwards [hc, hm i] with ω ha hi using
      volume_cover_overlap (B := fun k => B k ω) ha hi hne
  have heq := ae_eq_of_ae_le_of_lintegral_le (hb.mono fun _ ho =>
    (le_add_right le_rfl).trans ho) hf hg.aemeasurable hg'
  filter_upwards [hb,heq,ae_lt_top hg (ne_top_of_le_ne_top hf hg')] with ω h h' hfin
  change μ (A ω) = G ω at h'
  rw [h'] at h
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfin.ne).mp (by simpa using h))

/-- At critical scaling, an overlap witness forces the parent image to be null. -/
theorem critical_volume_null
    (hc : ∀ᵐ ω ∂P, A ω ⊆ ⋃ k, B k ω)
    (hm : ∀ i, ∀ᵐ ω ∂P, MeasurableSet (B i ω))
    (hv : ∀ i, Measurable fun ω => μ (B i ω))
    (ha : AEMeasurable (fun ω => μ (A ω)) P)
    (hf : (∫⁻ ω, μ (A ω) ∂P) ≠ ∞)
    (he : ∑ i, (∫⁻ ω, μ (B i ω) ∂P) ≤ ∫⁻ ω, μ (A ω) ∂P)
    (hw : 0 < (∫⁻ ω, μ (A ω) ∂P) →
      ∃ i j, i ≠ j ∧ 0 < P {ω | 0 < μ (B i ω ∩ B j ω)}) :
    ∀ᵐ ω ∂P, μ (A ω) = 0 := by
  apply (lintegral_eq_zero_iff' ha).mp
  by_contra hn
  obtain ⟨i,j,hne,hp⟩ := hw (pos_iff_ne_zero.mpr hn)
  have hz := ae_iff.mp (critical_overlap_null hc hm hv hf he hne)
  exact hp.ne' (measure_mono_null (fun _ h => ne_of_gt h) hz)

/-- With equally scaled children it suffices to exhibit measurable graphs and
one pair whose intersection has positive volume with positive probability
if the parent image does. -/
theorem critical_volume_scaled [SFinite μ] [Nonempty ι]
    (hc : ∀ᵐ ω ∂P, A ω ⊆ ⋃ k, B k ω)
    (ha : MeasurableSet {p : Ω × X | p.2 ∈ A p.1})
    (hb : ∀ i, MeasurableSet {p : Ω × X | p.2 ∈ B i p.1})
    (hf : (∫⁻ ω, μ (A ω) ∂P) ≠ ∞)
    (he : ∀ i, (∫⁻ ω, μ (B i ω) ∂P) = (∫⁻ ω, μ (A ω) ∂P) / Fintype.card ι)
    (hw : 0 < P {ω | 0 < μ (A ω)} →
      ∃ i j, i ≠ j ∧ 0 < P {ω | 0 < μ (B i ω ∩ B j ω)}) :
    ∀ᵐ ω ∂P, μ (A ω) = 0 := by
  have hv : Measurable (fun ω => μ (A ω)) := measurable_measure_prodMk_left ha
  refine critical_volume_null hc (fun i => ae_of_all _ fun ω =>
    measurable_prodMk_left (x := ω) (hb i)) (fun i => measurable_measure_prodMk_left (hb i))
    hv.aemeasurable hf ?_ (fun h => hw ?_)
  · simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_div_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)).le
  · simpa [Function.support, pos_iff_ne_zero] using (lintegral_pos_iff_support hv).mp h

end OracleCount.PseudoRegular
