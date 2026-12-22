module

public import Count.Packing
public import Count.FixedBlocks
public import Count.ZoneMax

/-! Count successful guarded blocks by applying the lower tail estimate
within each group. A union bound over groups allows overlapping guards
between groups. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

private theorem region_lower_tail {n m : ℕ} {q : ℝ} {A : Fin m → Set ℝ}
    {G : Fin m → Set Batch} (hq : 0 < q) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hg : ∀ i, MeasurableSet[regionField (A i)] (G i))
    (hp : ∀ i, q ≤ (batchLaw n).real (G i)) :
    ∃ B : Set Batch, MeasurableSet B ∧
      (batchLaw n).real B ≤ exp (-(q/4)*m) ∧
      ∀ w ∉ B, ∃ s : Finset (Fin m), q/4*m ≤ (s.card:ℝ) ∧ ∀ i ∈ s, w ∈ G i := by
  have hi : iIndepSet G (batchLaw n) := by
    apply (iIndepSet_iff _ _).mpr
    intro s F hF
    refine (region_indep n hm hd).meas_biInter fun i his => ?_
    have hle : MeasurableSpace.generateFrom {G i} ≤ regionField (A i) :=
      MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hg i)
    exact hle _ (hF i his)
  have hG (i) : MeasurableSet (G i) := region_le (hm i) _ (hg i)
  let Z (w : Batch) := Finset.univ.filter fun i => w ∈ G i
  have hz : Measurable (fun w => ((Z w).card:ℝ)) := by
    unfold Z
    simp_rw [← Finset.sum_boole]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hG i) measurable_const measurable_const
  refine ⟨{w | ((Z w).card:ℝ) < q/4*m}, measurableSet_lt hz measurable_const, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using few_successes hq hG hp hi
  · intro w hw
    exact ⟨Z w,le_of_not_gt hw,fun i h => (Finset.mem_filter.mp h).2⟩

theorem pack_success {n m : ℕ} {W L d T q : ℝ} {P : ℝ → Batch → Prop}
    (hL : 0 < L) (hd : 0 < d) (hW : 2*(8*L+2*d) ≤ W) (hm : 0 < m)
    (hT : W*(m:ℝ)^4 ≤ T) (hq : 0 < q)
    (h : ∀ p, 0 ≤ p-4*L-W*(m:ℝ)^3/4 → p+2*d+4*L+W*(m:ℝ)^3/4 ≤ T →
      ∃ E : Set Batch, MeasurableSet[regionField
        (zone T (p-4*L-W*(m:ℝ)^3/4) (p+2*d+4*L+W*(m:ℝ)^3/4))] E ∧
        q ≤ (batchLaw n).real E ∧ ∀ w ∈ E, P p w) :
    ∃ E : Set Batch, MeasurableSet E ∧
      (batchLaw n).real Eᶜ ≤ (m:ℝ)^3 * exp (-(q/4)*m) ∧
      ∀ w ∈ E, ∃ s : Finset ℝ, (m:ℝ)^4*(q/4) ≤ (s.card:ℝ) ∧
        (∀ p ∈ s, P p w) ∧ (↑s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) := by
  obtain ⟨p,hp,hgroup,hdis⟩ := packing hL hd hW hm hT
  choose G hG hprob hs using fun j i => h (p j i) (hp j i).1 (hp j i).2
  let A (j : Fin (m^3)) (i : Fin m) :=
    zone T (p j i-4*L-W*(m:ℝ)^3/4) (p j i+2*d+4*L+W*(m:ℝ)^3/4)
  have hA (j i) : MeasurableSet (A j i) := measurableSet_Ioc
  choose B hB hfail hok using fun j =>
    region_lower_tail hq (hA j) (hgroup j) (hG j) (hprob j)
  refine ⟨(⋃ j, B j)ᶜ, (MeasurableSet.iUnion hB).compl, ?_, ?_⟩
  · rw [compl_compl]
    have hsum := (measureReal_biUnion_finset_le (μ := batchLaw n) Finset.univ B).trans
      (Finset.sum_le_sum fun j _ => hfail j)
    simpa using hsum
  · intro w hw
    choose S hc hmem using fun j => hok j w (fun h => hw (mem_iUnion.mpr ⟨j,h⟩))
    exact packed_successes (P := fun t => P t w) hd hdis S hc
      (fun j i hi => hs j i w (hmem j i hi))

end OracleCount
