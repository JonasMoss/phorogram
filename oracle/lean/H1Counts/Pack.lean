module

public import H1Counts.Blocks
public import Count.PackSuccess

/-! Pack blocks into a subinterval of time and discard a few prescribed
positions. The positions and the discarded ones are fixed before the data. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

private theorem region_lower_tail' {n m : ℕ} {q : ℝ} {A : Fin m → Set ℝ}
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

private theorem order_of_disjoint {a b c e S : ℝ} (hS : 0 < S) (hab : a < b) (hce : c < e)
    (h : Disjoint (zone S a b) (zone S c e)) : b ≤ c ∨ e ≤ a := by
  by_contra! hn
  have h1 : min b e / S ∈ zone S a b :=
    ⟨div_lt_div_of_pos_right (lt_min hab hn.2) hS, div_le_div_of_nonneg_right (min_le_left _ _) hS.le⟩
  have h2 : min b e / S ∈ zone S c e :=
    ⟨div_lt_div_of_pos_right (lt_min hn.1 hce) hS, div_le_div_of_nonneg_right (min_le_right _ _) hS.le⟩
  exact disjoint_left.mp h h1 h2

theorem pack_in {n m : ℕ} {W L d T S u q : ℝ} {K : ℝ → Prop} {P : ℝ → Batch → Prop}
    (hL : 0 < L) (hd : 0 < d) (hW : W = 2*(8*L+2*(8*L+2*d))) (hm : 0 < m)
    (hS : W*(m:ℝ)^4 ≤ S) (hT : 0 < T) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ∀ p, u ≤ p-4*L-W*(m:ℝ)^3/4 → p+2*d+4*L+W*(m:ℝ)^3/4 ≤ u+S → K p →
      ZoneSuccess n T (p-4*L-W*(m:ℝ)^3/4) (p+2*d+4*L+W*(m:ℝ)^3/4) q (P p))
    (hK : ∀ s : Finset ℝ, (∀ p ∈ s, u ≤ p-4*L ∧ p+2*d+4*L ≤ u+S ∧ ¬ K p) →
      (s : Set ℝ).PairwiseDisjoint (fun p => Ioc (p-4*L) (p+2*d+4*L)) →
      (s.card:ℝ) ≤ q/8*(m:ℝ)^4) :
    ∃ E : Set Batch, MeasurableSet E ∧
      (batchLaw n).real Eᶜ ≤ (m:ℝ)^3 * exp (-(q/4)*m) ∧
      ∀ w ∈ E, ∃ s : Finset ℝ, (m:ℝ)^4*(q/8) ≤ (s.card:ℝ) ∧
        (∀ p ∈ s, u ≤ p-4*L ∧ p+2*d+4*L ≤ u+S ∧ K p ∧ P p w) ∧
        (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) := by
  have hW0 : 0 < W := by rw [hW]; positivity
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hR : 0 < W*(m:ℝ)^3/4 := by positivity
  obtain ⟨p,hp,hgroup,hdis⟩ := packing (W := W) (L := L) (d := 8*L+2*d) (T := S) hL (by positivity)
    hW.ge hm hS
  let c (j : Fin (m^3)) (i : Fin m) := u + p j i + 4*L
  have hc (j i) : u ≤ c j i-4*L-W*(m:ℝ)^3/4 ∧ c j i+2*d+4*L+W*(m:ℝ)^3/4 ≤ u+S := by
    have := hp j i
    simp only [c]; constructor <;> linarith [this.1, this.2]
  have hs' (j i) : ZoneSuccess n T (c j i-4*L-W*(m:ℝ)^3/4) (c j i+2*d+4*L+W*(m:ℝ)^3/4) q
      (fun w => K (c j i) → P (c j i) w) := by
    by_cases hk : K (c j i)
    · obtain ⟨E, h1, h2, h3⟩ := h _ (hc j i).1 (hc j i).2 hk
      exact ⟨E, h1, h2, fun w hw _ => h3 w hw⟩
    · exact ⟨univ, @MeasurableSet.univ _ (_), by simpa using hq1, fun w _ h => (hk h).elim⟩
  choose G hG hprob hs using hs'
  let A (j : Fin (m^3)) (i : Fin m) :=
    zone T (c j i-4*L-W*(m:ℝ)^3/4) (c j i+2*d+4*L+W*(m:ℝ)^3/4)
  have hA (j i) : MeasurableSet (A j i) := measurableSet_Ioc
  have hAd (j) : Pairwise (fun i k => Disjoint (A j i) (A j k)) := by
    intro i k hik
    rcases order_of_disjoint hS0 (by linarith) (by linarith) (hgroup j hik) with ho | ho
    · exact Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right (by simp only [c]; linarith) hT.le)
    · exact (Ioc_disjoint_Ioc_of_le
        (div_le_div_of_nonneg_right (by simp only [c]; linarith) hT.le)).symm
  choose B hB hfail hok using fun j =>
    region_lower_tail' hq (hA j) (hAd j) (hG j) (hprob j)
  have hext : Pairwise (fun a b : Fin (m^3) × Fin m => Disjoint
      (Ioc (c a.1 a.2-4*L) (c a.1 a.2-4*L+(8*L+2*d)))
      (Ioc (c b.1 b.2-4*L) (c b.1 b.2-4*L+(8*L+2*d)))) := by
    intro a b hab
    have h1 := hdis hab
    have h2 : Disjoint (zone 1 (p a.1 a.2) (p a.1 a.2+(8*L+2*d)))
        (zone 1 (p b.1 b.2) (p b.1 b.2+(8*L+2*d))) := by simpa [zone] using h1
    rcases order_of_disjoint zero_lt_one (by linarith) (by linarith) h2 with ho | ho
    · exact Ioc_disjoint_Ioc_of_le (by simp only [c]; linarith)
    · exact (Ioc_disjoint_Ioc_of_le (by simp only [c]; linarith)).symm
  refine ⟨(⋃ j, B j)ᶜ, (MeasurableSet.iUnion hB).compl, ?_, ?_⟩
  · rw [compl_compl]
    have hsum := (measureReal_biUnion_finset_le (μ := batchLaw n) Finset.univ B).trans
      (Finset.sum_le_sum fun j _ => hfail j)
    simpa using hsum
  · intro w hw
    choose F hF hmem using fun j => hok j w (fun h => hw (mem_iUnion.mpr ⟨j,h⟩))
    let good (t : ℝ) : Prop := u ≤ t-4*L-W*(m:ℝ)^3/4 ∧ t+2*d+4*L+W*(m:ℝ)^3/4 ≤ u+S ∧ (K t → P t w)
    obtain ⟨s, h1, h2, h3⟩ := packed_successes (d := 8*L+2*d)
      (p := fun j i => c j i - 4*L) (P := fun t => good (t+4*L)) (by positivity) hext F hF
      (fun j i hi => by
        simp only [good, sub_add_cancel]
        exact ⟨(hc j i).1, (hc j i).2, hs j i w (hmem j i hi)⟩)
    let s' := s.image (· + 4*L)
    have hs'c : s'.card = s.card := Finset.card_image_of_injective _ (add_left_injective _)
    have hs'g (t) (ht : t ∈ s') : good t := by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht; exact h2 r hr
    have hs'd : (s' : Set ℝ).PairwiseDisjoint (fun t => Ioc (t-4*L) (t+2*d+4*L)) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have := h3 ha hb (fun e => hxy (by rw [e]))
      simp only [Function.onFun] at this ⊢
      convert this using 2 <;> ring
    have hbad := hK (s'.filter (fun t => ¬ K t)) (fun t ht => by
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp ht
      obtain ⟨h6, h7, _⟩ := hs'g t h4
      exact ⟨by linarith, by linarith, h5⟩)
      (hs'd.subset (by exact_mod_cast Finset.filter_subset _ _))
    have hsplit : ((s'.filter K).card : ℝ) + (s'.filter (fun t => ¬ K t)).card = s'.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := s') K
    refine ⟨s'.filter K, by rw [hs'c] at hsplit; linarith, fun t ht => ?_, ?_⟩
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.mp ht
      obtain ⟨h6, h7, h8⟩ := hs'g t h4
      exact ⟨by linarith, by linarith, h5, h8 h5⟩
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      exact (hs'd hx' hy' hxy).mono (Ioc_subset_Ioc (by linarith) (by linarith))
        (Ioc_subset_Ioc (by linarith) (by linarith))

end OracleCount
