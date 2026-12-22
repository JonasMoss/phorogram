module

public import Count.Knots

/-! A near minimizer allows comparisons on any subinterval with endpoints
at knots. The same tolerance applies to the restricted loss. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

/-- No bin straddles the point. -/
def IsKnot (B : Bins) (x : ℝ) : Prop := ∀ e ∈ B, e.1 < x → e.2 ≤ x

def insideBins (B : Bins) (l r : ℝ) : Bins :=
  B.filter fun e => l ≤ e.1 ∧ e.2 ≤ r

/-- An admissible partition restricted to an interval. -/
structure Patch (allowed : ℝ → Prop) (l r : ℝ) (C : Bins) : Prop where
  proper : ∀ e ∈ C, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ r
  knots : ∀ e ∈ C, allowed e.1 ∧ allowed e.2
  sep : ∀ e ∈ C, ∀ f ∈ C, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1
  covers : ∀ t ∈ Ico l r, ∃ e ∈ C, t ∈ Ico e.1 e.2

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {admissible : ℝ → Prop} {l x r ε : ℝ}

theorem IsKnot.allowed (hk : IsKnot B x) (h : PartitionOn admissible B)
    (hx : x ∈ Ico (0:ℝ) 1) : admissible x := by
  obtain ⟨e, he, hx'⟩ := h.covers _ hx
  have hx₁ : e.1 = x := hx'.1.eq_or_lt.resolve_right (fun hlt => hx'.2.not_ge (hk e he hlt))
  exact hx₁ ▸ (h.knots e he).1

theorem Patch.append (h : Patch admissible l x B) (g : Patch admissible x r C)
    (hl : l ≤ x) (hr : x ≤ r) : Patch admissible l r (B ∪ C) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨ha, hb, hc⟩ := h.proper e he
      exact ⟨ha, hb, hc.trans hr⟩
    · obtain ⟨ha, hb, hc⟩ := g.proper e he
      exact ⟨hl.trans ha, hb, hc⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (h.knots e) (g.knots e)
  · intro e he f hf
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact h.sep e he f hf
    · exact Or.inr (Or.inl ((h.proper _ he).2.2.trans (g.proper _ hf).1))
    · exact Or.inr (Or.inr ((h.proper _ hf).2.2.trans (g.proper _ he).1))
    · exact g.sep e he f hf
  · intro t ht
    rcases lt_or_ge t x with htx | htx
    · obtain ⟨e, he, hte⟩ := h.covers t ⟨ht.1, htx⟩
      exact ⟨e, Finset.mem_union_left _ he, hte⟩
    · obtain ⟨e, he, hte⟩ := g.covers t ⟨htx, ht.2⟩
      exact ⟨e, Finset.mem_union_right _ he, hte⟩

theorem Patch.disjoint (h : Patch admissible l x B) (g : Patch admissible x r C) : Disjoint B C := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  exact (h.proper _ he).2.1.not_ge ((h.proper _ he).2.2.trans (g.proper _ hf).1)

theorem Patch.loss_append (h : Patch admissible l x B) (g : Patch admissible x r C)
    (X : Fin n → ℝ) : totalLoss X (B ∪ C) = totalLoss X B + totalLoss X C :=
  Finset.sum_union (h.disjoint g)

theorem PartitionOn.inside_patch (h : PartitionOn admissible B)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r) :
    Patch admissible l r (insideBins B l r) := by
  have sub : insideBins B l r ⊆ B := Finset.filter_subset _ _
  refine ⟨?_, fun e he => h.knots e (sub he),
    fun e he f hf => h.sep _ (sub he) _ (sub hf), ?_⟩
  · intro e he
    obtain ⟨he', hl', hr'⟩ := Finset.mem_filter.mp he
    exact ⟨hl', (h.proper _ he').2.1, hr'⟩
  · intro t ht
    obtain ⟨e, he, hte⟩ := h.covers t ⟨hl.trans ht.1, ht.2.trans_le hr⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, hk' e he (hte.1.trans_lt ht.2)⟩, hte⟩
    exact le_of_not_gt fun hlt => hte.2.not_ge ((hk e he hlt).trans ht.1)

/-- Replacing bins between two knots leaves the loss on both sides unchanged. -/
theorem NearFit.replace_loss (h : NearFit X admissible B ε)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r)
    (hp : Patch admissible l r C) :
    totalLoss X (insideBins B l r) ≤ totalLoss X C + ε := by
  let L := insideBins B 0 l
  let M := insideBins B l r
  let R := insideBins B r 1
  have h0 : IsKnot B 0 := fun e he ht => (ht.not_ge (h.valid.proper _ he).1).elim
  have h1 : IsKnot B 1 := fun e he _ => (h.valid.proper _ he).2.2
  have hL : Patch admissible 0 l L := h.valid.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM : Patch admissible l r M := h.valid.inside_patch hl hr hk hk'
  have hR : Patch admissible r 1 R := h.valid.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = B := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.valid.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.valid.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hb := h.bound (L ∪ C ∪ R) ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩
  rw [← heq, hLM.loss_append hR X, hLC.loss_append hR X, hL.loss_append hM X,
    hL.loss_append hp X] at hb
  change totalLoss X M ≤ _
  linarith only [hb]

/-- The loss summed between knots is exactly the squared error of the
original histogram integrated over that interval. -/
theorem PartitionOn.inside_loss (h : PartitionOn admissible B) (X : Fin n → ℝ)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r) :
    totalLoss X (insideBins B l r) =
      ∫ z in l..r, (histogram X B z - density z)^2 := by
  let S := insideBins B l r
  have sub : S ⊆ B := Finset.filter_subset _ _
  have hp := h.inside_patch hl hr hk hk'
  have hu : (⋃ e ∈ S, Ico e.1 e.2) = Ico l r := by
    refine Subset.antisymm (iUnion₂_subset fun e he =>
      Ico_subset_Ico (hp.proper _ he).1 (hp.proper _ he).2.2) ?_
    intro t ht
    obtain ⟨e, he, ht'⟩ := hp.covers t ht
    exact mem_iUnion₂.mpr ⟨e, he, ht'⟩
  have hI (e : ℝ × ℝ) (he : e ∈ S) :
      IntegrableOn (fun z => (histogram X B z - density z)^2) (Ico e.1 e.2) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    have hb := h.proper _ (sub he)
    exact ((h.loss_integrable X).mono_set (by
      rw [uIcc_of_le hb.2.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hb.1 hb.2.2) : IntervalIntegrable _ volume e.1 e.2).1
  rw [intervalIntegral.integral_of_le hlr.le, ← integral_Ico_eq_integral_Ioc, ← hu,
    integral_biUnion_finset S (fun _ _ => measurableSet_Ico)
      (fun _ he _ hf hne => h.disjoint (sub he) (sub hf) hne) hI]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sampleLoss, binLoss, intervalIntegral.integral_of_le (h.proper _ (sub he)).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  dsimp only
  rw [h.histogram_eq X (sub he) ht, sampleHeight, sub_sq_comm]

end OracleCount
