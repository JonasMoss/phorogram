module

public import Penalised.Basic

/-! Refinements with lower and upper width bounds and exact conservation identities. -/

open MeasureTheory
@[expose] public section
noncomputable section
namespace OracleCount.Penalised

variable {w : ℝ} {B C : Bins} {b : ℝ × ℝ} {n : ℕ}

def children (C : Bins) (b : ℝ × ℝ) : Bins :=
  C.filter fun e => b.1 ≤ e.1 ∧ e.2 ≤ b.2

theorem Valid.card_mul_le (h : Valid w B) : (B.card : ℝ) * w ≤ 1 := by
  have h1 := (h.1.integrate (fun _ : Fin 0 => 0) (fun _ _ => 1)
    (fun _ => continuous_const)).2
  have h2 : ∑ e ∈ B, (e.2 - e.1) = 1 := by
    simpa [intervalIntegral.integral_const] using h1.symm
  calc
    _ = ∑ _e ∈ B, w := by simp
    _ ≤ ∑ e ∈ B, (e.2 - e.1) := Finset.sum_le_sum h.2
    _ = _ := h2

theorem Refines.trans {D : Bins} (h : Refines D C) (g : Refines C B) : Refines D B := by
  intro e he
  obtain ⟨d, hd, h₁, h₂⟩ := h e he
  obtain ⟨b, hb, h₃, h₄⟩ := g d hd
  exact ⟨b, hb, h₃.trans h₁, h₂.trans h₄⟩

theorem Valid.split {l x r : ℝ} (h : Valid w B) (hw : 0 < w) (he : (l,r) ∈ B)
    (hl : w ≤ x - l) (hr : w ≤ r - x) :
    Valid w (splitBin B l x r) ∧ Refines (splitBin B l x r) B ∧
      (splitBin B l x r).card = B.card + 1 := by
  have hlx : l < x := by linarith
  have hxr : x < r := by linarith
  refine ⟨⟨h.1.split he hlx hxr trivial, ?_⟩, ?_, ?_⟩
  · intro e hem
    simp only [splitBin, Finset.mem_insert] at hem
    rcases hem with rfl | rfl | hm
    · exact hl
    · exact hr
    · exact h.2 _ (Finset.mem_erase.mp hm).2
  · intro e hem
    simp only [splitBin, Finset.mem_insert] at hem
    rcases hem with rfl | rfl | hm
    · exact ⟨_, he, le_rfl, hxr.le⟩
    · exact ⟨_, he, hlx.le, le_rfl⟩
    · exact ⟨_, (Finset.mem_erase.mp hm).2, le_rfl, le_rfl⟩
  · have h₁ : (l,x) ∉ B := by
      intro hm
      have hsep := h.1.sep _ hm _ he
      simp only [Prod.mk.injEq] at hsep
      grind
    have h₂ : (x,r) ∉ B := by
      intro hm
      have hsep := h.1.sep _ hm _ he
      simp only [Prod.mk.injEq] at hsep
      grind
    have hn : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h₁, hlx.ne]
    have hm : (x,r) ∉ B.erase (l,r) := by simp [h₂]
    rw [splitBin, Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hm,
      Finset.card_erase_add_one he]

/-- Keep splitting long bins. Each split increases the cardinality, bounded by 1/w. -/
theorem exists_fine (h : Valid w B) (hw : 0 < w) :
    ∃ C : Bins, Valid w C ∧ (∀ e ∈ C, e.2 - e.1 ≤ 2*w) ∧ Refines C B := by
  by_contra hn
  have grow (k : ℕ) : ∃ C : Bins, Valid w C ∧ Refines C B ∧ k ≤ C.card := by
    induction k with
    | zero => exact ⟨B, h, fun e he => ⟨e, he, le_rfl, le_rfl⟩, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨C, hc, hcb, hk⟩ := ih
      have big : ¬ ∀ e ∈ C, e.2 - e.1 ≤ 2*w := fun hf => hn ⟨C, hc, hf, hcb⟩
      push Not at big
      obtain ⟨⟨l,r⟩, he, hbig⟩ := big
      change 2*w < r - l at hbig
      obtain ⟨hd, hr, heq⟩ := hc.split (x := l+w) hw he (by linarith) (by linarith)
      exact ⟨_, hd, hr.trans hcb, heq.symm ▸ Nat.succ_le_succ hk⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1/w)
  obtain ⟨C, hc, _, hcard⟩ := grow k
  have hle : (k : ℝ) ≤ C.card := by exact_mod_cast hcard
  exact hk.not_ge (hle.trans ((le_div_iff₀ hw).mpr hc.card_mul_le))

theorem Refines.sum_children (h : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (F : ℝ × ℝ → ℝ) : (∑ b ∈ B, ∑ e ∈ children C b, F e) = ∑ e ∈ C, F e := by
  have hdis : Set.PairwiseDisjoint (↑B : Set (ℝ × ℝ)) (children C) := by
    intro a ha d hd hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨hem, h₁, h₂⟩ := Finset.mem_filter.mp he
    obtain ⟨_, h₃, h₄⟩ := Finset.mem_filter.mp he'
    have hp := (hc.proper e hem).2.1
    exact Set.disjoint_left.mp (hb.disjoint ha hd hne)
      (show e.1 ∈ Set.Ico a.1 a.2 from ⟨h₁, hp.trans_le h₂⟩) ⟨h₃, hp.trans_le h₄⟩
  have heq : B.biUnion (children C) = C := by
    ext e
    constructor
    · intro he
      obtain ⟨_, _, hem⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hem).1
    · intro he
      obtain ⟨a, ha, ha'⟩ := h e he
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨he, ha'⟩⟩
  rw [← Finset.sum_biUnion hdis, heq]

theorem Refines.children_union (h : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (hm : b ∈ B) : (⋃ e ∈ children C b, Set.Ico e.1 e.2) = Set.Ico b.1 b.2 := by
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro e he
    obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp he
    exact Set.Ico_subset_Ico hl hr
  · intro x hx
    obtain ⟨hl, _, hr⟩ := hb.proper _ hm
    obtain ⟨e, he, hx'⟩ := hc.covers x ⟨hl.trans hx.1, hx.2.trans_le hr⟩
    obtain ⟨a, ha, h₁, h₂⟩ := h e he
    have hab : a = b := by
      by_contra hn
      exact Set.disjoint_left.mp (hb.disjoint ha hm hn)
        (Set.Ico_subset_Ico h₁ h₂ hx') hx
    subst a
    exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h₁, h₂⟩, hx'⟩

theorem Refines.sum_integral (h : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (hm : b ∈ B) {F : ℝ → ℝ} (hF : IntervalIntegrable F volume b.1 b.2) :
    (∑ e ∈ children C b, ∫ x in e.1..e.2, F x) = ∫ x in b.1..b.2, F x := by
  have hdis : Set.PairwiseDisjoint (↑(children C b) : Set (ℝ × ℝ))
      (fun e => Set.Ico e.1 e.2) := by
    intro a ha d hd hne
    exact hc.disjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hd).1 hne
  have hInt : IntegrableOn F (Set.Ico b.1 b.2) volume := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact hF.1
  have hint (e) (he : e ∈ children C b) : IntegrableOn F (Set.Ico e.1 e.2) volume := by
    obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp he
    exact hInt.mono_set (Set.Ico_subset_Ico hl hr)
  rw [intervalIntegral.integral_of_le (hb.proper b hm).2.1.le, ← integral_Ico_eq_integral_Ioc,
    ← h.children_union hb hc hm,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) hdis hint]
  apply Finset.sum_congr rfl
  intro e he
  rw [intervalIntegral.integral_of_le (hc.proper e (Finset.mem_filter.mp he).1).2.1.le,
    integral_Ico_eq_integral_Ioc]

theorem Refines.sum_width (h : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (hm : b ∈ B) : (∑ e ∈ children C b, (e.2 - e.1)) = b.2 - b.1 := by
  simpa [intervalIntegral.integral_const] using
    h.sum_integral hb hc hm (F := fun _ => 1) intervalIntegrable_const

theorem Refines.sum_sampleMass (h : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (hm : b ∈ B) (X : Fin n → ℝ) :
    (∑ e ∈ children C b, sampleMass X e.1 e.2) = sampleMass X b.1 b.2 := by
  unfold sampleMass
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : X i ∈ Set.Ico b.1 b.2
  · rw [ite_eq_left (show b.1 ≤ X i ∧ X i < b.2 from hu)]
    rw [← h.children_union hb hc hm] at hu
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hu
    rw [Finset.sum_eq_single_of_mem e he, ite_eq_left (show e.1 ≤ X i ∧ X i < e.2 from hx)]
    intro d hd hne
    exact ite_eq_right (fun hdx => Set.disjoint_left.mp (hc.disjoint
      (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hne) hdx hx)
  · rw [ite_eq_right (show ¬ (b.1 ≤ X i ∧ X i < b.2) from hu)]
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp he
    exact ite_eq_right fun hxe => hu (Set.Ico_subset_Ico hl hr hxe)

end OracleCount.Penalised
