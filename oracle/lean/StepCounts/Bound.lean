module

public import Count.FreeCounts
import Mathlib.Tactic

/-! A histogram density with k pieces has an oracle partition with at most 2k-1 bins. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {l x r c : ℝ} {f : ℝ → ℝ} {J : Finset ℝ}

/-- Constant between jumps. Values at the jumps are immaterial. -/
def StepOn (f : ℝ → ℝ) (J : Finset ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l < r → r ≤ 1 → (∀ a ∈ J, a ∉ Ioo l r) → ∃ c, ∀ x ∈ Ioo l r, f x = c

def binLossOf (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  ∫ x in l..r, (f x - sampleHeight X l r) ^ 2

def lossOf (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ := ∑ e ∈ B, binLossOf f X e.1 e.2

theorem binLossOf_const (hlr : l < r) (hf : ∀ x ∈ Ioo l r, f x = c) :
    binLossOf f X l r = (c * (r - l) - sampleMass X l r) ^ 2 / (r - l) := by
  have hw := sub_pos.mpr hlr
  have : binLossOf f X l r = ∫ _ in l..r, (c - sampleHeight X l r) ^ 2 := by
    unfold binLossOf
    rw [intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp [hf x hx]
  rw [this, intervalIntegral.integral_const, sampleHeight, smul_eq_mul]
  field_simp

/-- Where the density is constant, merging two bins cannot increase the loss. -/
theorem binLossOf_merge (hlx : l < x) (hxr : x < r) (hf : ∀ t ∈ Ioo l r, f t = c) :
    binLossOf f X l r ≤ binLossOf f X l x + binLossOf f X x r := by
  rw [binLossOf_const (hlx.trans hxr) hf,
    binLossOf_const hlx fun t ht => hf t ⟨ht.1, ht.2.trans hxr⟩,
    binLossOf_const hxr fun t ht => hf t ⟨hlx.trans ht.1, ht.2⟩,
    ← sampleMass_split X hlx.le hxr.le]
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hxr
  have key : ∀ a b u v : ℝ, 0 < a → 0 < b → (u + v) ^ 2 / (a + b) ≤ u ^ 2 / a + v ^ 2 / b := by
    intro a b u v ha hb
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (add_pos ha hb) (mul_pos ha hb)]
    nlinarith [sq_nonneg (u * b - v * a), mul_pos ha hb]
  convert key _ _ (c * (x - l) - sampleMass X l x) (c * (r - x) - sampleMass X x r) ha hb using 2
    <;> ring

theorem PartitionOn.next (h : PartitionOn allowed B) {e : ℝ × ℝ} (he : e ∈ B) (hr : e.2 < 1) :
    ∃ g ∈ B, g.1 = e.2 := by
  obtain ⟨h₀, h₁, _⟩ := h.proper e he
  obtain ⟨g, hg, hm⟩ := h.covers e.2 ⟨h₀.trans h₁.le, hr⟩
  refine ⟨g, hg, ?_⟩
  rcases h.sep e he g hg with rfl | h' | h'
  · exact (lt_irrefl _ hm.2).elim
  · exact le_antisymm hm.1 h'
  · linarith [hm.2]

def mergeBin (B : Bins) (l x r : ℝ) : Bins := insert (l, r) ((B.erase (l, x)).erase (x, r))

theorem PartitionOn.merge (h : PartitionOn allowed B) (he : (l, x) ∈ B) (hg : (x, r) ∈ B) :
    PartitionOn allowed (mergeBin B l x r) := by
  obtain ⟨hl, hlx, _⟩ := h.proper _ he
  obtain ⟨_, hxr, hr⟩ := h.proper _ hg
  simp only at hl hlx hxr hr
  have old (e : ℝ × ℝ) (h' : e ∈ (B.erase (l, x)).erase (x, r)) :
      e ∈ B ∧ (e.2 ≤ l ∨ r ≤ e.1) := by
    simp only [Finset.mem_erase] at h'
    obtain ⟨h₁, h₂, hb⟩ := h'
    refine ⟨hb, ?_⟩
    have hp := (h.proper e hb).2.1
    rcases (h.sep e hb _ he).resolve_left h₂ with h' | h'
    · exact Or.inl h'
    rcases (h.sep e hb _ hg).resolve_left h₁ with h'' | h''
    · simp only at h' h''; linarith
    · exact Or.inr h''
  unfold mergeBin
  constructor
  · intro e h'
    rcases Finset.mem_insert.mp h' with rfl | h'
    · exact ⟨hl, hlx.trans hxr, hr⟩
    · exact h.proper _ (old e h').1
  · intro e h'
    rcases Finset.mem_insert.mp h' with rfl | h'
    · exact ⟨(h.knots _ he).1, (h.knots _ hg).2⟩
    · exact h.knots _ (old e h').1
  · intro e h₁ g h₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · exact Or.inl rfl
    · exact Or.inr (old g h₂).2.symm
    · exact Or.inr (old e h₁).2
    · exact h.sep _ (old e h₁).1 _ (old g h₂).1
  · intro t ht
    obtain ⟨e, heB, hm⟩ := h.covers t ht
    by_cases h₁ : e = (l, x)
    · subst h₁; exact ⟨(l, r), by simp, hm.1, hm.2.trans hxr⟩
    by_cases h₂ : e = (x, r)
    · subst h₂; exact ⟨(l, r), by simp, hlx.le.trans hm.1, hm.2⟩
    · exact ⟨e, by simp [h₁, h₂, heB], hm⟩

theorem PartitionOn.merge_card (h : PartitionOn allowed B) (he : (l, x) ∈ B) (hg : (x, r) ∈ B) :
    (mergeBin B l x r).card + 1 ≤ B.card := by
  have hlx : l < x := (h.proper _ he).2.1
  have hg' : (x, r) ∈ B.erase (l, x) := Finset.mem_erase.mpr ⟨by simp [hlx.ne'], hg⟩
  have h₁ := Finset.card_erase_add_one hg'
  have h₂ := Finset.card_erase_add_one he
  have := Finset.card_insert_le (l, r) ((B.erase (l, x)).erase (x, r))
  unfold mergeBin
  omega

theorem PartitionOn.merge_loss (h : PartitionOn allowed B) (he : (l, x) ∈ B) (hg : (x, r) ∈ B)
    (hf : ∀ t ∈ Ioo l r, f t = c) : lossOf f X (mergeBin B l x r) ≤ lossOf f X B := by
  have hlx : l < x := (h.proper _ he).2.1
  have hxr : x < r := (h.proper _ hg).2.1
  have hg' : (x, r) ∈ B.erase (l, x) := Finset.mem_erase.mpr ⟨by simp [hlx.ne'], hg⟩
  have hn : (l, r) ∉ (B.erase (l, x)).erase (x, r) := by
    intro hm
    have hb := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    rcases h.sep _ hb _ he with h' | h' | h'
    · simp only [Prod.mk.injEq, true_and] at h'; linarith
    · simp only at h'; linarith
    · simp only at h'; linarith
  unfold lossOf mergeBin
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase B _ he, ← Finset.add_sum_erase _ _ hg']
  have := binLossOf_merge (X := X) hlx hxr hf
  simp only
  linarith

/-- More than `2|J|+1` bins leave two neighbours with no jump inside their union. -/
theorem PartitionOn.exists_free_pair (h : PartitionOn allowed B) (hc : 2 * J.card + 1 < B.card) :
    ∃ l x r, (l, x) ∈ B ∧ (x, r) ∈ B ∧ ∀ a ∈ J, a ∉ Ioo l r := by
  classical
  by_contra! hbad
  let S := B.filter fun e => e.2 < 1
  have hS : B.card ≤ S.card + 1 := by
    have hrest : (B.filter fun e => ¬ e.2 < 1).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e he g hg => ?_
      obtain ⟨heB, he1⟩ := Finset.mem_filter.mp he
      obtain ⟨hgB, hg1⟩ := Finset.mem_filter.mp hg
      have pe := h.proper e heB
      have pg := h.proper g hgB
      rcases h.sep e heB g hgB with h' | h' | h'
      · exact h'
      · linarith [not_lt.mp he1]
      · linarith [not_lt.mp hg1]
    have := Finset.card_filter_add_card_filter_not (s := B) (fun e => e.2 < 1)
    simp only [S]; omega
  have hj : ∀ e ∈ S, ∃ a ∈ J, ∃ s, (e.2, s) ∈ B ∧ a ∈ Ioo e.1 s := by
    intro e he
    obtain ⟨heB, h1⟩ := Finset.mem_filter.mp he
    obtain ⟨g, hg, hge⟩ := h.next heB h1
    obtain ⟨a, ha, hm⟩ := hbad e.1 e.2 g.2 heB (by rw [← hge]; exact hg)
    exact ⟨a, ha, g.2, by rw [← hge]; exact hg, hm⟩
  choose! j hjJ s hs hm using hj
  have hinj : Set.InjOn (fun e => (j e, decide (j e ≤ e.2))) (S : Set (ℝ × ℝ)) := by
    intro e he g hg heq
    simp only [Prod.mk.injEq, decide_eq_decide] at heq
    obtain ⟨h₁, h₂⟩ := heq
    have heB := (Finset.mem_filter.mp he).1
    have hgB := (Finset.mem_filter.mp hg).1
    have me := hm e he
    have mg := hm g hg
    rw [h₁] at me h₂
    by_cases hle : j g ≤ g.2
    · have hle' := h₂.mpr hle
      rcases h.sep e heB g hgB with h' | h' | h'
      · exact h'
      · linarith [mg.1]
      · linarith [me.1]
    · have hle' : ¬ j g ≤ e.2 := fun h' => hle (h₂.mp h')
      push Not at hle hle'
      have : e.2 = g.2 := by
        rcases h.sep _ (hs e he) _ (hs g hg) with h' | h' | h'
        · exact (Prod.mk.inj h').1
        · simp only at h'; linarith [me.2]
        · simp only at h'; linarith [mg.2]
      have pe := (h.proper e heB).2.1
      have pg := (h.proper g hgB).2.1
      rcases h.sep e heB g hgB with h' | h' | h'
      · exact h'
      · linarith
      · linarith
  have := Finset.card_le_card_of_injOn (t := J ×ˢ (Finset.univ : Finset Bool)) _
    (fun e he => Finset.mem_product.mpr ⟨hjJ e he, Finset.mem_univ _⟩) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
  omega

/-- Every partition can be thinned, using its own knots, to at most `2|J|+1` bins
without increasing the loss. With `k = |J|+1` pieces this is `2k-1`. -/
theorem PartitionOn.thin (hf : StepOn f J) (X : Fin n → ℝ) (h : PartitionOn allowed B) :
    ∃ C, PartitionOn allowed C ∧ lossOf f X C ≤ lossOf f X B ∧ C.card ≤ 2 * J.card + 1 := by
  induction hN : B.card using Nat.strong_induction_on generalizing B with
  | _ N ih =>
    by_cases hc : B.card ≤ 2 * J.card + 1
    · exact ⟨B, h, le_rfl, hc⟩
    obtain ⟨l, x, r, he, hg, hj⟩ := h.exists_free_pair (not_le.mp hc)
    obtain ⟨c, hc'⟩ := hf l r (h.proper _ he).1 ((h.proper _ he).2.1.trans (h.proper _ hg).2.1)
      (h.proper _ hg).2.2 hj
    have hk := h.merge_card he hg
    obtain ⟨C, hC, hl, hn⟩ := ih _ (by omega) (h.merge he hg) rfl
    exact ⟨C, hC, hl.trans (h.merge_loss he hg hc'), hn⟩
/-- The integrated squared error of the histogram fitted on B. -/
def histLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∫ z in (0 : ℝ)..1, (histogram X B z - f z) ^ 2

theorem histLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : 0 ≤ histLoss f X B :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem PartitionOn.histLoss_eq (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : histLoss f X B = lossOf f X B := by
  have hint (e : ℝ × ℝ) (he : e ∈ B) :
      IntegrableOn (fun z => (histogram X B z - f z) ^ 2) (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (g := fun z => (sampleHeight X e.1 e.2 - f z) ^ 2)
      (fun z hz => by simp only [h.histogram_eq X he hz]) measurableSet_Ico]
    refine Measure.integrableOn_of_bounded (M := (|sampleHeight X e.1 e.2| + M) ^ 2)
      (by simp) (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add le_rfl (hM z))) 2
  unfold histLoss lossOf
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← h.union_eq,
    integral_biUnion_finset B (fun _ _ => measurableSet_Ico) h.disjoint hint]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binLossOf, intervalIntegral.integral_of_le (h.proper e he).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun z hz => by
    simp only [h.histogram_eq X he hz]; ring

/-- Occupied counts of partitions arbitrarily close to optimal. Knots are unrestricted,
and an exact minimizer contributes its count. -/
def oracleCounts (f : ℝ → ℝ) (X : Fin n → ℝ) : Set ℕ :=
  {m | ∀ τ : ℝ, 0 < τ → ∃ B, FreePartition B ∧
    (∀ C, FreePartition C → histLoss f X B ≤ histLoss f X C + τ) ∧ occupied X B = m}

theorem exists_near (f : ℝ → ℝ) (X : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, FreePartition B ∧ ∀ C, FreePartition C → histLoss f X B ≤ histLoss f X C + τ := by
  let S : Set ℝ := histLoss f X '' {B | FreePartition B}
  have hb : BddBelow S := ⟨0, by rintro _ ⟨B, _, rfl⟩; exact histLoss_nonneg f X B⟩
  have hne : S.Nonempty := ⟨_, _, (unit_partition (G := 1) (by decide)).free, rfl⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hτ
  exact ⟨B, hB, fun C hC => hlt.le.trans (add_le_add (csInf_le hb ⟨C, hC, rfl⟩) le_rfl)⟩

/-- The step function with height `v e` on each bin e of P. -/
def stepFun (P : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ e ∈ P, (Ico e.1 e.2).indicator (fun _ => v e) x

theorem measurable_stepFun (P : Bins) (v : ℝ × ℝ → ℝ) : Measurable (stepFun P v) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem stepFun_bounded (P : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : |stepFun P v x| ≤ ∑ e ∈ P, |v e| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  by_cases h : x ∈ Ico e.1 e.2 <;> simp [h]

theorem PartitionOn.stepFun_eq {P : Bins} (h : PartitionOn allowed P) (v : ℝ × ℝ → ℝ)
    {e : ℝ × ℝ} (he : e ∈ P) (hx : x ∈ Ico e.1 e.2) : stepFun P v x = v e := by
  unfold stepFun
  rw [Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  intro g hg hne
  exact indicator_of_notMem (disjoint_left.mp (h.disjoint he hg hne.symm) hx) _

/-- Interior breakpoints. -/
def jumps (P : Bins) : Finset ℝ := (P.image Prod.fst).erase 0

theorem PartitionOn.jumps_card {P : Bins} (h : PartitionOn allowed P) :
    (jumps P).card + 1 ≤ P.card := by
  obtain ⟨e, he, hm⟩ := h.covers 0 (by simp)
  have h₀ : (0 : ℝ) ∈ P.image Prod.fst :=
    Finset.mem_image.mpr ⟨e, he, le_antisymm hm.1 (h.proper e he).1⟩
  rw [jumps, Finset.card_erase_add_one h₀]
  exact Finset.card_image_le

theorem PartitionOn.stepOn {P : Bins} (h : PartitionOn allowed P) (v : ℝ × ℝ → ℝ) :
    StepOn (stepFun P v) (jumps P) := by
  intro l r hl hlr hr hj
  obtain ⟨e, he, hm⟩ := h.covers l ⟨hl, hlr.trans_le hr⟩
  refine ⟨v e, fun x hx => h.stepFun_eq v he ⟨hm.1.trans hx.1.le, ?_⟩⟩
  by_contra! hle
  obtain ⟨g, hg, hge⟩ := h.next he (hle.trans_lt (hx.2.trans_le hr))
  refine hj e.2 (Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨g, hg, hge⟩⟩)
    ⟨hm.2, hle.trans_lt hx.2⟩
  exact (hl.trans_lt hm.2).ne'

/-- **Step densities.** If f has k pieces, every partition can be replaced by one with at most
2k-1 bins, using some of the same knots, without increasing the loss. No assumption on
the sample or on the heights. -/
theorem step_thin {P : Bins} {allowedP : ℝ → Prop} (hP : PartitionOn allowedP P)
    (v : ℝ × ℝ → ℝ) (X : Fin n → ℝ) (h : PartitionOn allowed B) :
    ∃ C, PartitionOn allowed C ∧ histLoss (stepFun P v) X C ≤ histLoss (stepFun P v) X B ∧
      occupied X C ≤ 2 * P.card - 1 := by
  obtain ⟨C, hC, hl, hc⟩ := h.thin (hP.stepOn v) X
  refine ⟨C, hC, ?_, ?_⟩
  · rwa [hC.histLoss_eq X (measurable_stepFun P v) (stepFun_bounded P v),
      h.histLoss_eq X (measurable_stepFun P v) (stepFun_bounded P v)]
  · have := hP.jumps_card
    have : occupied X C ≤ C.card := Finset.card_filter_le _ _
    omega

/-- **The smallest oracle count is at most 2k-1 on every sample.** -/
theorem step_oracle_count {P : Bins} {allowedP : ℝ → Prop} (hP : PartitionOn allowedP P)
    (v : ℝ × ℝ → ℝ) (X : Fin n → ℝ) :
    ∃ m ∈ oracleCounts (stepFun P v) X, m ≤ 2 * P.card - 1 := by
  by_contra! hbad
  have hw : ∀ m ∈ Finset.range (2 * P.card - 1 + 1), ∃ τ : ℝ, 0 < τ ∧ ∀ B, FreePartition B →
      (∀ C, FreePartition C → histLoss (stepFun P v) X B ≤ histLoss (stepFun P v) X C + τ) →
      occupied X B ≠ m := by
    intro m hm
    have : m ∉ oracleCounts (stepFun P v) X := fun h =>
      (hbad m h).not_ge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    simp only [oracleCounts, mem_ofPred_eq] at this
    push Not at this
    obtain ⟨τ, hτ, h⟩ := this
    exact ⟨τ, hτ, h⟩
  choose! t ht hbad' using hw
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.range (2 * P.card - 1 + 1)) t
    ⟨0, by simp⟩
  obtain ⟨B, hB, hn⟩ := exists_near (stepFun P v) X (ht m₀ hm₀)
  obtain ⟨C, hC, hl, hc⟩ := step_thin hP v X hB
  have hm := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hc)
  exact hbad' _ hm C hC (fun D hD => hl.trans ((hn D hD).trans
    (add_le_add le_rfl (hmin _ hm)))) rfl

end OracleCount
