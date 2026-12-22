module

public import TailCounts.Force
public import TailCounts.Cover

/-! # Merging bins of a fit on the line

Where the density is constant, two neighbouring bins, possibly with a gap between them, can be
replaced by one bin without increasing the loss. Repeating this leaves few occupied bins. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {l x y r c : ℝ} {J : Finset ℝ}

/-- Constant on every open interval that contains no point of J. -/
def ConstOff (f : ℝ → ℝ) (J : Finset ℝ) : Prop :=
  ∀ l r, l < r → (∀ a ∈ J, a ∉ Ioo l r) → ∃ c, ∀ t ∈ Ioo l r, f t = c

/-- Every bin contains an observation. -/
def AllOccupied (X : Fin n → ℝ) (B : Bins) : Prop := ∀ e ∈ B, ∃ k, X k ∈ Ico e.1 e.2

theorem AllOccupied.eq_card (h : AllOccupied X B) : occupied X B = B.card := by
  unfold occupied
  rw [Finset.filter_true_of_mem fun e he => sampleMass_pos_iff.mpr (h e he)]

theorem sampleMass_eq_zero (h : ∀ k, X k ∉ Ico l r) : sampleMass X l r = 0 :=
  le_antisymm (not_lt.mp fun h' => (sampleMass_pos_iff.mp h').elim h) (sampleMass_nonneg X l r)

/-- Dropping the empty bins keeps the loss. -/
theorem LineFit.drop_empty (h : LineFit X B) (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) :
    ∃ C, LineFit X C ∧ AllOccupied X C ∧ lineLoss f X C = lineLoss f X B := by
  classical
  have hC : LineFit X (B.filter fun e => 0 < sampleMass X e.1 e.2) := by
    refine ⟨fun e he => h.proper e (Finset.mem_filter.mp he).1, fun e he g hg =>
      h.sep e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1, fun k => ?_⟩
    obtain ⟨e, he, hk⟩ := h.covers k
    exact ⟨e, Finset.mem_filter.mpr ⟨he, sampleMass_pos_iff.mpr ⟨k, hk⟩⟩, hk⟩
  refine ⟨_, hC, fun e he => sampleMass_pos_iff.mp (Finset.mem_filter.mp he).2, ?_⟩
  rw [hC.loss_eq hf hf2, h.loss_eq hf hf2]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hn => ?_
  have h0 : ¬ 0 < sampleMass X e.1 e.2 := fun h' => hn (Finset.mem_filter.mpr ⟨he, h'⟩)
  have h1 : sampleMass X e.1 e.2 = 0 := le_antisymm (not_lt.mp h0) (sampleMass_nonneg X _ _)
  simp [binValue, h1]

theorem binValue_const (hlr : l < r) (hc : ∀ t ∈ Ioo l r, f t = c) :
    binValue f X l r = sampleMass X l r ^ 2 / (r - l) - 2 * c * sampleMass X l r := by
  have hw : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  have : ∫ t in Ico l r, f t = c * (r - l) := by
    rw [integral_Ico_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioo_of_le hlr.le, mul_comm]
  unfold binValue
  rw [this]
  field_simp

/-- **Merging where the density is constant.** The gap [x,y) must contain no observation. -/
theorem binValue_merge (hlx : l < x) (hxy : x ≤ y) (hyr : y < r) (hc : ∀ t ∈ Ioo l r, f t = c)
    (hgap : ∀ k, X k ∉ Ico x y) :
    binValue f X l r ≤ binValue f X l x + binValue f X y r := by
  have hm : sampleMass X l r = sampleMass X l x + sampleMass X y r := by
    rw [← sampleMass_split X hlx.le (hxy.trans hyr.le), ← sampleMass_split X hxy hyr.le,
      sampleMass_eq_zero hgap, zero_add]
  rw [binValue_const (hlx.trans_le (hxy.trans hyr.le)) hc,
    binValue_const hlx fun t ht => hc t ⟨ht.1, ht.2.trans_le (hxy.trans hyr.le)⟩,
    binValue_const hyr fun t ht => hc t ⟨(hlx.trans_le hxy).trans ht.1, ht.2⟩, hm]
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hyr
  have key (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (u + v) ^ 2 / (a + b) ≤ u ^ 2 / a + v ^ 2 / b := by
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (add_pos ha hb) (mul_pos ha hb)]
    nlinarith [sq_nonneg (u * b - v * a), mul_pos ha hb]
  have h1 := key _ _ (sampleMass X l x) (sampleMass X y r) ha hb
  have h2 : (sampleMass X l x + sampleMass X y r) ^ 2 / (r - l) ≤
      (sampleMass X l x + sampleMass X y r) ^ 2 / (x - l + (r - y)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  linarith

/-- Merge two bins with no bin between them. -/
theorem LineFit.merge (h : LineFit X B) (ho : AllOccupied X B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (he : (l, x) ∈ B) (hg : (y, r) ∈ B) (hxy : x ≤ y)
    (hbetween : ∀ b ∈ B, x ≤ b.1 → ¬ b.2 ≤ y) (hc : ∀ t ∈ Ioo l r, f t = c) :
    ∃ C, LineFit X C ∧ AllOccupied X C ∧ lineLoss f X C ≤ lineLoss f X B ∧ C.card < B.card := by
  classical
  have hlx : l < x := h.proper _ he
  have hyr : y < r := h.proper _ hg
  have hne : (y, r) ≠ (l, x) := fun h' => by
    have := (Prod.mk.inj h').1; linarith
  have hg' : (y, r) ∈ B.erase (l, x) := Finset.mem_erase.mpr ⟨hne, hg⟩
  set D := (B.erase (l, x)).erase (y, r) with hD
  have old (e : ℝ × ℝ) (h' : e ∈ D) : e ∈ B ∧ (e.2 ≤ l ∨ r ≤ e.1) := by
    obtain ⟨h₁, h'⟩ := Finset.mem_erase.mp h'
    obtain ⟨h₂, hb⟩ := Finset.mem_erase.mp h'
    refine ⟨hb, ?_⟩
    rcases (h.sep e hb _ he).resolve_left h₂ with h' | h'
    · exact Or.inl h'
    rcases (h.sep e hb _ hg).resolve_left h₁ with h'' | h''
    · exact absurd h'' (hbetween e hb h')
    · exact Or.inr h''
  have hgap (k) : X k ∉ Ico x y := by
    intro hk
    obtain ⟨b, hb, hkb⟩ := h.covers k
    have a1 := hkb.1
    have a2 := hkb.2
    have a3 := hk.1
    have a4 := hk.2
    rcases h.sep b hb _ he with h' | h' | h'
    · rw [h'] at a2; simp only at a2; linarith
    · simp only at h'; linarith
    · rcases h.sep b hb _ hg with h'' | h'' | h''
      · rw [h''] at a1; simp only at a1; linarith
      · exact hbetween b hb h' h''
      · simp only at h''; linarith
  have hn : (l, r) ∉ D := fun hm => by
    have hp := h.proper _ (old _ hm).1
    rcases (old _ hm).2 with h' | h' <;> simp only at h' hp <;> linarith
  have hfit : LineFit X (insert (l, r) D) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e h'
      rcases Finset.mem_insert.mp h' with rfl | h'
      · simp only; linarith
      · exact h.proper _ (old e h').1
    · intro e h₁ g h₂
      rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
      · exact Or.inl rfl
      · exact Or.inr (old g h₂).2.symm
      · exact Or.inr (old e h₁).2
      · exact h.sep _ (old e h₁).1 _ (old g h₂).1
    · intro k
      obtain ⟨e, heB, hm⟩ := h.covers k
      by_cases h₁ : e = (l, x)
      · subst h₁; exact ⟨(l, r), by simp, hm.1, hm.2.trans_le (hxy.trans hyr.le)⟩
      by_cases h₂ : e = (y, r)
      · subst h₂; exact ⟨(l, r), by simp, (hlx.le.trans hxy).trans hm.1, hm.2⟩
      · exact ⟨e, by simp [hD, h₁, h₂, heB], hm⟩
  refine ⟨_, hfit, ?_, ?_, ?_⟩
  · intro e h'
    rcases Finset.mem_insert.mp h' with rfl | h'
    · obtain ⟨k, hk⟩ := ho _ he
      exact ⟨k, hk.1, hk.2.trans_le (hxy.trans hyr.le)⟩
    · exact ho e (old e h').1
  · rw [hfit.loss_eq hf hf2, h.loss_eq hf hf2, Finset.sum_insert hn, ← Finset.add_sum_erase B _ he,
      ← Finset.add_sum_erase _ _ hg']
    have := binValue_merge hlx hxy hyr hc hgap
    simp only
    linarith
  · rw [Finset.card_insert_of_notMem hn]
    have h₁ := Finset.card_erase_add_one hg'
    have h₂ := Finset.card_erase_add_one he
    rw [← hD] at h₁
    omega

/-- Repeated merging: afterwards every two bins have a point of J inside their joint span. -/
theorem LineFit.thin (hJ : ConstOff f J) (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2)
    (h : LineFit X B) (ho : AllOccupied X B) :
    ∃ C, LineFit X C ∧ AllOccupied X C ∧ lineLoss f X C ≤ lineLoss f X B ∧
      ∀ e ∈ C, ∀ g ∈ C, e.2 ≤ g.1 → ∃ a ∈ J, a ∈ Ioo e.1 g.2 := by
  classical
  induction hN : B.card using Nat.strong_induction_on generalizing B with
  | _ N ih =>
    let S := (B ×ˢ B).filter fun q => q.1.2 ≤ q.2.1 ∧ ∀ a ∈ J, a ∉ Ioo q.1.1 q.2.2
    by_cases hS : S.Nonempty
    · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S (fun q => q.2.1 - q.1.2) hS
      obtain ⟨hqB, hle, hq'⟩ := Finset.mem_filter.mp hq
      obtain ⟨he, hg⟩ := Finset.mem_product.mp hqB
      have pe := h.proper _ he
      have pg := h.proper _ hg
      obtain ⟨c, hc⟩ := hJ q.1.1 q.2.2 (by linarith) hq'
      obtain ⟨C, h1, h2, h3, h4⟩ := h.merge ho hf hf2 (l := q.1.1) (x := q.1.2) (y := q.2.1)
        (r := q.2.2) he hg hle (fun b hb hb1 hb2 => by
          have pb := h.proper _ hb
          have := hmin (q.1, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hb⟩, hb1,
            fun a ha hm => hq' a ha ⟨hm.1, hm.2.trans_le (hb2.trans pg.le)⟩⟩)
          simp only at this
          linarith) hc
      obtain ⟨C', a1, a2, a3, a4⟩ := ih _ (hN ▸ h4) h1 h2 rfl
      exact ⟨C', a1, a2, a3.trans h3, a4⟩
    · refine ⟨B, h, ho, le_rfl, fun e he g hg hle => ?_⟩
      by_contra! hbad
      exact hS ⟨(e, g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hg⟩, hle, hbad⟩⟩

/-- **Counting.** If no two bins can be merged and all observations lie between two points of J,
the larger being the largest point of J, there are at most 2|J| - 1 occupied bins. -/
theorem LineFit.card_le (h : LineFit X B) (ho : AllOccupied X B)
    (hj : ∀ e ∈ B, ∀ g ∈ B, e.2 ≤ g.1 → ∃ a ∈ J, a ∈ Ioo e.1 g.2) {lo hi : ℝ} (hlo : lo ∈ J)
    (hhi : hi ∈ J) (hX : ∀ k, X k ∈ Icc lo hi) : B.card + 1 ≤ 2 * J.card := by
  classical
  let p : ℝ × ℝ → Prop := fun e => ∃ u ∈ J, u ∈ Ico e.1 e.2 ∧ (e.1 < u ∨ u = hi)
  have h1 : (B.filter p).card ≤ J.card := by
    have : ∀ e ∈ B.filter p, ∃ u ∈ J, u ∈ Ico e.1 e.2 := fun e he => by
      obtain ⟨u, hu, hu', _⟩ := (Finset.mem_filter.mp he).2
      exact ⟨u, hu, hu'⟩
    choose! u hu hu' using this
    refine Finset.card_le_card_of_injOn u hu fun e he g hg heq => ?_
    have a := hu' e he
    rw [heq] at a
    exact same_bin (S := (B : Set (ℝ × ℝ))) h.sep (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp hg).1 a (hu' g hg)
  have h2 : (B.filter fun e => ¬ p e).card ≤ (J.erase hi).card := by
    have : ∀ e ∈ B.filter fun e => ¬ p e, ∃ s ∈ J.erase hi, s < e.2 ∧
        ∀ a ∈ J, a ≤ e.1 → a ≤ s := fun e he => by
      obtain ⟨heB, hp⟩ := Finset.mem_filter.mp he
      obtain ⟨k, hk⟩ := ho e heB
      have hne : (J.filter fun a => a ≤ X k).Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨hlo, (hX k).1⟩⟩
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      refine ⟨_, Finset.mem_erase.mpr ⟨fun h' => hp ⟨hi, hhi, ?_, Or.inr rfl⟩, hs⟩,
        hs'.trans_lt hk.2, fun a ha hle => ?_⟩
      swap
      · have hle' : a ≤ X k := le_trans hle hk.1
        exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha, hle'⟩)
      rw [h'] at hs'
      rwa [le_antisymm hs' (hX k).2]
    choose! s hs hs1 hs2 using this
    have key (e) (he : e ∈ B.filter fun e => ¬ p e) (g) (hg : g ∈ B.filter fun e => ¬ p e)
        (hle : e.2 ≤ g.1) : s e < s g := by
      obtain ⟨heB, hpe⟩ := Finset.mem_filter.mp he
      obtain ⟨hgB, hpg⟩ := Finset.mem_filter.mp hg
      obtain ⟨u, hu, hu1, hu2⟩ := hj e heB g hgB hle
      have b1 : e.2 ≤ u := not_lt.mp fun h' => hpe ⟨u, hu, ⟨hu1.le, h'⟩, Or.inl hu1⟩
      have b2 : u ≤ g.1 := not_lt.mp fun h' => hpg ⟨u, hu, ⟨h'.le, hu2⟩, Or.inl h'⟩
      exact ((hs1 e he).trans_le b1).trans_le (hs2 g hg u hu b2)
    refine Finset.card_le_card_of_injOn s hs fun e he g hg heq => ?_
    rcases h.sep e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1 with h' | h' | h'
    · exact h'
    · exact absurd heq (key e he g hg h').ne
    · exact absurd heq (key g hg e he h').ne'
  have h3 := Finset.card_filter_add_card_filter_not (s := B) p
  have h4 := Finset.card_erase_add_one hhi
  omega

end OracleCount
