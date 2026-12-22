module

public import Count.Fit
public import Mathlib.Tactic.FieldSimp

/-! # Histograms on the whole line

A fit is a finite set of disjoint bins [l,r), l < r, that covers every observation. Its height is
zero outside the bins, so the loss there is the integral of f². This is no restriction compared
with partitions of the line into infinitely many finite bins. Such a partition has at most n
occupied bins, and its histogram vanishes on the others. Keeping the occupied bins gives a fit in the
present sense with the same histogram, loss and occupied count. The converse, filling the gaps with
a locally finite family of empty bins, is proved in `TailCounts.Cover`, together with the
resulting equality of the attainable pairs. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {l x r : ℝ}

/-- Finitely many disjoint finite bins that contain all observations. -/
structure LineFit (X : Fin n → ℝ) (B : Bins) : Prop where
  proper : ∀ e ∈ B, e.1 < e.2
  sep : ∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1
  covers : ∀ k, ∃ e ∈ B, X k ∈ Ico e.1 e.2

/-- Integrated squared error of the histogram with empirical bin masses. -/
def lineLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ := ∫ x, (histogram X B x - f x) ^ 2

/-- Within τ of the infimum. -/
def LineNear (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  LineFit X B ∧ ∀ C, LineFit X C → lineLoss f X B ≤ lineLoss f X C + τ

/-- Occupied counts attainable arbitrarily close to the infimum at this sample. -/
def lineCounts (f : ℝ → ℝ) (X : Fin n → ℝ) : Set ℕ :=
  {m | ∀ τ : ℝ, 0 < τ → ∃ B, LineNear f X τ B ∧ occupied X B = m}

/-- The smallest of these counts. -/
def leastCount (f : ℝ → ℝ) (X : Fin n → ℝ) : ℕ := sInf (lineCounts f X)

/-- A probability density with finite integral of its square. -/
structure SquareDensity (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  total : ∫ x, f x = 1
  sq : Integrable fun x => f x ^ 2

theorem lineLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : 0 ≤ lineLoss f X B :=
  integral_nonneg fun _ => sq_nonneg _

theorem LineFit.disjoint (h : LineFit X B) :
    PairwiseDisjoint (↑B : Set (ℝ × ℝ)) (fun e => Ico e.1 e.2) := by
  intro e he g hg heg
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases (h.sep e he g hg).resolve_left heg with h | h
  · exact hx.2.not_ge (h.trans hy.1)
  · exact hy.2.not_ge (h.trans hx.1)

theorem LineFit.histogram_eq (h : LineFit X B) {e : ℝ × ℝ} (he : e ∈ B) (hx : x ∈ Ico e.1 e.2) :
    histogram X B x = sampleHeight X e.1 e.2 := by
  rw [histogram, Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  intro g hg hne
  exact indicator_of_notMem (fun hy => disjoint_left.mp (h.disjoint hg he hne) hy hx) _

theorem histogram_eq_zero (hx : ∀ e ∈ B, x ∉ Ico e.1 e.2) : histogram X B x = 0 :=
  Finset.sum_eq_zero fun e he => indicator_of_notMem (hx e he) _

/-- One bin's part of the loss, relative to an empty bin. -/
def binValue (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  (sampleMass X l r ^ 2 - 2 * sampleMass X l r * ∫ t in Ico l r, f t) / (r - l)

theorem LineFit.loss_eq (h : LineFit X B) (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) :
    lineLoss f X B = (∫ x, f x ^ 2) + ∑ e ∈ B, binValue f X e.1 e.2 := by
  let g : ℝ × ℝ → ℝ → ℝ := fun e => (Ico e.1 e.2).indicator fun x =>
    sampleHeight X e.1 e.2 ^ 2 - 2 * sampleHeight X e.1 e.2 * f x
  have hpt (x) : (histogram X B x - f x) ^ 2 = f x ^ 2 + ∑ e ∈ B, g e x := by
    by_cases hx : ∃ e ∈ B, x ∈ Ico e.1 e.2
    · obtain ⟨e, he, hx⟩ := hx
      rw [h.histogram_eq he hx, Finset.sum_eq_single_of_mem e he]
      · simp only [g, indicator_of_mem hx]; ring
      · intro e' he' hne
        exact indicator_of_notMem (fun hy => disjoint_left.mp (h.disjoint he' he hne) hy hx) _
    · push Not at hx
      rw [histogram_eq_zero hx, Finset.sum_eq_zero fun e he => indicator_of_notMem (hx e he) _]
      ring
  have hgi (e : ℝ × ℝ) : IntegrableOn (fun x =>
      sampleHeight X e.1 e.2 ^ 2 - 2 * sampleHeight X e.1 e.2 * f x) (Ico e.1 e.2) :=
    (integrableOn_const (by simp)).sub (hf.integrableOn.const_mul _)
  have hg (e : ℝ × ℝ) : Integrable (g e) := (integrable_indicator_iff measurableSet_Ico).mpr (hgi e)
  unfold lineLoss
  simp_rw [hpt]
  rw [integral_add hf2 (integrable_finsetSum _ fun e _ => hg e), integral_finsetSum _ fun e _ => hg e]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : 0 < e.2 - e.1 := sub_pos.mpr (h.proper e he)
  simp only [g]
  rw [integral_indicator measurableSet_Ico, integral_sub (integrableOn_const (by simp))
    (hf.integrableOn.const_mul _), integral_const_mul, setIntegral_const]
  simp only [Real.volume_real_Ico_of_le (h.proper e he).le, smul_eq_mul, binValue, sampleHeight]
  field_simp

theorem LineFit.split (h : LineFit X B) (he : (l,r) ∈ B) (hlx : l < x) (hxr : x < r) :
    LineFit X (splitBin B l x r) := by
  have old (e : ℝ × ℝ) (he' : e ∈ B.erase (l,r)) : e.2 ≤ l ∨ r ≤ e.1 := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp he'
    exact (h.sep _ hb _ he).resolve_left hne
  unfold splitBin
  constructor
  · intro e he'
    simp only [Finset.mem_insert] at he'
    rcases he' with rfl | rfl | hm
    · exact hlx
    · exact hxr
    · exact h.proper _ (Finset.mem_erase.mp hm).2
  · intro e he' f hf'
    simp only [Finset.mem_insert] at he' hf'
    rcases he' with rfl | rfl | hm <;> rcases hf' with rfl | rfl | hn
    · exact Or.inl rfl
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr ((old _ hn).symm.imp_left (hxr.le.trans ·))
    · exact Or.inr (Or.inr le_rfl)
    · exact Or.inl rfl
    · exact Or.inr ((old _ hn).symm.imp_right (·.trans hlx.le))
    · exact Or.inr ((old _ hm).imp_right (hxr.le.trans ·))
    · exact Or.inr ((old _ hm).imp_left (·.trans hlx.le))
    · exact h.sep _ (Finset.mem_erase.mp hm).2 _ (Finset.mem_erase.mp hn).2
  · intro k
    obtain ⟨e, he', ht'⟩ := h.covers k
    by_cases heq : e = (l,r)
    · subst e
      rcases lt_or_ge (X k) x with htx | htx
      · exact ⟨(l,x), by simp, ht'.1, htx⟩
      · exact ⟨(x,r), by simp, htx, ht'.2⟩
    · exact ⟨e, by simp [heq, he'], ht'⟩

theorem LineFit.split_loss (h : LineFit X B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (he : (l,r) ∈ B) (hlx : l < x) (hxr : x < r) :
    lineLoss f X B - lineLoss f X (splitBin B l x r) =
      binValue f X l r - binValue f X l x - binValue f X x r := by
  have h₁ : (l,x) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x,r) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h₁, hlx.ne]
  have hm : (x,r) ∉ B.erase (l,r) := by simp [h₂]
  rw [h.loss_eq hf hf2, (h.split he hlx hxr).loss_eq hf hf2]
  unfold splitBin
  rw [← Finset.add_sum_erase B _ he, Finset.sum_insert hn, Finset.sum_insert hm]
  ring

theorem LineNear.split_le {τ : ℝ} (h : LineNear f X τ B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (he : (l,r) ∈ B) (hlx : l < x) (hxr : x < r) :
    binValue f X l r - binValue f X l x - binValue f X x r ≤ τ := by
  rw [← h.1.split_loss hf hf2 he hlx hxr]
  linarith [h.2 _ (h.1.split he hlx hxr)]

theorem setIntegral_Ico_split (hf : Integrable f) (hlx : l ≤ x) (hxr : x ≤ r) :
    (∫ t in Ico l x, f t) + ∫ t in Ico x r, f t = ∫ t in Ico l r, f t := by
  rw [← Ico_union_Ico_eq_Ico hlx hxr, setIntegral_union (Ico_disjoint_Ico_same)
    measurableSet_Ico hf.integrableOn hf.integrableOn]

/-- **Exact split identity.** With lengths a, b, difference d of the true average densities and
difference D of the empirical heights, cutting at x reduces the loss by ab/(a+b) D (2d - D). -/
theorem split_identity (X : Fin n → ℝ) (hf : Integrable f) (hlx : l < x) (hxr : x < r) :
    binValue f X l r - binValue f X l x - binValue f X x r =
      (x - l) * (r - x) / ((x - l) + (r - x)) *
        ((sampleHeight X l x - sampleHeight X x r) *
          (2 * ((∫ t in Ico l x, f t) / (x - l) - (∫ t in Ico x r, f t) / (r - x)) -
            (sampleHeight X l x - sampleHeight X x r))) := by
  have ha : x - l ≠ 0 := (sub_pos.mpr hlx).ne'
  have hb : r - x ≠ 0 := (sub_pos.mpr hxr).ne'
  have hw : (x - l) + (r - x) ≠ 0 := (add_pos (sub_pos.mpr hlx) (sub_pos.mpr hxr)).ne'
  unfold binValue sampleHeight
  rw [← setIntegral_Ico_split hf hlx.le hxr.le, ← sampleMass_split X hlx.le hxr.le,
    show r - l = (x - l) + (r - x) by ring]
  generalize x - l = a at *
  generalize r - x = b at *
  field_simp
  ring

/-- The same identity for the integrated squared errors of the two histograms. -/
theorem LineFit.split_loss_identity (h : LineFit X B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (he : (l,r) ∈ B) (hlx : l < x) (hxr : x < r) :
    lineLoss f X B - lineLoss f X (splitBin B l x r) =
      (x - l) * (r - x) / ((x - l) + (r - x)) *
        ((sampleHeight X l x - sampleHeight X x r) *
          (2 * ((∫ t in Ico l x, f t) / (x - l) - (∫ t in Ico x r, f t) / (r - x)) -
            (sampleHeight X l x - sampleHeight X x r))) := by
  rw [h.split_loss hf hf2 he hlx hxr, split_identity X hf hlx hxr]

theorem LineFit.occupied_le (h : LineFit X B) : occupied X B ≤ n := by
  classical
  have : ∀ e ∈ B.filter (fun e => 0 < sampleMass X e.1 e.2), ∃ k, X k ∈ Ico e.1 e.2 := by
    intro e he
    have hp := (Finset.mem_filter.mp he).2
    by_contra! hn
    rw [sampleMass_card] at hp
    simp [hn] at hp
  rcases (B.filter fun e => 0 < sampleMass X e.1 e.2).eq_empty_or_nonempty with h0 | ⟨e₀, h₀⟩
  · simp [occupied, h0]
  have hne : Nonempty (Fin n) := ⟨(this e₀ h₀).choose⟩
  choose! k hk using this
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n))) k
    (fun _ _ => Finset.mem_univ _) (s := B.filter (fun e => 0 < sampleMass X e.1 e.2)) (by
      intro e he g hg heq
      by_contra hne
      have h1 := hk e he
      rw [heq] at h1
      exact disjoint_left.mp (h.disjoint (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hg).1 hne)
        h1 (hk g hg))
  simpa [occupied] using this

theorem exists_lineFit (X : Fin n → ℝ) : ∃ B, LineFit X B := by
  let M := 1 + ∑ k, |X k|
  have hk (k) : |X k| < M := by
    have := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    simp only [M]; linarith
  have hM : 0 < M := by
    have := Finset.sum_nonneg fun (k : Fin n) (_ : k ∈ Finset.univ) => abs_nonneg (X k)
    simp only [M]; linarith
  refine ⟨{(-M, M)}, ⟨?_, ?_, ?_⟩⟩
  · intro e he; rw [Finset.mem_singleton.mp he]; simp only; linarith
  · intro e he g hg
    exact Or.inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hg).symm)
  · intro k
    exact ⟨_, Finset.mem_singleton_self _, (abs_lt.mp (hk k)).1.le, (abs_lt.mp (hk k)).2⟩

theorem exists_lineNear (f : ℝ → ℝ) (X : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, LineNear f X τ B := by
  let S : Set ℝ := lineLoss f X '' {B | LineFit X B}
  have hb : BddBelow S := ⟨0, by rintro _ ⟨B, _, rfl⟩; exact lineLoss_nonneg f X B⟩
  have hne : S.Nonempty := (exists_lineFit X).elim fun B hB => ⟨_, B, hB, rfl⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hτ
  exact ⟨B, hB, fun C hC => hlt.le.trans (add_le_add (csInf_le hb ⟨C, hC, rfl⟩) le_rfl)⟩

/-- Some count is attained at every tolerance, so `leastCount` is a genuine minimum. -/
theorem lineCounts_nonempty (f : ℝ → ℝ) (X : Fin n → ℝ) : (lineCounts f X).Nonempty := by
  by_contra hbad
  have hw : ∀ m ∈ Finset.range (n + 1), ∃ τ : ℝ, 0 < τ ∧ ∀ B, LineNear f X τ B → occupied X B ≠ m := by
    intro m _
    by_contra! h
    exact hbad ⟨m, h⟩
  choose! t ht hbad' using hw
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) t ⟨0, by simp⟩
  obtain ⟨B, hB, hn⟩ := exists_lineNear f X (ht m₀ hm₀)
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hB.occupied_le)
  exact hbad' _ hm B ⟨hB, fun D hD => (hn D hD).trans (add_le_add le_rfl (hmin _ hm))⟩ rfl

theorem leastCount_mem (f : ℝ → ℝ) (X : Fin n → ℝ) : leastCount f X ∈ lineCounts f X :=
  Nat.sInf_mem (lineCounts_nonempty f X)

/-- A bound for all fits within some positive tolerance passes to the least count. -/
theorem le_leastCount {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ B, LineNear f X τ B → k ≤ occupied X B) : k ≤ leastCount f X := by
  obtain ⟨B, hB, he⟩ := leastCount_mem f X τ hτ
  exact he ▸ h B hB

end OracleCount
