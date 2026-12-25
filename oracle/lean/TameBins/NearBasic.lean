module

public import TameBins.CountInterface
public import TameBins.LinksExist
import Mathlib.Tactic

/-!
# Basic facts about near best fits with knots in `D`

The loss of a fit is the sum of `binValue`, which makes sense for every integrable `f`. Main facts:
a part of a fit between two knots can be replaced (`NearD.replace`, `NearD.replace_loss`), one more
knot costs at most the squared count errors over the lengths (`FitD.cut`), and the bounds `MeetD`
add up (`MeetD.union`, `MeetD.sum`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount
open OracleCount.LineCount (number number_split split_cost CutOK)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D S S' : Set ℝ} {B C P : Bins}
  {a b c c' l r v τ τ' κ : ℝ}

/-! ### The law of the sample -/

theorem samples_eq_tail (f : ℝ → ℝ) (n : ℕ) :
    samples f n = OracleCount.sampleLaw n (tailLaw f) := rfl

theorem Density.tail (hf : Density f) : IsProbabilityMeasure (tailLaw f) := hf.prob

theorem Density.real_eq (hf : Density f) {A : Set ℝ} (hA : MeasurableSet A) :
    (tailLaw f).real A = ∫ x in A, f x := by
  rw [measureReal_def, tailLaw, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    hf.integrable.integrableOn (ae_of_all _ fun x => hf.nonneg x), ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => hf.nonneg x

theorem Density.real_Ico (hf : Density f) (hab : a ≤ b) :
    (tailLaw f).real (Ico a b) = ∫ x in a..b, f x := by
  rw [hf.real_eq measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

theorem prim_diff (hf : Integrable f) (a b : ℝ) : prim f b - prim f a = ∫ x in a..b, f x := by
  rw [prim, prim, intervalIntegral.integral_interval_sub_left hf.intervalIntegrable
    hf.intervalIntegrable]

theorem Density.massErr_eq (hf : Density f) (X : Fin n → ℝ) (hab : a ≤ b) :
    massErr f X a b = sampleMass X a b - (tailLaw f).real (Ico a b) := by
  rw [hf.real_Ico hab, massErr, prim_diff hf.integrable]

/-- `D` contains the points where `f` is not zero. -/
theorem IsDomain.mem (hD : IsDomain f D) {x : ℝ} (hx : f x ≠ 0) : x ∈ D := by
  by_contra h; exact hx (hD.support x h)

/-! ### Near fits -/

theorem NearD.mono (h : NearD D f X τ B) (hτ : τ ≤ τ') : NearD D f X τ' B :=
  ⟨h.1, fun C hC => (h.2 C hC).trans (by linarith)⟩

/-- A fit whose loss is not much larger is also near the least loss. -/
theorem NearD.trans (h : NearD D f X τ B) (hC : FitD D X C)
    (hle : ∑ e ∈ C, binValue f X e.1 e.2 ≤ ∑ e ∈ B, binValue f X e.1 e.2 + κ) :
    NearD D f X (τ + κ) C :=
  ⟨hC, fun E hE => by linarith [h.2 E hE]⟩

theorem binValue_empty (h : sampleMass X l r = 0) : binValue f X l r = 0 := by
  rw [binValue, h]; simp

theorem sampleMass_nonneg (X : Fin n → ℝ) (l r : ℝ) : 0 ≤ sampleMass X l r := by
  rw [sampleMass_card]; positivity

theorem sampleMass_eq_zero (h : ∀ i, X i ∉ Ico l r) : sampleMass X l r = 0 :=
  le_antisymm (not_lt.1 fun h1 => by
    obtain ⟨i, hi⟩ := sampleMass_pos.1 h1; exact h i hi) (sampleMass_nonneg X l r)

/-- The fit with the bins between two knots replaced by a patch. -/
theorem FitD.swap (h : FitD D X B) (hD : D.OrdConnected) (haD : a ∈ D) (hbD : b ∈ D)
    (ha : IsKnot B a) (hb : IsKnot B b) (hP : Patch (fun _ => True) a b P) :
    FitD D X (B \ insideBins B a b ∪ P) ∧ Disjoint (B \ insideBins B a b) P := by
  have hB := h.1
  have hI {e : ℝ × ℝ} : e ∈ insideBins B a b ↔ e ∈ B ∧ a ≤ e.1 ∧ e.2 ≤ b := Finset.mem_filter
  have hout {e : ℝ × ℝ} (he : e ∈ B \ insideBins B a b) : e.2 ≤ a ∨ b ≤ e.1 := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    by_contra! h3
    exact h2 (hI.mpr ⟨h1, not_lt.mp fun h4 => (ha e h1 h4).not_gt h3.1, hb e h1 h3.2⟩)
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun e he => ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hB.proper e (Finset.mem_sdiff.mp he).1
    · exact (hP.proper e he).2.1
  · intro e he d hd
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hd with hd | hd
    · exact hB.sep e (Finset.mem_sdiff.mp he).1 d (Finset.mem_sdiff.mp hd).1
    · have h1 := hP.proper d hd
      exact .inr ((hout he).imp (fun h => h.trans h1.1) fun h => h1.2.2.trans h)
    · have h1 := hP.proper e he
      exact .inr ((hout hd).symm.imp (fun h => h1.2.2.trans h) fun h => h.trans h1.1)
    · exact hP.sep e he d hd
  · intro k
    obtain ⟨e, he, hk⟩ := hB.covers k
    by_cases hei : e ∈ insideBins B a b
    · have h1 := hI.mp hei
      obtain ⟨d, hd, hk'⟩ := hP.covers (X k) ⟨h1.2.1.trans hk.1, hk.2.trans_le h1.2.2⟩
      exact ⟨d, Finset.mem_union_right _ hd, hk'⟩
    · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hei⟩), hk⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact h.2 e (Finset.mem_sdiff.mp he).1
    · obtain ⟨h1, h2, h3⟩ := hP.proper e he
      exact ⟨hD.out haD hbD ⟨h1, h2.le.trans h3⟩, hD.out haD hbD ⟨h1.trans h2.le, h3⟩⟩
  · refine Finset.disjoint_left.mpr fun e he hd => ?_
    have h1 := hP.proper e hd
    rcases hout he with h2 | h2 <;> linarith

/-- **Replacing a part of a fit.** Between two knots of a near best fit, each patch that contains
its bins is near best among all patches. -/
theorem NearD.replace (h : NearD D f X τ B) (hD : D.OrdConnected) (haD : a ∈ D) (hbD : b ∈ D)
    (ha : IsKnot B a) (hb : IsKnot B b) (hC : Patch (fun _ => True) a b C)
    (hIC : insideBins B a b ⊆ C) (hP : Patch (fun _ => True) a b P) :
    ∑ e ∈ C, binValue f X e.1 e.2 ≤ ∑ e ∈ P, binValue f X e.1 e.2 + τ := by
  have hB := h.1.1
  obtain ⟨hfit, hdis⟩ := h.1.swap hD haD hbD ha hb hP
  have h1 := h.2 _ hfit
  have hs : ∑ e ∈ B, binValue f X e.1 e.2 = ∑ e ∈ B \ insideBins B a b, binValue f X e.1 e.2 +
      ∑ e ∈ insideBins B a b, binValue f X e.1 e.2 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  rw [Finset.sum_union hdis, hs] at h1
  have h2 : ∑ e ∈ C, binValue f X e.1 e.2 = ∑ e ∈ insideBins B a b, binValue f X e.1 e.2 := by
    refine (Finset.sum_subset hIC fun c hc hcI => binValue_empty (sampleMass_eq_zero ?_)).symm
    intro i hi
    obtain ⟨e, he, hk⟩ := hB.covers i
    have hc' := hC.proper c hc
    have heI : e ∈ insideBins B a b := meetBins_inside ha hb (mem_meetBins.mpr
      ⟨he, i, hk, hc'.1.trans hi.1, hi.2.trans_le hc'.2.2⟩)
    rcases hC.sep c hc e (hIC heI) with h6 | h6 | h6
    · exact hcI (h6 ▸ heI)
    · linarith [hi.2, hk.1]
    · linarith [hi.1, hk.2]
  rw [h2]
  linarith

/-- The loss on an interval on which `f` is square integrable. -/
theorem patch_loss (hC : Patch (fun _ => True) a b C) (hab : a ≤ b) (hf : Integrable f)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) (X : Fin n → ℝ) :
    lossOf f X C = ∑ e ∈ C, binValue f X e.1 e.2 + ∫ x in a..b, f x ^ 2 := by
  rw [← hC.sum_integral hab hf2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨p1, p2, p3⟩ := hC.proper e he
  have hw := (sub_pos.mpr p2).ne'
  let H := sampleHeight X e.1 e.2
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume e.1 e.2 := by
    refine hf2.mono_set ?_
    rw [uIcc_of_le p2.le, uIcc_of_le hab]
    exact Icc_subset_Icc p1 p3
  have h2 : IntervalIntegrable (fun x => 2*H*f x) volume e.1 e.2 :=
    (hf.const_mul _).intervalIntegrable
  have h3 : binLossOf f X e.1 e.2 = (∫ x in e.1..e.2, f x ^ 2) - 2*H*(∫ x in e.1..e.2, f x) +
      (e.2-e.1)*H^2 := by
    rw [← intervalIntegral.integral_const_mul, ← smul_eq_mul (e.2-e.1),
      ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
      ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
    unfold binLossOf
    congr 1; ext x; ring
  rw [h3, binValue, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le p2.le]
  simp only [H, sampleHeight]
  field_simp
  ring

/-- `NearD.replace` for the integrated squared error. -/
theorem NearD.replace_loss (h : NearD D f X τ B) (hD : D.OrdConnected) (hf : Integrable f)
    (hab : a ≤ b) (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) (haD : a ∈ D)
    (hbD : b ∈ D) (ha : IsKnot B a) (hb : IsKnot B b) (hC : Patch (fun _ => True) a b C)
    (hIC : insideBins B a b ⊆ C) (hP : Patch (fun _ => True) a b P) :
    lossOf f X C ≤ lossOf f X P + τ := by
  rw [patch_loss hC hab hf hf2, patch_loss hP hab hf hf2]
  linarith [h.replace hD haD hbD ha hb hC hIC hP]

/-! ### One more knot -/

theorem split_sum (h : LineFit X B) (he : (l, r) ∈ B) (hlv : l < v) (hvr : v < r) :
    ∑ e ∈ splitBin B l v r, binValue f X e.1 e.2 = ∑ e ∈ B, binValue f X e.1 e.2 +
      (binValue f X l v + binValue f X v r - binValue f X l r) := by
  have h₁ : (l,v) ∉ B := by
    intro hm
    rcases h.sep _ hm _ he with h1 | h1 | h1
    · exact hvr.ne (Prod.ext_iff.1 h1).2
    · dsimp only at h1; linarith
    · dsimp only at h1; linarith
  have h₂ : (v,r) ∉ B := by
    intro hm
    rcases h.sep _ hm _ he with h1 | h1 | h1
    · exact hlv.ne' (Prod.ext_iff.1 h1).1
    · dsimp only at h1; linarith
    · dsimp only at h1; linarith
  have hn : (l,v) ∉ insert (v,r) (B.erase (l,r)) := by simp [h₁, hlv.ne]
  have hm : (v,r) ∉ B.erase (l,r) := by simp [h₂]
  unfold splitBin
  rw [← Finset.add_sum_erase B _ he, Finset.sum_insert hn, Finset.sum_insert hm]
  ring

/-- **One more knot** at `v ∈ D`. The loss grows by at most `κ`. -/
theorem FitD.cut (hB : FitD D X B) (hf : Integrable f) (hvD : v ∈ D) (hκ : 0 ≤ κ)
    (hv : CutOK univ f X v κ) :
    ∃ B', FitD D X B' ∧ IsKnot B' v ∧ (∀ x, IsKnot B x → IsKnot B' x) ∧
      (∀ x, x ≠ v → IsKnot B' x → IsKnot B x) ∧
      ∑ e ∈ B', binValue f X e.1 e.2 ≤ ∑ e ∈ B, binValue f X e.1 e.2 + κ ∧
      (∀ e, e.2 ≤ v ∨ v ≤ e.1 → e ∈ B → e ∈ B') ∧
      ∀ p : ℝ × ℝ → Prop, number p B' ≤ number p B + 2 ∧ number p B ≤ number p B' + 2 := by
  by_cases h : IsKnot B v
  · exact ⟨B, hB, h, fun _ h => h, fun _ _ h => h, by linarith,
      fun e _ he => he, fun p => ⟨by omega, by omega⟩⟩
  unfold IsKnot at h
  push Not at h
  obtain ⟨⟨l, r⟩, he, hl, hr⟩ := h
  dsimp only at hl hr
  have hfit := hB.1.split he hl hr
  refine ⟨splitBin B l v r, ⟨hfit, fun e he' => ?_⟩, ?_, fun x hx => ?_, fun x hxv hx => ?_,
    ?_, fun e h he' => ?_, fun p => number_split p B l v r⟩
  · simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact ⟨(hB.2 (l,r) he).1, hvD⟩
    · exact ⟨hvD, (hB.2 (l,r) he).2⟩
    · exact hB.2 e (Finset.mem_erase.mp h).2
  · exact (hfit.isKnot (show (l,v) ∈ _ by simp [splitBin])).2
  · intro e he' hlt
    simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact hr.le.trans (hx (l,r) he hlt)
    · exact hx (l,r) he (hl.trans hlt)
    · exact hx e (Finset.mem_erase.mp h).2 hlt
  · intro e he' hlt
    by_contra! hlt'
    by_cases h : e = (l,r)
    · subst h
      rcases lt_or_gt_of_ne hxv with h1 | h1
      · exact (hx (l,v) (by simp [splitBin]) hlt).not_gt h1
      · exact (hx (v,r) (by simp [splitBin]) h1).not_gt hlt'
    · exact (hx e (by simp [splitBin, h, he']) hlt).not_gt hlt'
  · rw [split_sum hB.1 he hl hr]
    linarith [split_cost hf X hl hr, hv l r (mem_univ _) hl hr]
  · have : e ≠ (l,r) := by
      rintro rfl
      rcases h with h | h <;> dsimp only at h <;> linarith
    simp [splitBin, this, he']

/-! ### Bounds in mean -/

theorem MeetD.mono (h : MeetD D f n S c) (hS : S' ⊆ S) (hc : c ≤ c') : MeetD D f n S' c' := by
  obtain ⟨U, h1, h2, h3⟩ := h
  refine ⟨U, h1, h2.trans hc, h3.mono fun X ⟨τ, hτ, hX⟩ => ⟨τ, hτ, fun B hB => ?_⟩⟩
  exact (Nat.cast_le.mpr (meets_mono hS)).trans (hX B hB)

theorem MeetD.union (h : MeetD D f n S c) (h' : MeetD D f n S' c') :
    MeetD D f n (S ∪ S') (c + c') := by
  obtain ⟨U, h1, h2, h3⟩ := h
  obtain ⟨U', h1', h2', h3'⟩ := h'
  refine ⟨fun X => U X + U' X, h1.add h1', ?_, ?_⟩
  · rw [integral_add h1 h1']; exact add_le_add h2 h2'
  · filter_upwards [h3, h3'] with X ⟨τ, hτ, hX⟩ ⟨τ', hτ', hX'⟩
    refine ⟨min τ τ', lt_min hτ hτ', fun B hB => ?_⟩
    refine (Nat.cast_le.mpr (meets_union X B S S')).trans ?_
    push_cast
    exact add_le_add (hX B (hB.mono (min_le_left _ _))) (hX' B (hB.mono (min_le_right _ _)))

/-- The number of bins that meet `S` is at most the number of observations in `S`. -/
theorem MeetD.tally (hf : Density f) (D : Set ℝ) (n : ℕ) (hS : MeasurableSet S) :
    MeetD D f n S (n * ∫ x in S, f x) := by
  have := hf.tail
  obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) hS
  rw [hf.real_eq hS] at m2
  exact ⟨_, m1, m2.le, ae_of_all _ fun X => ⟨1, one_pos, fun B hB => by
    exact_mod_cast meets_le_tally hB.1.1 S⟩⟩

theorem MeetD.sum {ι : Type*} (hf : Density f) (s : Finset ι) {S : ι → Set ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, MeetD D f n (S i) (c i)) : MeetD D f n (⋃ i ∈ s, S i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (MeetD.tally hf D n MeasurableSet.empty).mono (by simp) (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A set without mass has no observations. -/
theorem MeetD.union_null (h : MeetD D f n S c) (h0 : ∀ᵐ x, x ∈ S' → f x = 0) (hf : Density f) :
    MeetD D f n (S ∪ S') c := by
  obtain ⟨U, h1, h2, h3⟩ := h
  refine ⟨U, h1, h2, ?_⟩
  filter_upwards [h3, ae_samples hf n (P := fun x => x ∉ S') (h0.mono fun x hx h1 h2 => h1 (hx h2))]
    with X ⟨τ, hτ, hX⟩ h4
  refine ⟨τ, hτ, fun B hB => le_trans (Nat.cast_le.2 (Finset.card_le_card fun e he => ?_)) (hX B hB)⟩
  obtain ⟨h5, i, h6, h7⟩ := mem_meetBins.1 he
  exact mem_meetBins.2 ⟨h5, i, h6, h7.resolve_right (h4 i)⟩

end TameBins
