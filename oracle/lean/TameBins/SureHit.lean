module

public import TameBins.SureWeak
public import TameBins.GapExist
public import TameBins.FlatCross
public import TameBins.RestInside
import Mathlib.Tactic

/-!
# Bins of best histograms that meet a set

The contents of a best histogram and the sample determine which bins meet a set `S` (`hit`). So a bound
for the bins that meet `S` for all near fits (`AtMost`) is the same as a bound for all best contents
(`atMost_of_best`, `AtMost.best`). For an interval the number is the number of bins inside, up to two
(`hit_core`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss)
open OracleCount (Bins meets binValue sampleMass)
open Rest (inside)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D S S' : Set ℝ} {s : List Knot} {p q : Knot} {a b : ℝ}

/-- The number of bins with an observation whose rank has the property `R`. The first bin starts at
rank `o`. -/
def hit (R : ℕ → Prop) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | o, m :: c => (open Classical in if ∃ r, o ≤ r ∧ r < o + m ∧ R r then 1 else 0) + hit R (o + m) c

/-- The ranks of the observations in `S`. -/
def ranks (X : Fin n → ℝ) (S : Set ℝ) (r : ℕ) : Prop := ∃ i, X i ∈ S ∧ below X (X i) = r

/-- The number of bins that meet `S`, for given contents. -/
def hits (X : Fin n → ℝ) (S : Set ℝ) (c : List ℕ) : ℕ := hit (ranks X S) 0 c

theorem hit_le (R : ℕ → Prop) : ∀ o c, hit R o c ≤ c.length
  | _, [] => le_rfl
  | o, m :: c => by
    have := hit_le R (o + m) c
    rw [hit, List.length_cons]; split_ifs <;> omega

theorem hit_union {R R₁ R₂ : ℕ → Prop} (h : ∀ r, R r → R₁ r ∨ R₂ r) : ∀ o c,
    hit R o c ≤ hit R₁ o c + hit R₂ o c
  | _, [] => by simp [hit]
  | o, m :: c => by
    have ih := hit_union h (o + m) c
    simp only [hit]
    by_cases h1 : ∃ r, o ≤ r ∧ r < o + m ∧ R r
    · obtain ⟨r, a1, a2, a3⟩ := h1
      rcases h r a3 with a4 | a4
      · have : ∃ r, o ≤ r ∧ r < o + m ∧ R₁ r := ⟨r, a1, a2, a4⟩
        rw [ite_eq_left this]; split_ifs <;> omega
      · have : ∃ r, o ≤ r ∧ r < o + m ∧ R₂ r := ⟨r, a1, a2, a4⟩
        rw [ite_eq_left this]; split_ifs <;> omega
    · rw [ite_eq_right h1]; omega

/-! ## Ranks and knots -/

theorem lt_of_rank {t : ℝ} {k : ℕ} {i : Fin n} (h : k ≤ upto X t) (hi : below X (X i) < k) :
    X i ≤ t := by
  by_contra! hc
  have := FreeCuts.upto_le_below X hc; omega

theorem le_of_rank {t : ℝ} {k : ℕ} {i : Fin n} (h : below X t ≤ k) (hi : k ≤ below X (X i)) :
    t ≤ X i := by
  by_contra! hc
  have := FlatPiece.below_succ hc
  have e : FlatPiece.rank X i = below X (X i) := rfl
  omega

theorem rank_lt_iff {t : ℝ} {i : Fin n} : below X (X i) < below X t ↔ X i < t := by
  constructor
  · intro h
    by_contra! hc
    have := FreeCuts.below_mono X hc; omega
  · intro h
    have := FlatPiece.below_succ h
    have e : FlatPiece.rank X i = below X (X i) := rfl
    omega

/-- The value one for a bin that meets `S`. -/
def touch (X : Fin n → ℝ) (S : Set ℝ) (e : ℝ × ℝ) : ℝ := by
  classical exact if ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S then 1 else 0

theorem meets_sum (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) :
    (meets X B S : ℝ) = ∑ e ∈ B, touch X S e := by
  classical
  simp only [touch, Finset.sum_boole, meets, OracleCount.meetBins]

theorem list_hit (X : Fin n → ℝ) (S : Set ℝ) (L : List ℝ) (a : ℝ) (h : (a :: L).IsChain (· < ·)) :
    (hit (ranks X S) (below X a) (contents ((a :: L).map (leftKnot X))) : ℝ) =
      pairSum (touch X S) (a :: L) := by
  induction L generalizing a with
  | nil => simp [contents, pairSum, hit]
  | cons b L ih =>
    have hc := List.isChain_cons_cons.1 h
    have h2 := ih b hc.2
    have hm := FreeCuts.below_mono X hc.1.le
    simp only [List.map_cons] at h2 ⊢
    rw [contents, pairSum, ← h2]
    have e : (∃ i, X i ∈ Ico a b ∧ X i ∈ S) ↔
        ∃ r, below X a ≤ r ∧ r < below X b ∧ ranks X S r := by
      constructor
      · rintro ⟨i, h3, h4⟩
        exact ⟨_, FreeCuts.below_mono X h3.1, rank_lt_iff.2 h3.2, i, h4, rfl⟩
      · rintro ⟨r, h3, h4, i, h5, rfl⟩
        exact ⟨i, ⟨not_lt.1 fun h => (rank_lt_iff.2 h).not_ge h3, rank_lt_iff.1 h4⟩, h5⟩
    by_cases h1 : below X a < below X b
    · have h3 : below X a + (below X b - below X a) = below X b := by omega
      have h4 : (leftKnot X a).2 < (leftKnot X b).2 := h1
      rw [ite_eq_left h4, hit]
      change (((open Classical in if ∃ r, below X a ≤ r ∧ r < below X a + (below X b - below X a) ∧
        ranks X S r then 1 else 0) + hit _ (below X a + (below X b - below X a)) _ : ℕ) : ℝ) = _
      rw [h3, Nat.cast_add]
      congr 1
      by_cases h5 : ∃ i, X i ∈ Ico a b ∧ X i ∈ S
      · simp only [touch, h5, e.1 h5, ite_true, Nat.cast_one]
      · simp only [touch, h5, mt e.2 h5, ite_false, Nat.cast_zero]
    · have h3 : below X a = below X b := by omega
      have h4 : ¬∃ i, X i ∈ Ico a b ∧ X i ∈ S := by
        rw [e]; rintro ⟨r, h5, h6, -⟩; omega
      have h5 : ¬(leftKnot X a).2 < (leftKnot X b).2 := h1
      rw [ite_eq_right h5, h3]
      simp only [touch, h4, ite_false, zero_add]

/-! ## From near fits to best contents and back -/

/-- The contents of a fit. -/
theorem hist_of_fit (hD : D.Nonempty) {B : Bins} (h : FitD D X B) (f : ℝ → ℝ) :
    ∃ s, IsHist D X s ∧ loss f n s = ∑ e ∈ B, binValue f X e.1 e.2 ∧
      ∀ S, hits X S (contents s) = meets X B S := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨s, h1, h2, h3⟩ := exists_hist_of_bins hD h.1 h.2 f
    have : contents s = [] := List.length_eq_zero_iff.1 (by simpa [OracleCount.occupied] using h3)
    exact ⟨s, h1, h2, fun S => by simp [this, hits, hit, meets, OracleCount.meetBins]⟩
  obtain ⟨a, L, h1, h2, h3, h4⟩ := list_of_bins B h.1.proper h.1.sep hne
  have hgap (u v : ℝ) (hg : ∀ e ∈ B, e.2 ≤ u ∨ v ≤ e.1) (i : Fin n) : X i ∉ Ico u v := by
    intro hk
    obtain ⟨e, he, hx⟩ := h.1.covers i
    rcases hg e he with h' | h'
    · exact (hx.2.trans_le h').not_ge hk.1
    · exact (hk.2.trans_le h').not_ge hx.1
  have ha : below X a = 0 := by
    simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]
    intro k _
    obtain ⟨e, he, hx⟩ := h.1.covers k
    exact (h3 e he).1.trans hx.1
  refine ⟨(a :: L).map (leftKnot X), ⟨?_, ⟨leftKnot X a, rfl, ha⟩,
    ⟨leftKnot X ((a :: L).getLast (by simp)), ?_, ?_⟩, ?_, ?_⟩, ?_, fun S => ?_⟩
  · exact (List.isChain_map _).2 (h1.imp fun x y hxy => ⟨hxy, FreeCuts.below_mono X hxy.le⟩)
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp)]; rfl
  · simp only [leftKnot, below]
    rw [Finset.filter_true_of_mem]
    · simp
    · intro k _
      obtain ⟨e, he, hx⟩ := h.1.covers k
      exact hx.2.trans_le (h3 e he).2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, he, h5 | h5⟩ := h2 x hx
    · exact h5 ▸ (h.2 e he).1
    · exact h5 ▸ (h.2 e he).2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨le_rfl, FreeCuts.below_le_upto X x⟩
  · rw [(list_sums f X _ h1).1, h4 _ fun u v _ hg => ?_]
    simp [binValue, OracleCount.sampleMass_card, hgap u v hg]
  · have := list_hit X S L a h1
    rw [ha, h4 _ fun u v _ hg => ?_, ← meets_sum] at this
    · exact_mod_cast this
    · simp [touch, hgap u v hg]

/-- The bins of a histogram with left counts. -/
theorem fit_of_hist (h : IsHist D X s) (hl : ∀ p ∈ s, p.2 = below X p.1) (f : ℝ → ℝ) :
    ∃ B : Bins, FitD D X B ∧ ∑ e ∈ B, binValue f X e.1 e.2 = loss f n s ∧
      ∀ S, meets X B S = hits X S (contents s) := by
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  have e : ((p :: t).map Prod.fst).map (leftKnot X) = p :: t := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (p :: t)]
    exact List.map_congr_left fun q hq => Prod.ext rfl (hl q hq).symm
  have hc : ((p :: t).map Prod.fst).IsChain (· < ·) :=
    (List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1)
  have hs1 := (list_sums f X _ hc).1
  have hs2 := fun S => list_hit X S (t.map Prod.fst) p.1 (by simpa using hc)
  rw [e] at hs1
  have e' : (p.1 :: t.map Prod.fst).map (leftKnot X) = p :: t := e
  simp only [e'] at hs2
  obtain ⟨B, b1, b2, b3, b4⟩ := bins_of_list (t.map Prod.fst) p.1 (by simpa using hc)
  have hlast : (p.1 :: t.map Prod.fst).getLast (by simp) = ((p :: t).getLast (by simp)).1 := by
    have : p.1 :: t.map Prod.fst = (p :: t).map Prod.fst := rfl
    simp only [this, List.getLast_map]
  rw [hlast] at b3
  have hD : ∀ x ∈ p.1 :: t.map Prod.fst, x ∈ D := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show x ∈ (p :: t).map Prod.fst from hx)
    exact h.place q hq
  have hp0 : below X p.1 = 0 := (hl p (by simp)).symm.trans h0
  refine ⟨B, ⟨⟨fun e he => (b1 e he).1, b2, fun k => b3 _ ?_ ?_⟩,
    fun e he => ⟨hD _ (b1 e he).2.2.1, hD _ (b1 e he).2.2.2⟩⟩, ?_, fun S => ?_⟩
  · exact below_eq_none hp0 k
  · exact below_eq_all ((hl _ (List.getLast_mem _)).symm.trans h1) k
  · rw [hs1]; exact (b4 _).symm
  · have := hs2 S
    rw [hp0, b4, ← meets_sum] at this
    exact_mod_cast this.symm

/-- What is needed of a sample: no two observations are equal, and none is the right end of `D`. -/
def Fine (D : Set ℝ) (X : Fin n → ℝ) : Prop :=
  Function.Injective X ∧ ∀ i, X i ∈ D → ∃ b ∈ D, X i < b

/-- **Near fits have best contents.** -/
theorem best_of_near (hf : Density f) (hD : D.OrdConnected) (hD' : D.Nonempty) (hX : Fine D X) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → ∃ c ∈ best f D X, ∀ S, hits X S c = meets X B S := by
  classical
  have h1 (c : List ℕ) : ∃ ε : ℝ, 0 < ε ∧ (c ∉ best f D X → ∀ s, Near f D X ε s → contents s ≠ c) := by
    by_cases hc : c ∈ best f D X
    · exact ⟨1, one_pos, fun h => absurd hc h⟩
    · simp only [best, mem_ofPred_eq, not_forall, not_exists, not_and] at hc
      obtain ⟨ε, hε, h⟩ := hc
      exact ⟨ε, hε, fun _ s hs => h s hs⟩
  choose ε hε h1 using h1
  obtain ⟨τ, hτ, h2⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ c ∈ lists n, τ ≤ ε c := by
    have hF := (finite_lists n).toFinset
    refine ⟨(insert [] (finite_lists n).toFinset).inf' (by simp) ε,
      (Finset.lt_inf'_iff _).2 fun c _ => hε c, fun c hc => Finset.inf'_le _ (by simp [hc])⟩
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨s, h3, h4, h5⟩ := hist_of_fit hD' hB.1 f
  refine ⟨contents s, ?_, h5⟩
  by_contra hc
  refine h1 _ hc s ⟨h3, fun s' h' => ?_⟩ rfl
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨t, k1, k2, -, k4⟩ := h'.move hf.integrable (reaches_left hD hX.1 hX.2) hδ
  obtain ⟨C, k5, k6, -⟩ := fit_of_hist k1 k2 f
  have := hB.2 C k5
  have := h2 _ h3.contents_mem
  linarith

/-- **Best contents belong to near fits.** -/
theorem near_of_best (hf : Density f) (hD : D.OrdConnected) (hD' : D.Nonempty) (hX : Fine D X)
    {c : List ℕ} (hc : c ∈ best f D X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, NearD D f X τ B ∧ ∀ S, meets X B S = hits X S c := by
  obtain ⟨s, hs, rfl⟩ := hc (τ / 2) (half_pos hτ)
  obtain ⟨t, h1, h2, h3, h4⟩ :=
    hs.1.move hf.integrable (reaches_left hD hX.1 hX.2) (half_pos hτ)
  obtain ⟨B, h5, h6, h7⟩ := fit_of_hist h1 h2 f
  refine ⟨B, ⟨h5, fun C hC => ?_⟩, fun S => by rw [h7, h3]⟩
  obtain ⟨s', h9, h10, -⟩ := hist_of_fit hD' hC f
  linarith [hs.2 s' h9]

theorem atMost_of_best (hf : Density f) (hD : D.OrdConnected) (hD' : D.Nonempty) (hX : Fine D X)
    {y : ℝ} (h : ∀ c ∈ best f D X, (hits X S c : ℝ) ≤ y) : AtMost D f S y X := by
  obtain ⟨τ, hτ, h1⟩ := best_of_near hf hD hD' hX
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨c, hc, h2⟩ := h1 B hB
  rw [← h2 S]; exact h c hc

theorem AtMost.best (hf : Density f) (hD : D.OrdConnected) (hD' : D.Nonempty) (hX : Fine D X)
    {y : ℝ} (h : AtMost D f S y X) {c : List ℕ} (hc : c ∈ TameBins.best f D X) :
    (hits X S c : ℝ) ≤ y := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain ⟨B, h1, h2⟩ := near_of_best hf hD hD' hX hc hτ
  rw [← h2 S]; exact h B h1

/-! ## Bins in an interval -/

theorem hit_right (hab : a < b) : ∀ (s : List Knot) (p : Knot), Steps (p :: s) →
    (∀ z ∈ p :: s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) →
    hit (ranks X (Ico a b)) p.2 (Gap.right n (p :: s)) ≤ inside (Icc a b) (p :: s) +
      ((if p.1 < a then 1 else 0) + if p.1 < b then 1 else 0)
  | [], p, _, hc => by
    have h1 := hc p (by simp)
    rw [Gap.right, inside]
    split_ifs with h2 h3 h4 h4 h4 <;> simp only [hit] <;> try split_ifs
    all_goals try omega
    · rename_i h5
      obtain ⟨r, h6, -, i, h7, rfl⟩ := h5
      have := le_of_rank h1.1 h6
      exact absurd h7.2 (not_lt.2 (by linarith))
  | q :: s, p, h, hc => by
    have hpq := (List.isChain_cons_cons.1 h).1
    have ih := hit_right hab s q (List.isChain_cons_cons.1 h).2
      fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have h1 := hc p (by simp)
    have h2 := hc q (by simp)
    rw [Gap.right, inside]
    by_cases h3 : p.2 < q.2
    swap
    · have h4 : p.2 = q.2 := by omega
      rw [ite_eq_right h3, h4]
      simp only [lt_self_iff_false, false_and, ite_false, zero_add]
      refine ih.trans ?_
      have : (if q.1 < a then 1 else 0) ≤ if p.1 < a then 1 else 0 := by
        split_ifs <;> first | omega | linarith
      have : (if q.1 < b then 1 else 0) ≤ if p.1 < b then 1 else 0 := by
        split_ifs <;> first | omega | linarith
      omega
    rw [ite_eq_left h3, hit, show p.2 + (q.2 - p.2) = q.2 by omega]
    by_cases h4 : ∃ r, p.2 ≤ r ∧ r < q.2 ∧ ranks X (Ico a b) r
    swap
    · rw [ite_eq_right h4]
      have : (if q.1 < a then 1 else 0) ≤ if p.1 < a then 1 else 0 := by
        split_ifs <;> first | omega | linarith
      have : (if q.1 < b then 1 else 0) ≤ if p.1 < b then 1 else 0 := by
        split_ifs <;> first | omega | linarith
      omega
    rw [ite_eq_left h4]
    obtain ⟨r, h5, h6, i, h7, rfl⟩ := h4
    have k1 := le_of_rank h1.1 h5
    have k2 := lt_of_rank h2.2 h6
    have k3 : p.1 < b := k1.trans_lt h7.2
    have k4 : a ≤ q.1 := h7.1.trans k2
    simp only [k3, k4.not_gt, ite_true, ite_false, zero_add, mem_Icc] at ih ⊢
    by_cases k5 : p.1 < a
    · simp only [k5, ite_true]
      split_ifs at ih <;> omega
    · have k6 := not_lt.1 k5
      by_cases k7 : q.1 ≤ b
      · have : p.2 < q.2 ∧ (a ≤ p.1 ∧ p.1 ≤ b) ∧ a ≤ q.1 ∧ q.1 ≤ b := ⟨h3, ⟨k6, k3.le⟩, k4, k7⟩
        rw [ite_eq_left this]
        split_ifs at ih ⊢ <;> omega
      · have k8 : ¬q.1 < b := by linarith
        simp only [k8, ite_false] at ih
        omega

/-- **At most two bins that meet an interval are not inside.** -/
theorem hit_core (hab : a < b) (h : Gap.IsCore D X s) :
    hits X (Ico a b) (Gap.cells n s) ≤ inside (Icc a b) s + 2 := by
  obtain ⟨p, t, rfl, h1, -⟩ := h.exists_cons
  have h2 := hit_right (n := n) hab t p h1.chain h1.count
  have h3 := h1.count p (by simp)
  rw [hits, Gap.cells]
  split_ifs with h4
  · rw [hit, zero_add]
    by_cases h5 : ∃ r, 0 ≤ r ∧ r < p.2 ∧ ranks X (Ico a b) r
    · obtain ⟨r, -, h6, i, h7, rfl⟩ := h5
      have := h7.1.trans (lt_of_rank h3.2 h6)
      rw [ite_eq_right this.not_gt] at h2
      split_ifs at h2 ⊢ <;> omega
    · rw [ite_eq_right h5]
      split_ifs at h2 <;> omega
  · have h5 : p.2 = 0 := by omega
    rw [h5] at h2
    split_ifs at h2 <;> omega

end TameBins.Sure
