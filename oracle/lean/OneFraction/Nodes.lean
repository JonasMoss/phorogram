import OneFraction.Order
import AllowedBins.SparseMain
import Mathlib.Tactic

/-! # Sums over the cuts of a tree

`nodeSum φ t l r` adds φ over all cuts of the tree t on the bin [l,r). `lowSum τ φ t l r` adds only the
cuts of bins of width at most τ and of what lies below them. `trim τ t` keeps the other cuts. When
every bin has one prescribed cut, the best pruning of a fully grown tree is the best tree. -/
open MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree

/-- One prescribed fraction for every bin. -/
def one (F : ℝ → ℝ → ℝ) : ℝ × ℝ → Set ℝ := fun e => {F e.1 e.2}

def nodeSum (φ : ℝ → ℝ → ℝ → ℝ) : CutTree → ℝ → ℝ → ℝ
  | leaf, _, _ => 0
  | node p t u, l, r => φ l (l+p*(r-l)) r + (nodeSum φ t l (l+p*(r-l)) + nodeSum φ u (l+p*(r-l)) r)

def lowSum (τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) : CutTree → ℝ → ℝ → ℝ
  | leaf, _, _ => 0
  | node p t u, l, r => if r-l ≤ τ then nodeSum φ (node p t u) l r else
      lowSum τ φ t l (l+p*(r-l)) + lowSum τ φ u (l+p*(r-l)) r

def trim (τ : ℝ) : CutTree → ℝ → ℝ → CutTree
  | leaf, _, _ => leaf
  | node p t u, l, r => if r-l ≤ τ then leaf else node p (trim τ t l (l+p*(r-l))) (trim τ u (l+p*(r-l)) r)

/-- The change of an additive function when [l,r) is cut at c. -/
def change (s : ℝ × ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun l c r => s (l,c) + s (c,r) - s (l,r)

def depth : CutTree → ℕ
  | leaf => 0
  | node _ t u => max (depth t) (depth u) + 1

/-- The bins that occur in the tree, at the leaves or before. -/
def Cell : CutTree → ℝ → ℝ → ℝ × ℝ → Prop
  | leaf, l, r, e => e = (l,r)
  | node p t u, l, r, e => e = (l,r) ∨ Cell t l (l+p*(r-l)) e ∨ Cell u (l+p*(r-l)) r e

variable {η l r τ w : ℝ} {t u s : CutTree} {S : ℝ × ℝ → Set ℝ} {F : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ → ℝ → ℝ}

theorem cell_root (t : CutTree) (l r : ℝ) : Cell t l r (l,r) := by
  cases t
  · rfl
  · exact .inl rfl

theorem prunes_refl (t : CutTree) : Prunes t t := by
  induction t with
  | leaf => exact .stop _
  | node p t u h1 h2 => exact .keep p h1 h2

theorem cell_prune {e : ℝ × ℝ} (h : Cell t l r e) : ∃ s, Prunes s t ∧ e ∈ s.bins l r := by
  induction t generalizing l r with
  | leaf => exact ⟨leaf, .stop _, Finset.mem_singleton.2 h⟩
  | node p t u iht ihu =>
    rcases h with h | h | h
    · exact ⟨leaf, .stop _, Finset.mem_singleton.2 h⟩
    · obtain ⟨s, h1, h2⟩ := iht h
      exact ⟨node p s u, .keep p h1 (prunes_refl u), Finset.mem_union_left _ h2⟩
    · obtain ⟨s, h1, h2⟩ := ihu h
      exact ⟨node p t s, .keep p (prunes_refl t) h1, Finset.mem_union_right _ h2⟩

theorem sum_bins (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (s : ℝ × ℝ → ℝ) :
    ∑ e ∈ t.bins l r, s e = s (l,r) + nodeSum (change s) t l r := by
  induction t generalizing l r with
  | leaf => simp [bins, nodeSum]
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    rw [bins, Finset.sum_union (bins_disjoint hη ht hlr), iht ht.2.1 h1, ihu ht.2.2 h2]
    simp only [nodeSum, change]; ring

theorem trim_prunes (τ : ℝ) (t : CutTree) (l r : ℝ) : Prunes (trim τ t l r) t := by
  induction t generalizing l r with
  | leaf => exact .stop _
  | node p t u iht ihu =>
    unfold trim; split_ifs
    · exact .stop _
    · exact .keep p (iht _ _) (ihu _ _)

theorem sum_trim (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (s : ℝ × ℝ → ℝ) :
    ∑ e ∈ t.bins l r, s e = ∑ e ∈ (trim τ t l r).bins l r, s e + lowSum τ (change s) t l r := by
  induction t generalizing l r with
  | leaf => simp [lowSum, trim]
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have hb := (trim_prunes τ (node p t u) l r).balanced ht
    by_cases h : r-l ≤ τ
    · simp only [trim, lowSum, h, ite_true]
      rw [sum_bins hη ht hlr]; simp [bins]
    · simp only [trim, h, ite_false] at hb
      simp only [trim, lowSum, h, ite_false]
      rw [bins, bins, Finset.sum_union (bins_disjoint hη ht hlr), Finset.sum_union (bins_disjoint hη hb hlr),
        iht ht.2.1 h1, ihu ht.2.2 h2]
      ring

theorem card_trim (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    ((t.bins l r).card:ℝ) = ((trim τ t l r).bins l r).card + lowSum τ (fun _ _ _ => 1) t l r := by
  have := sum_trim (τ := τ) hη ht hlr fun _ => 1
  have e : change (fun _ => (1:ℝ)) = fun _ _ _ => 1 := by funext a b c; simp [change]
  rw [e] at this
  simpa using this

/-- A trimmed tree has few bins. -/
theorem trim_card (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (hτ : 0 < τ) (h0 : η*τ ≤ r-l) :
    (((trim τ t l r).bins l r).card:ℝ) ≤ (r-l)/(η*τ) := by
  have stop : ((leaf.bins l r).card:ℝ) ≤ (r-l)/(η*τ) := by
    simp only [bins, Finset.card_singleton, Nat.cast_one]
    rwa [one_le_div (by positivity)]
  induction t generalizing l r with
  | leaf => exact stop
  | node p t u iht ihu =>
    unfold trim
    split_ifs with h
    · exact stop
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have hw := sub_pos.2 hlr
    have h' := not_le.1 h
    have k (p : ℝ) (hp : η ≤ p) : η*τ ≤ p*(r-l) :=
      (mul_le_mul_of_nonneg_left h'.le hη.le).trans (mul_le_mul_of_nonneg_right hp hw.le)
    have k1 := k p ht.1.1
    have k2 := k (1-p) ht.1.2
    have s1 : η*τ ≤ l+p*(r-l)-l := by linarith
    have s2 : η*τ ≤ r-(l+p*(r-l)) := by linarith
    have st (l r : ℝ) (h : η*τ ≤ r-l) : ((leaf.bins l r).card:ℝ) ≤ (r-l)/(η*τ) := by
      simp only [bins, Finset.card_singleton, Nat.cast_one]
      rwa [one_le_div (by positivity)]
    have a := iht ht.2.1 h1 s1 (st _ _ s1)
    have b := ihu ht.2.2 h2 s2 (st _ _ s2)
    have c := Finset.card_union_le ((trim τ t l (l+p*(r-l))).bins l (l+p*(r-l)))
      ((trim τ u (l+p*(r-l)) r).bins (l+p*(r-l)) r)
    have c' : (((node p (trim τ t l (l+p*(r-l))) (trim τ u (l+p*(r-l)) r)).bins l r).card:ℝ) ≤
        (((trim τ t l (l+p*(r-l))).bins l (l+p*(r-l))).card + ((trim τ u (l+p*(r-l)) r).bins (l+p*(r-l)) r).card : ℕ) := by
      exact_mod_cast c
    refine c'.trans ?_
    push_cast
    refine (add_le_add a b).trans (le_of_eq ?_)
    rw [← add_div]; congr 1; ring

/-- Compare two sums cut by cut. -/
theorem nodeSum_mono (h : ∀ x p y, Cell t l r (x,y) → Cell t l r (x,x+p*(y-x)) → Cell t l r (x+p*(y-x),y) →
    p ∈ S (x,y) → y-x ≤ r-l → φ x (x+p*(y-x)) y ≤ ψ x (x+p*(y-x)) y) (hS : ∀ e, S e ⊆ Icc η (1-η)) (hη : 0 < η)
    (ht : t.Uses S l r) (hlr : l < r) : nodeSum φ t l r ≤ nodeSum ψ t l r := by
  induction t generalizing l r with
  | leaf => exact le_rfl
  | node p t u iht ihu =>
    have hp := hS _ ht.1
    obtain ⟨h1, h2⟩ := cut_in hη ⟨hp.1, by linarith [hp.2]⟩ hlr
    refine add_le_add (h l p r (cell_root _ _ _) (.inr (.inl (cell_root _ _ _))) (.inr (.inr (cell_root _ _ _)))
      ht.1 le_rfl) (add_le_add (iht ?_ ht.2.1 h1) (ihu ?_ ht.2.2 h2))
    · exact fun x p y a b c d e => h x p y (.inr (.inl a)) (.inr (.inl b)) (.inr (.inl c)) d (by linarith)
    · exact fun x p y a b c d e => h x p y (.inr (.inr a)) (.inr (.inr b)) (.inr (.inr c)) d (by linarith)

theorem lowSum_mono (h : ∀ x p y, Cell t l r (x,y) → Cell t l r (x,x+p*(y-x)) → Cell t l r (x+p*(y-x),y) →
    p ∈ S (x,y) → y-x ≤ τ → φ x (x+p*(y-x)) y ≤ ψ x (x+p*(y-x)) y) (hS : ∀ e, S e ⊆ Icc η (1-η)) (hη : 0 < η)
    (ht : t.Uses S l r) (hlr : l < r) : lowSum τ φ t l r ≤ lowSum τ ψ t l r := by
  induction t generalizing l r with
  | leaf => exact le_rfl
  | node p t u iht ihu =>
    unfold lowSum
    split_ifs with hc
    · exact nodeSum_mono (fun x p y a b c d e => h x p y a b c d (e.trans hc)) hS hη ht hlr
    have hp := hS _ ht.1
    obtain ⟨h1, h2⟩ := cut_in hη ⟨hp.1, by linarith [hp.2]⟩ hlr
    refine add_le_add (iht ?_ ht.2.1 h1) (ihu ?_ ht.2.2 h2)
    · exact fun x p y a b c d e => h x p y (.inr (.inl a)) (.inr (.inl b)) (.inr (.inl c)) d e
    · exact fun x p y a b c d e => h x p y (.inr (.inr a)) (.inr (.inr b)) (.inr (.inr c)) d e

theorem nodeSum_add (a b : ℝ) (t : CutTree) (l r : ℝ) : nodeSum (fun x c y => a*φ x c y + b*ψ x c y) t l r =
    a*nodeSum φ t l r + b*nodeSum ψ t l r := by
  induction t generalizing l r with
  | leaf => simp [nodeSum]
  | node p t u iht ihu => simp only [nodeSum, iht, ihu]; ring

theorem lowSum_add (a b τ : ℝ) (t : CutTree) (l r : ℝ) : lowSum τ (fun x c y => a*φ x c y + b*ψ x c y) t l r =
    a*lowSum τ φ t l r + b*lowSum τ ψ t l r := by
  induction t generalizing l r with
  | leaf => simp [lowSum]
  | node p t u iht ihu =>
    unfold lowSum; split_ifs
    · exact nodeSum_add _ _ _ _ _
    · rw [iht, ihu]; ring

theorem depth_card (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) : depth t < (t.bins l r).card := by
  induction t generalizing l r with
  | leaf => simp [depth, bins]
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have a := iht ht.2.1 h1
    have b := ihu ht.2.2 h2
    rw [bins, Finset.card_union_of_disjoint (bins_disjoint hη ht hlr), depth]
    omega

/-- The width of a bin is at least the width of a leaf below it. -/
theorem wide_root (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (hw : ∀ e ∈ t.bins l r, w ≤ e.2-e.1) :
    w ≤ r-l := by
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (card_pos (t := t) (l := l) (r := r))
  have := (bins_facts hη ht hlr).1 g hg
  linarith [hw g hg]

/-- With one prescribed cut per bin, every tree with wide bins is a pruning of a fully grown tree. -/
theorem prunes_grown {G : CutTree} (hη : 0 < η) (hF : ∀ e, one F e ⊆ Icc η (1-η)) (ht : t.Uses (one F) l r)
    (hw : ∀ e ∈ t.bins l r, w ≤ e.2-e.1) (hG : G.Uses (one F) l r) (hlr : l < r)
    (hG2 : ∀ e ∈ G.bins l r, ∀ p ∈ one F e, ¬ (w ≤ p*(e.2-e.1) ∧ w ≤ (1-p)*(e.2-e.1))) : Prunes t G := by
  induction t generalizing G l r with
  | leaf => exact .stop _
  | node p t u iht ihu =>
    have hp := hF _ ht.1
    have hb := ht.balanced hF
    obtain ⟨h1, h2⟩ := cut_in hη hb.1 hlr
    have w1 := fun e he => hw e (Finset.mem_union_left _ he)
    have w2 := fun e he => hw e (Finset.mem_union_right _ he)
    cases G with
    | leaf =>
      have a := wide_root hη hb.2.1 h1 w1
      have b := wide_root hη hb.2.2 h2 w2
      exact absurd ⟨by simpa using a, by simpa using (show w ≤ (1-p)*(r-l) by linarith)⟩
        (hG2 (l,r) (Finset.mem_singleton_self _) p ht.1)
    | node p' t' u' =>
      have : p' = p := hG.1.trans ht.1.symm
      subst this
      exact .keep _ (iht ht.2.1 w1 hG.2.1 h1 fun e he => hG2 e (Finset.mem_union_left _ he))
        (ihu ht.2.2 w2 hG.2.2 h2 fun e he => hG2 e (Finset.mem_union_right _ he))

/-- **With one prescribed cut per bin the two ways to fit agree.** -/
theorem fits_best {n : ℕ} {s : Score} {price : ℝ} {fit : (Fin n → ℝ) → Bins} (hη : 0 < η)
    (hF : ∀ e, one F e ⊆ Icc η (1-η)) (h : Fits s price w (fun _ => one F) fit) (X : Fin n → ℝ) :
    NearBest s price (fun B => B.card) X (treeMenu (one F) w) (fit X) := by
  cases h with
  | best h => exact h X
  | pruned t ht h =>
    obtain ⟨⟨s, hs, hfit⟩, h2⟩ := h X
    have hb := (ht X).1.balanced hF
    refine ⟨⟨s, hs.uses (ht X).1, fun e he => ?_, hfit⟩, ?_⟩
    · obtain ⟨g, hg, k1, k2⟩ := hs.covers hη hb zero_lt_one e he
      linarith [(ht X).2.1 g hg]
    · rintro _ ⟨u, u1, u2, rfl⟩
      exact h2 _ ⟨u, prunes_grown hη hF u1 u2 (ht X).1 zero_lt_one (ht X).2.2, rfl⟩
end OracleCount.OneFraction
