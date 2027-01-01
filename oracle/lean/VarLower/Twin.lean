module

public import TameBins.RestWindow
public import TameBins.RestSeg
import Mathlib.Tactic

/-!
# Two samples that agree outside of a window

`Twin u w X X'`: the samples have the same observations outside of `[u,w)`, and equally many inside. If
both samples have nearly extreme best histograms with the same knot on each side of the window, then
the difference of the two numbers of bins comes from the problem between these knots
(`Twin.least_le`, `Twin.le_greatest`).
-/

open MeasureTheory Set Filter
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open TameBins.Gap (IsCore IsBest Cuts knots cells)
open OracleCount (Batch draw)
open OracleCount.CLT (winLo winHi)
open FreeCuts (Knot below upto loss bins)
open FreeCuts.Notch (loss_middle bins_middle)
open Rigid (IsSeg)

variable {n : ℕ} {X X' : Fin n → ℝ} {f F : ℝ → ℝ} {D : Set ℝ} {s s' : List Knot}
  {a b lo hi u w p₀ q₀ τ : ℝ}

/-- The two samples differ in the window `[u,w)` only. -/
def Twin (u w : ℝ) (X X' : Fin n → ℝ) : Prop :=
  ∀ i, X i = X' i ∨ X i ∈ Ico u w ∧ X' i ∈ Ico u w

theorem Twin.symm (h : Twin u w X X') : Twin u w X' X :=
  fun i => (h i).imp Eq.symm And.symm

theorem Twin.counts (h : Twin u w X X') {t : ℝ} (ht : t < u ∨ w ≤ t) :
    below X t = below X' t ∧ upto X t = upto X' t := by
  constructor <;>
  · simp only [below, upto]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h i with e | ⟨h1, h2⟩
    · rw [e]
    · rcases ht with ht | ht
      · constructor <;> intro h3 <;> linarith [h1.1, h2.1]
      · constructor <;> intro h3 <;> linarith [h1.2, h2.2]

/-- Cuts away from the window are cuts for both samples. -/
theorem Twin.cuts (h : Twin u w X X') (ht : ∀ t ∈ Icc lo hi, t < u ∨ w ≤ t)
    (hc : Cuts f D X lo hi p₀ q₀ τ) : Cuts f D X' lo hi p₀ q₀ τ := by
  refine ⟨hc.1, fun a b h1 h2 h3 h4 s hs => ?_⟩
  have hτ := hc.1
  have mem {t : ℝ} (k1 : a ≤ t) (k2 : t ≤ b) := h.counts (ht t ⟨h1.trans k1, k2.trans h4⟩)
  rw [← (mem (by linarith [hτ.1]) (by linarith [hτ.2]) : below X τ = below X' τ ∧ _).1]
  have hab : a ≤ b := by linarith [hτ.1, hτ.2]
  have conv {Y Y' : Fin n → ℝ} (hY : ∀ t ∈ Icc a b, below Y t = below Y' t ∧ upto Y t = upto Y' t)
      {s : List Knot} (hs : IsSeg (knots D Y) (a, below Y a) (b, below Y b) s) :
      IsSeg (knots D Y') (a, below Y' a) (b, below Y' b) s := by
    rw [← (hY a ⟨le_rfl, hab⟩).1, ← (hY b ⟨hab, le_rfl⟩).1]
    refine ⟨hs.chain, hs.first, hs.last, fun z hz => ⟨(hs.mem z hz).1, ?_⟩⟩
    have h5 := (hs.mem z hz).2
    have h6 := hY z.1 (seg_places hs z hz)
    show below Y' z.1 ≤ z.2 ∧ z.2 ≤ upto Y' z.1
    rw [← h6.1, ← h6.2]; exact h5
  have e (t) (ht : t ∈ Icc a b) := mem ht.1 ht.2
  refine hc.2 a b h1 h2 h3 h4 s ⟨conv (fun t ht => ⟨(e t ht).1.symm, (e t ht).2.symm⟩) hs.1,
    fun s' hs' => hs.2 s' (conv e hs')⟩

/-- **The middle part can be exchanged.** `m` is the middle part for `X`, and `m'` that for `X'`. -/
theorem Twin.exchange (h : Twin u w X X') (ha : a < u) (hb : w ≤ b) (hab : a < b)
    (hs : IsBest f D X s) (hs' : IsBest f D X' s')
    (k1 : (a, below X a) ∈ s) (k2 : (b, below X b) ∈ s)
    (k3 : (a, below X' a) ∈ s') (k4 : (b, below X' b) ∈ s') :
    ∃ t, IsBest f D X t ∧
      bins t + inside (Icc a b) s' = bins s' + inside (Icc a b) s := by
  have ea := (h.counts (.inl ha)).1
  have eb := (h.counts (.inr hb)).1
  rw [← ea] at k3
  rw [← eb] at k4
  obtain ⟨x, m, y, rfl⟩ := Gap.exists_split hs.1.chain k1 k2 hab
  obtain ⟨x', m', y', rfl⟩ := Gap.exists_split hs'.1.chain k3 k4 hab
  have pl := Gap.places hs.1.chain
  have pl' := Gap.places hs'.1.chain
  simp only at pl pl'
  have hc := hs.1.count
  have hc' := hs'.1.count
  -- the counts outside of the window agree
  have out {z : Knot} (hz : z.1 ≤ a ∨ b ≤ z.1) :
      below X z.1 = below X' z.1 ∧ upto X z.1 = upto X' z.1 :=
    h.counts (hz.imp (·.trans_lt ha) hb.trans)
  have g1 : IsCore D X (x' ++ (a, below X a) :: (m ++ (b, below X b) :: y')) := by
    refine hs'.1.replace (Gap.middle_steps hs.1.chain) (fun z hz => hs.1.place z (by simp [hz])) ?_
    intro z hz
    by_cases hm : z ∈ m
    · exact hc z (by simp [hm])
    · have h1 : z.1 ≤ a ∨ b ≤ z.1 := by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz | rfl | hz
        · exact .inl (pl'.2.1 z hz).le
        · exact .inl le_rfl
        · exact absurd hz hm
        · exact .inr le_rfl
        · exact .inr (pl'.2.2.2 z hz).le
      rw [(out h1).1, (out h1).2]
      refine hc' z ?_
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  have g2 : IsCore D X' (x ++ (a, below X a) :: (m' ++ (b, below X b) :: y)) := by
    refine hs.1.replace (Gap.middle_steps hs'.1.chain) (fun z hz => hs'.1.place z (by simp [hz])) ?_
    intro z hz
    by_cases hm : z ∈ m'
    · exact hc' z (by simp [hm])
    · have h1 : z.1 ≤ a ∨ b ≤ z.1 := by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz | rfl | hz
        · exact .inl (pl.2.1 z hz).le
        · exact .inl le_rfl
        · exact absurd hz hm
        · exact .inr le_rfl
        · exact .inr (pl.2.2.2 z hz).le
      rw [← (out h1).1, ← (out h1).2]
      refine hc z ?_
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  have l1 := hs.2 _ g1
  have l2 := hs'.2 _ g2
  rw [loss_middle, loss_middle] at l1 l2
  refine ⟨_, ⟨g1, fun t ht => le_trans ?_ (hs.2 t ht)⟩, ?_⟩
  · rw [loss_middle, loss_middle]; linarith
  · have i1 := inside_part hs.1.chain
    have i2 := inside_part hs'.1.chain
    simp only at i1 i2
    rw [i1, i2, bins_middle, bins_middle]; omega

/-- What is needed between two knots: a best histogram with these two knots has nearly the least
number of bins, and another one nearly the greatest number. Other best histograms may miss the
knots. -/
structure Shared (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (a b E : ℝ) : Prop where
  inj : Function.Injective X
  least : ∃ s, IsBest f D X s ∧ (a, below X a) ∈ s ∧ (b, below X b) ∈ s ∧
    (bins s : ℝ) ≤ least f D X + E
  greatest : ∃ s, IsBest f D X s ∧ (a, below X a) ∈ s ∧ (b, below X b) ∈ s ∧
    (greatest f D X : ℝ) ≤ bins s + E

/-- The number of bins between two knots, if the histogram has nearly the least number. -/
theorem least_near (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hf : Density f) (hab : a < b) (hs : IsBest f D X s)
    (ha : (a, below X a) ∈ s) (hb : (b, below X b) ∈ s) {E : ℝ}
    (hE : (bins s : ℝ) ≤ least f D X + E) :
    winLo f n a b (draw n X) ≤ inside (Icc a b) s ∧
      (inside (Icc a b) s : ℝ) ≤ winLo f n a b (draw n X) + E + 2 := by
  obtain ⟨h1, h2⟩ := part_near hF h hI hn hX hab hs ha hb
  refine ⟨Nat.cast_le.2 (Nat.sInf_le h1), ?_⟩
  obtain ⟨s', h3, h4⟩ := h2 _ (Nat.sInf_mem ⟨_, h1⟩)
  have h5 := (TameBins.least_le (h3.mem_best hf)).trans (cells_length n s').2
  rw [inside_univ] at h4 h5
  rw [inside_univ] at h4
  have h5' : (least f D X : ℝ) ≤ bins s' + 2 := by exact_mod_cast h5
  have h4' : (bins s' : ℝ) + inside (Icc a b) s = bins s + winLo f n a b (draw n X) := by
    unfold winLo; exact_mod_cast h4
  linarith

/-- The same for nearly the greatest number. -/
theorem greatest_near (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hf : Density f) (hab : a < b) (hs : IsBest f D X s)
    (ha : (a, below X a) ∈ s) (hb : (b, below X b) ∈ s) {E : ℝ}
    (hE : (greatest f D X : ℝ) ≤ bins s + E) :
    (inside (Icc a b) s : ℝ) ≤ winHi f n a b (draw n X) ∧
      winHi f n a b (draw n X) ≤ inside (Icc a b) s + E := by
  obtain ⟨h1, h2⟩ := part_near hF h hI hn hX hab hs ha hb
  have hbd : BddAbove (OracleCount.CLT.winCounts f n a b (draw n X)) := by
    rw [TameBins.winCounts_congr (g := F) (.of_forall fun x hx => h x (Ioo_subset_Icc_self hx))]
    exact OracleCount.CLT.winCounts_bdd hF hn hab _
  refine ⟨Nat.cast_le.2 (le_csSup hbd h1), ?_⟩
  obtain ⟨s', h3, h4⟩ := h2 _ (Nat.sSup_mem ⟨_, h1⟩ hbd)
  have h5 := (cells_length n s').1.trans (TameBins.le_greatest (h3.mem_best hf))
  rw [inside_univ] at h4 h5
  rw [inside_univ] at h4
  have h5' : (bins s' : ℝ) ≤ greatest f D X := by exact_mod_cast h5
  have h4' : (bins s' : ℝ) + inside (Icc a b) s = bins s + winHi f n a b (draw n X) := by
    unfold winHi; exact_mod_cast h4
  linarith

/-- **The difference of the least counts**, one inequality. -/
theorem Twin.least_le (h : Twin u w X X') (hf : Density f) (hF : Continuous F)
    (he : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D) (hn : 0 < n) (ha : a < u) (hb : w ≤ b)
    (hab : a < b) {E : ℝ} (h1 : Shared f D X a b E) (h2 : Shared f D X' a b E) :
    (least f D X : ℝ) - winLo f n a b (draw n X) ≤
      least f D X' - winLo f n a b (draw n X') + (2 * E + 4) := by
  obtain ⟨s, hs, k1, k2, e⟩ := h1.least
  obtain ⟨s', hs', k1', k2', e'⟩ := h2.least
  obtain ⟨t, ht, hc⟩ := h.exchange ha hb hab hs hs' k1 k2 k1' k2'
  have p1 := (least_near hF he hI hn h1.inj hf hab hs k1 k2 e).2
  have p2 := (least_near hF he hI hn h2.inj hf hab hs' k1' k2' e').1
  have q1 := (TameBins.least_le (ht.mem_best hf)).trans (cells_length n t).2
  rw [inside_univ] at q1
  have q1' : (least f D X : ℝ) ≤ bins t + 2 := by exact_mod_cast q1
  have hc' : (bins t : ℝ) + inside (Icc a b) s' = bins s' + inside (Icc a b) s := by exact_mod_cast hc
  linarith

/-- **The difference of the greatest counts**, one inequality. -/
theorem Twin.le_greatest (h : Twin u w X X') (hf : Density f) (hF : Continuous F)
    (he : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D) (hn : 0 < n) (ha : a < u) (hb : w ≤ b)
    (hab : a < b) {E : ℝ} (h1 : Shared f D X a b E) (h2 : Shared f D X' a b E) :
    (greatest f D X' : ℝ) - winHi f n a b (draw n X') ≤
      greatest f D X - winHi f n a b (draw n X) + (2 * E + 4) := by
  obtain ⟨s, hs, k1, k2, e⟩ := h1.greatest
  obtain ⟨s', hs', k1', k2', e'⟩ := h2.greatest
  obtain ⟨t, ht, hc⟩ := h.exchange ha hb hab hs hs' k1 k2 k1' k2'
  have p1 := (greatest_near hF he hI hn h1.inj hf hab hs k1 k2 e).2
  have p2 := (greatest_near hF he hI hn h2.inj hf hab hs' k1' k2' e').1
  have q1 := (cells_length n t).1.trans (TameBins.le_greatest (ht.mem_best hf))
  rw [inside_univ] at q1
  have q1' : (bins t : ℝ) ≤ greatest f D X := by exact_mod_cast q1
  have hc' : (bins t : ℝ) + inside (Icc a b) s' = bins s' + inside (Icc a b) s := by exact_mod_cast hc
  linarith

end VarLower
