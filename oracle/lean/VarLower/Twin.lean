module

public import TameBins.RestWindow
public import TameBins.RestSeg
import Mathlib.Tactic

/-!
# Two samples that agree outside of a window

`Twin u w X X'`: the samples have the same observations outside of `[u,w)`, and equally many inside. If
the best histograms of both samples share a knot on each side of the window, then the difference of
the two numbers of bins comes from the problem between these knots (`twin_least`, `twin_greatest`).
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

/-- What is needed between the two shared knots. -/
structure Shared (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (a b : ℝ) : Prop where
  inj : Function.Injective X
  knots : ∀ s, IsBest f D X s → (a, below X a) ∈ s ∧ (b, below X b) ∈ s
  least : ∃ s, IsBest f D X s ∧ (cells n s).length = least f D X
  greatest : ∃ s, IsBest f D X s ∧ (cells n s).length = greatest f D X

/-- **The difference of the least counts**, one inequality. -/
theorem Twin.least_le (h : Twin u w X X') (hf : Density f) (hF : Continuous F)
    (he : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D) (hn : 0 < n) (ha : a < u) (hb : w ≤ b)
    (hab : a < b) (h1 : Shared f D X a b) (h2 : Shared f D X' a b) :
    (least f D X : ℝ) - winLo f n a b (draw n X) ≤
      least f D X' - winLo f n a b (draw n X') + 8 := by
  obtain ⟨s, hs, e⟩ := h1.least
  obtain ⟨s', hs', e'⟩ := h2.least
  obtain ⟨t, ht, hc⟩ := h.exchange ha hb hab hs hs' (h1.knots s hs).1 (h1.knots s hs).2
    (h2.knots s' hs').1 (h2.knots s' hs').2
  have p1 := least_part hF he hI hn h1.inj hf hab hs e (h1.knots s hs).1 (h1.knots s hs).2
  have p2 := least_part hF he hI hn h2.inj hf hab hs' e' (h2.knots s' hs').1 (h2.knots s' hs').2
  have q1 := TameBins.least_le (ht.mem_best hf)
  have q2 := cells_length n t
  have q3 := cells_length n s'
  rw [inside_univ] at q2 q3
  have q4 : (least f D X : ℝ) + inside (Icc a b) s' ≤ least f D X' + inside (Icc a b) s + 2 := by
    exact_mod_cast (by omega :
      least f D X + inside (Icc a b) s' ≤ least f D X' + inside (Icc a b) s + 2)
  linarith [(abs_le.1 p1).2, (abs_le.1 p2).1]

/-- **The difference of the greatest counts**, one inequality. -/
theorem Twin.le_greatest (h : Twin u w X X') (hf : Density f) (hF : Continuous F)
    (he : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D) (hn : 0 < n) (ha : a < u) (hb : w ≤ b)
    (hab : a < b) (h1 : Shared f D X a b) (h2 : Shared f D X' a b) :
    (greatest f D X' : ℝ) - winHi f n a b (draw n X') ≤
      greatest f D X - winHi f n a b (draw n X) + 8 := by
  obtain ⟨s, hs, e⟩ := h1.greatest
  obtain ⟨s', hs', e'⟩ := h2.greatest
  obtain ⟨t, ht, hc⟩ := h.exchange ha hb hab hs hs' (h1.knots s hs).1 (h1.knots s hs).2
    (h2.knots s' hs').1 (h2.knots s' hs').2
  have p1 := greatest_part hF he hI hn h1.inj hf hab hs e (h1.knots s hs).1 (h1.knots s hs).2
  have p2 := greatest_part hF he hI hn h2.inj hf hab hs' e' (h2.knots s' hs').1 (h2.knots s' hs').2
  have q1 := TameBins.le_greatest (ht.mem_best hf)
  have q2 := cells_length n t
  have q3 := cells_length n s'
  rw [inside_univ] at q2 q3
  have q4 : (greatest f D X' : ℝ) + inside (Icc a b) s ≤
      greatest f D X + inside (Icc a b) s' + 2 := by
    exact_mod_cast (by omega :
      greatest f D X' + inside (Icc a b) s ≤ greatest f D X + inside (Icc a b) s' + 2)
  linarith [(abs_le.1 p1).1, (abs_le.1 p2).2]

end VarLower
