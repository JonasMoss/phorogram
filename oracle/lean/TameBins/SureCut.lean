module

public import TameBins.SureSwap
public import TameBins.EdgeErrorList
import Mathlib.Tactic

/-!
# Common knots and exchange in a block

`Cut`: there is a knot in `(lo,hi)` that all best histograms and all best parts on `[a,b]` can take,
and only the knots in `(lo,hi)` change. `Cut.swap`: if a block has such a knot near each end, then the
middle parts can be exchanged, and the error is at most twice the number of observations near the ends.
No envelope is needed. `Cut.flip`: the reflection.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss bins)
open Rest (inside steps_iff)
open OracleCount (draw countIn)
open Edge.Move (fk fD)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s t r : List Knot}
  {a b c d lo hi lo₁ hi₁ lo₂ hi₂ N₁ N₂ : ℝ} {g : ℕ → ℝ}

/-- `t` is a best part on the block `[a,b]`. -/
abbrev PartBest (f : ℝ → ℝ) (D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b : ℝ) (t : List Knot) : Prop :=
  Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) t

/-- All best histograms and all best parts on `[a,b]` can take the same knot in `(lo,hi)`, and only
knots in `(lo,hi)` change. -/
def Cut (f : ℝ → ℝ) (D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b lo hi : ℝ) : Prop :=
  ∃ z : Knot, z.1 ∈ Ioo lo hi ∧
    (∀ s, Gap.IsBest f D X s → ∃ s', Gap.IsBest f D X s' ∧ z ∈ s' ∧
      ∀ w : Knot, w.1 ∉ Ioo lo hi → (w ∈ s' ↔ w ∈ s)) ∧
    ∀ t, PartBest f D X a b t → ∃ t', PartBest f D X a b t' ∧ z ∈ t' ∧
      ∀ w : Knot, w.1 ∉ Ioo lo hi → (w ∈ t' ↔ w ∈ t)

/-! ### The bins of a part of a list -/

theorem tot_two (hg : ∀ k, |g k| ≤ 1) (M : List Knot) : ∀ L : List Knot,
    |tot g (contents (L ++ M)) - tot g (contents L) - tot g (contents M)| ≤ 1
  | [] => by simp [contents, tot]
  | [x] => by
    cases M with
    | nil => simp [contents, tot]
    | cons y M =>
      have := hg (y.2 - x.2)
      by_cases h : x.2 < y.2 <;> simp [contents, tot, h, this]
  | p :: q :: L => by
    have := tot_two hg M (q :: L)
    by_cases h : p.2 < q.2
    · simp only [List.cons_append, contents, h, ite_true, tot, List.map_cons, List.sum_cons] at this ⊢
      rwa [show g (q.2 - p.2) + (List.map g (contents (q :: (L ++ M)))).sum -
        (g (q.2 - p.2) + (List.map g (contents (q :: L))).sum) - (List.map g (contents M)).sum =
        (List.map g (contents (q :: (L ++ M)))).sum - (List.map g (contents (q :: L))).sum -
          (List.map g (contents M)).sum by ring]
    · simpa only [List.cons_append, contents, h, ite_false] using this

/-- The parts of a list in three sets that follow each other. -/
theorem filter_three (h : Steps r) {A B C E : Set ℝ} (hE : ∀ x, x ∈ E ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (h1 : ∀ x ∈ A, ∀ y ∈ B, x < y) (h2 : ∀ x ∈ A, ∀ y ∈ C, x < y) (h3 : ∀ x ∈ B, ∀ y ∈ C, x < y) :
    ∃ a b c, cont A r = contents a ∧ cont B r = contents b ∧ cont C r = contents c ∧
      cont E r = contents (a ++ (b ++ c)) := by
  classical
  refine ⟨r.filter (fun p => p.1 ∈ A), r.filter (fun p => p.1 ∈ B), r.filter fun p => p.1 ∈ C,
    rfl, rfl, rfl, ?_⟩
  rw [cont]
  congr 1
  have hp := steps_iff.1 h
  have nd {l : List Knot} (h : l.Pairwise fun a b => a.1 < b.1 ∧ a.2 ≤ b.2) : l.Nodup :=
    h.imp fun h1 e => (e ▸ h1.1).false
  have k1 := hp.filter fun p => p.1 ∈ E
  have mono {x y : Knot} (hx : x ∈ r) (hy : y ∈ r) (hxy : x.1 < y.1) : x.1 < y.1 ∧ x.2 ≤ y.2 := by
    refine ⟨hxy, ?_⟩
    obtain ⟨u, m, v, rfl⟩ := Gap.exists_split h hx hy hxy
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1 y (by simp) |>.2
  have k2 : (r.filter (fun p => p.1 ∈ A) ++ (r.filter (fun p => p.1 ∈ B) ++
      r.filter fun p => p.1 ∈ C)).Pairwise fun a b => a.1 < b.1 ∧ a.2 ≤ b.2 := by
    refine List.pairwise_append.2 ⟨hp.filter _, List.pairwise_append.2 ⟨hp.filter _, hp.filter _,
      fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      exact mono hx.1 hy.1 (h3 _ hx.2 _ hy.2)
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hx hy
      rcases hy with hy | hy
      exacts [mono hx.1 hy.1 (h1 _ hx.2 _ hy.2), mono hx.1 hy.1 (h2 _ hx.2 _ hy.2)]
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1.1 h2.1.asymm) k1 k2
    ((List.perm_ext_iff_of_nodup (nd k1) (nd k2)).2 fun z => ?_)
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ← and_or_left, hE]

/-- **The bins outside of `[c,d]`** are few if there are few observations. -/
theorem tot_inner (hg : ∀ k, |g k| ≤ 1) (h : Steps r) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (h1 : (inside (Icc a c) r : ℝ) ≤ N₁) (h2 : (inside (Icc d b) r : ℝ) ≤ N₂) :
    |tot g (cont (Icc a b) r) - tot g (cont (Icc c d) r)| ≤ N₁ + N₂ + 2 := by
  have hE (x : ℝ) : x ∈ Icc a b ↔ x ∈ Ico a c ∨ x ∈ Icc c d ∨ x ∈ Ioc d b := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases lt_or_ge x c with h3 | h3
      · exact .inl ⟨h.1, h3⟩
      · rcases le_or_gt x d with h4 | h4
        exacts [.inr (.inl ⟨h3, h4⟩), .inr (.inr ⟨h4, h.2⟩)]
    · rcases h with h | h | h <;> constructor <;> linarith [h.1, h.2]
  obtain ⟨u, m, v, e1, e2, e3, e4⟩ := filter_three (A := Ico a c) (B := Icc c d) (C := Ioc d b)
    (E := Icc a b) h hE (fun x hx y hy => hx.2.trans_le hy.1)
    (fun x hx y hy => hx.2.trans_le (hcd.trans hy.1.le)) fun x hx y hy => hx.2.trans_lt hy.1
  have l1 : |tot g (cont (Ico a c) r)| ≤ N₁ := by
    refine (tot_le hg _).trans (le_trans ?_ h1)
    rw [cont_length ordConnected_Ico h]
    exact_mod_cast Rest.inside_mono Ico_subset_Icc_self r
  have l2 : |tot g (cont (Ioc d b) r)| ≤ N₂ := by
    refine (tot_le hg _).trans (le_trans ?_ h2)
    rw [cont_length ordConnected_Ioc h]
    exact_mod_cast Rest.inside_mono Ioc_subset_Icc_self r
  have k1 := tot_two hg (m ++ v) u
  have k2 := tot_two hg v m
  rw [e1] at l1
  rw [e3] at l2
  rw [e4, e2]
  rw [abs_le] at *
  constructor <;> linarith

/-! ### Exchange -/

theorem best_part_inside (ht : PartBest f D X a b t) {A : Set ℝ} (hA : A.OrdConnected) :
    inside A t ≤ countIn A (draw n X) :=
  Edge.Err.inside_obs (Edge.Parts.isSeg_iff rfl |>.1 ht.1) hA

/-- **Exchange in a block with a common knot near each end.** -/
theorem Cut.swap (hg : ∀ k, |g k| ≤ 1) (hf : Density f) (hn : 0 < n) (h₁ : Cut f D X a b lo₁ hi₁)
    (h₂ : Cut f D X a b lo₂ hi₂) (k1 : a ≤ lo₁) (k2 : hi₁ ≤ lo₂) (k3 : hi₂ ≤ b)
    (n1 : (countIn (Icc a hi₁) (draw n X) : ℝ) ≤ N₁) (n2 : (countIn (Icc lo₂ b) (draw n X) : ℝ) ≤ N₂) :
    Swap f D g X a b (2 * (N₁ + N₂ + 2)) := by
  intro s t hs ht
  obtain ⟨z₁, ⟨p1, p2⟩, A₁, B₁⟩ := h₁
  obtain ⟨z₂, ⟨p3, p4⟩, A₂, B₂⟩ := h₂
  obtain ⟨s₁, hs₁, m1, o1⟩ := A₁ s hs
  obtain ⟨s₂, hs₂, m2, o2⟩ := A₂ s₁ hs₁
  obtain ⟨t₁, ht₁, m3, o3⟩ := B₁ t ht
  obtain ⟨t₂, ht₂, m4, o4⟩ := B₂ t₁ ht₁
  have hz : z₁.1 < z₂.1 := by linarith
  have hz₁ : z₁.1 ∉ Ioo lo₂ hi₂ := fun h => by linarith [h.1]
  have os (w : Knot) (h1 : w.1 ∉ Ioo lo₁ hi₁) (h2 : w.1 ∉ Ioo lo₂ hi₂) : w ∈ s₂ ↔ w ∈ s :=
    (o2 w h2).trans (o1 w h1)
  have ot (w : Knot) (h1 : w.1 ∉ Ioo lo₁ hi₁) (h2 : w.1 ∉ Ioo lo₂ hi₂) : w ∈ t₂ ↔ w ∈ t :=
    (o4 w h2).trans (o3 w h1)
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs₂.1.chain ((o2 z₁ hz₁).2 m1) m2 hz
  obtain ⟨u', m', v', rfl⟩ := Gap.exists_split ht₂.1.chain ((o4 z₁ hz₁).2 m3) m4 hz
  have ht' := seg_swap ht₂ (Gap.isBest_part hs₂)
  obtain ⟨w, e, hs'⟩ := Rest.replace_part hs₂ (best_middle ht₂)
  obtain rfl : m' = w := by simpa using e
  -- the common middle part
  have mid {u m v u' v' : List Knot} (h1 : Steps (u ++ z₁ :: (m ++ z₂ :: v)))
      (h2 : Steps (u' ++ z₁ :: (m ++ z₂ :: v'))) : cont (Icc hi₁ lo₂) (u ++ z₁ :: (m ++ z₂ :: v)) =
        cont (Icc hi₁ lo₂) (u' ++ z₁ :: (m ++ z₂ :: v')) := by
    have key {u m v : List Knot} (h : Steps (u ++ z₁ :: (m ++ z₂ :: v))) (w : Knot)
        (hw : w.1 ∈ Icc hi₁ lo₂) : w ∈ u ++ z₁ :: (m ++ z₂ :: v) ↔ w ∈ m := by
      obtain ⟨-, q1, -, q2⟩ := Gap.places h
      have c1 : w ∉ u := fun h => by linarith [q1 w h, hw.1]
      have c2 : w ∉ v := fun h => by linarith [q2 w h, hw.2]
      have c3 : w ≠ z₁ := fun h => by rw [h] at hw; linarith [hw.1]
      have c4 : w ≠ z₂ := fun h => by rw [h] at hw; linarith [hw.2]
      simp only [List.mem_append, List.mem_cons, c1, c2, c3, c4, false_or, or_false]
    exact cont_congr h1 h2 fun w hw => (key h1 w hw).trans (key h2 w hw).symm
  have out (w : ℝ) (hw : w ∈ Icc hi₁ lo₂) : w ∉ Ioo lo₁ hi₁ ∧ w ∉ Ioo lo₂ hi₂ :=
    ⟨fun h => by linarith [h.2, hw.1], fun h => by linarith [h.1, hw.2]⟩
  have es := cont_congr (I := Icc hi₁ lo₂) hs₂.1.chain hs.1.chain fun w hw =>
    os w (out _ hw).1 (out _ hw).2
  have et := cont_congr (I := Icc hi₁ lo₂) ht₂.1.chain ht.1.chain fun w hw =>
    ot w (out _ hw).1 (out _ hw).2
  have hac : a ≤ hi₁ := by linarith
  have hdb : lo₂ ≤ b := by linarith
  have Is {s : List Knot} (hs : Gap.IsBest f D X s) :
      |tot g (cont (Icc a b) s) - tot g (cont (Icc hi₁ lo₂) s)| ≤ N₁ + N₂ + 2 := by
    obtain ⟨p, q, ho, -⟩ := Edge.Err.core_opt hf hn hs
    exact tot_inner hg hs.1.chain hac k2 hdb
      ((Nat.cast_le.2 (Edge.Err.inside_obs ho.1 ordConnected_Icc)).trans n1)
      ((Nat.cast_le.2 (Edge.Err.inside_obs ho.1 ordConnected_Icc)).trans n2)
  have It {t : List Knot} (ht : PartBest f D X a b t) :
      |tot g (contents t) - tot g (cont (Icc hi₁ lo₂) t)| ≤ N₁ + N₂ + 2 := by
    rw [← cont_all fun z hz => Rest.seg_places ht.1 z hz]
    exact tot_inner hg ht.1.chain hac k2 hdb
      ((Nat.cast_le.2 (best_part_inside ht ordConnected_Icc)).trans n1)
      ((Nat.cast_le.2 (best_part_inside ht ordConnected_Icc)).trans n2)
  refine ⟨⟨_, ht', ?_⟩, _, hs', fun w hw => ?_, ?_⟩
  · have h1 := Is hs
    have h2 := It ht'
    rw [← es, mid hs₂.1.chain ht'.1.chain] at h1
    rw [abs_le] at *
    constructor <;> linarith
  · have w1 : w.1 ∉ Ioo lo₁ hi₁ := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
    have w2 : w.1 ∉ Ioo lo₂ hi₂ := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [← os w w1 w2]
    have c1 : w ∉ m := fun h => hw ⟨by linarith [((Gap.places hs₂.1.chain).2.2.1 w h).1],
      by linarith [((Gap.places hs₂.1.chain).2.2.1 w h).2]⟩
    have c2 : w ∉ m' := fun h => hw ⟨by linarith [((Gap.places ht₂.1.chain).2.2.1 w h).1],
      by linarith [((Gap.places ht₂.1.chain).2.2.1 w h).2]⟩
    simp only [List.mem_append, List.mem_cons, c1, c2]
  · have h1 := Is hs'
    have h2 := It ht
    rw [← et, ← mid hs'.1.chain ht₂.1.chain] at h2
    rw [abs_le] at *
    constructor <;> linarith

/-! ### Reflection -/

theorem part_flip (ha : ∀ k, X k ≠ a) (hb : ∀ k, X k ≠ b) (h : PartBest f D X a b t) (c : ℝ) :
    PartBest (fun t => f (c - t)) (fD c D) (fun i => c - X i) (c - b) (c - a) (Edge.Move.flip c n t) := by
  have eq {x : ℝ} (hx : ∀ k, X k ≠ x) : below (fun i => c - X i) (c - x) = n - below X x := by
    rw [Edge.Move.below_flip]
    congr 1
    unfold upto below
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne h (hx i), le_of_lt⟩
  have eq' {x : ℝ} (hx : ∀ k, X k ≠ x) :
      ((c - x, below (fun i => c - X i) (c - x)) : Knot) = fk c n (x, below X x) := by
    rw [eq hx]; rfl
  have le {t : List Knot} (h : ∀ z ∈ t, z ∈ Gap.knots D X) : ∀ z ∈ t, z.2 ≤ n := fun z hz =>
    (h z hz).2.2.trans (FreeCuts.upto_le X _)
  have seg {f : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {p q : Knot} {t : List Knot} (h : Rigid.IsSeg (Gap.knots D X) p q t) :
      Rigid.IsSeg (Gap.knots (fD c D) fun i => c - X i) (fk c n q) (fk c n p) (Edge.Move.flip c n t) := by
    refine ⟨steps_iff.2 ?_, ?_, ?_, fun w hw => ?_⟩
    · rw [Edge.Move.flip, List.pairwise_reverse, List.pairwise_map]
      exact (steps_iff.1 h.chain).imp fun h => ⟨sub_lt_sub_left h.1 c, Nat.sub_le_sub_left h.2 n⟩
    · rw [Edge.Move.flip, List.head?_reverse, List.getLast?_map, h.last]; rfl
    · rw [Edge.Move.flip, List.getLast?_reverse, List.head?_map, h.first]; rfl
    · obtain ⟨z, hz, rfl⟩ := Edge.Move.mem_flip.1 hw
      exact Edge.Move.fk_mem (h.mem z hz)
  have inv {z : Knot} (hz : z.2 ≤ n) : fk c n (fk c n z) = z := by
    simp only [fk]; exact Prod.ext (by simp) (by simp only; omega)
  rw [PartBest, eq' ha, eq' hb]
  refine ⟨seg (f := f) h.1, fun s' hs' => ?_⟩
  have h1 := seg (f := f) hs'
  have ha' : below X a ≤ n := (FreeCuts.below_le_upto X a).trans (FreeCuts.upto_le X a)
  have hb' : below X b ≤ n := (FreeCuts.below_le_upto X b).trans (FreeCuts.upto_le X b)
  rw [inv ha', inv hb'] at h1
  simp only [fD, mem_ofPred_eq, sub_sub_cancel, Set.ofPred_mem_eq] at h1
  have h2 := h.2 _ h1
  have h3 := Edge.Move.loss_flip (f := fun t => f (c - t)) (a := c) (n := n) (s := s') fun z hz =>
    (hs'.mem z hz).2.2.trans (FreeCuts.upto_le _ _)
  simp only [sub_sub_cancel] at h3
  rw [h3] at h2
  rwa [Edge.Move.loss_flip (le h.1.mem)]

/-- **Reflection.** -/
theorem Cut.flip (c : ℝ) (ha : ∀ k, X k ≠ a) (hb : ∀ k, X k ≠ b)
    (h : Cut (fun t => f (c - t)) (fD c D) (fun i => c - X i) (c - b) (c - a) (c - hi) (c - lo)) :
    Cut f D X a b lo hi := by
  obtain ⟨z, hz, A, B⟩ := h
  have inv {z : Knot} (hz : z.2 ≤ n) : fk c n (fk c n z) = z := by
    simp only [fk]; exact Prod.ext (by simp) (by simp only; omega)
  -- the knots of the reflected lists
  have key {s s' : List Knot} (hs : ∀ z ∈ s, z.2 ≤ n) (hs' : ∀ z ∈ s', z.2 ≤ n)
      (h : ∀ w : Knot, w.1 ∉ Ioo (c - hi) (c - lo) → (w ∈ s' ↔ w ∈ Edge.Move.flip c n s)) (w : Knot)
      (hw : w.1 ∉ Ioo lo hi) : w ∈ Edge.Move.flip c n s' ↔ w ∈ s := by
    have h1 : (fk c n w).1 ∉ Ioo (c - hi) (c - lo) := fun h =>
      hw ⟨by simp only [fk] at h; linarith [h.2], by simp only [fk] at h; linarith [h.1]⟩
    constructor
    · intro hm
      obtain ⟨y, hy, rfl⟩ := Edge.Move.mem_flip.1 hm
      rw [inv (hs' y hy)] at h1
      obtain ⟨x, hx, rfl⟩ := Edge.Move.mem_flip.1 ((h y h1).1 hy)
      rwa [inv (hs x hx)]
    · intro hm
      refine Edge.Move.mem_flip.2 ⟨_, (h _ h1).2 (Edge.Move.mem_flip.2 ⟨w, hm, rfl⟩), inv (hs w hm)⟩
  refine ⟨fk c n z, ⟨by simp only [fk]; linarith [hz.2], by simp only [fk]; linarith [hz.1]⟩,
    fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨s', h1, h2, h3⟩ := A _ (Edge.Move.best_flip hs)
    have h4 := Edge.Move.best_flip (a := c) h1
    simp only [fD, mem_ofPred_eq, sub_sub_cancel, Set.ofPred_mem_eq] at h4
    exact ⟨_, h4, Edge.Move.mem_flip.2 ⟨z, h2, rfl⟩, key (fun z hz => Edge.Move.core_le hs.1 hz)
      (fun z hz => Edge.Move.core_le h1.1 hz) h3⟩
  · obtain ⟨t', h1, h2, h3⟩ := B _ (part_flip ha hb ht c)
    have h4 := part_flip (fun k h => hb k (by linarith)) (fun k h => ha k (by linarith)) h1 c
    simp only [fD, mem_ofPred_eq, sub_sub_cancel, Set.ofPred_mem_eq] at h4
    exact ⟨_, h4, Edge.Move.mem_flip.2 ⟨z, h2, rfl⟩, key
      (fun z hz => (ht.1.mem z hz).2.2.trans (FreeCuts.upto_le _ _))
      (fun z hz => (h1.1.mem z hz).2.2.trans (FreeCuts.upto_le _ _)) h3⟩

end TameBins.Sure
