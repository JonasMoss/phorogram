module

public import TameBins.GapLastAgreeNull
import Mathlib.Tactic

/-!
# The type of a part of a best histogram

Take the part of a best histogram between two observations of the zone, with occupied bins. Cut it at
the knots at observations (`HasType`). A knot that is not at an observation has no force
(`force_zero`), so each piece has the least loss for its contents, and the loss of the part is `val` of
its type (`HasType.loss_eq`). For a sample outside the null sets of `GapLastAgreeNull` (`Good`) two best
parts between the same knots are equal (`HasType.agree`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Types
open FreeCuts (Knot below upto loss)
open Rigid (IsSeg)
open Gap (knots)

variable {n : ℕ} {f : ℝ → ℝ} {D Z : Set ℝ} {L : List ℕ → ℝ → ℝ → ℝ} {X : Fin n → ℝ} {i o : Fin n}
  {A : Set Knot} {p q q' r z : Knot} {u v w s : List Knot} {c : List ℕ}
  {t t' : List (List ℕ × Fin n)} {k : ℕ}

/-! ### Cutting a part at a knot -/

theorem seg_iff : IsSeg A p q (u ++ r :: w) ↔ IsSeg A p r (u ++ [r]) ∧ IsSeg A r q (r :: w) := by
  have h1 : (u ++ r :: w).head? = (u ++ [r]).head? := by cases u <;> simp
  have h2 : (u ++ r :: w).getLast? = (r :: w).getLast? :=
    List.getLast?_append_of_ne_nil _ (by simp)
  constructor
  · intro h
    have hc := List.isChain_split.1 h.chain
    refine ⟨⟨hc.1, h1 ▸ h.first, by simp, fun x hx => h.mem x ?_⟩, ⟨hc.2, rfl, h2 ▸ h.last,
      fun x hx => h.mem x (List.mem_append_right _ hx)⟩⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  · rintro ⟨a, b⟩
    refine ⟨List.isChain_split.2 ⟨a.chain, b.chain⟩, h1 ▸ a.first, h2 ▸ b.last, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [a.mem x (by simp [hx]), b.mem x hx]

theorem best_cut (h : Rigid.IsBest f n A p q (u ++ r :: w)) :
    Rigid.IsBest f n A p r (u ++ [r]) ∧ Rigid.IsBest f n A r q (r :: w) := by
  obtain ⟨a, b⟩ := seg_iff.1 h.1
  refine ⟨⟨a, fun s hs => ?_⟩, ⟨b, fun s hs => ?_⟩⟩
  · obtain ⟨u', rfl⟩ := List.getLast?_eq_some_iff.1 hs.last
    have := h.2 _ (seg_iff.2 ⟨hs, b⟩)
    rw [FreeCuts.loss_append u r w, FreeCuts.loss_append u' r w] at this
    linarith
  · obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.1 hs.first
    have := h.2 _ (seg_iff.2 ⟨a, hs⟩)
    rw [FreeCuts.loss_append u r w, FreeCuts.loss_append u r w'] at this
    linarith

/-! ### No force away from the observations -/

theorem count_near {x : ℝ} (hx : x ∉ range X) :
    ∀ᶠ t in 𝓝 x, below X t = below X x ∧ upto X t = upto X x := by
  have h : ∀ᶠ t in 𝓝 x, ∀ j, (X j < t ↔ X j < x) ∧ (X j ≤ t ↔ X j ≤ x) := by
    refine eventually_all.2 fun j => ?_
    rcases lt_or_gt_of_ne (fun e => hx ⟨j, e⟩ : X j ≠ x) with l | l
    · filter_upwards [lt_mem_nhds l] with t ht
      exact ⟨iff_of_true ht l, iff_of_true ht.le l.le⟩
    · filter_upwards [gt_mem_nhds l] with t ht
      exact ⟨iff_of_false ht.not_gt l.not_gt, iff_of_false ht.not_ge l.not_ge⟩
  filter_upwards [h] with t ht
  simp only [below, upto, ht, and_self]

/-- **No force** at an inner knot that is not at an observation. -/
theorem force_zero (hf : Density f) (hD : D.OrdConnected) (hn : 0 < n)
    (h : Rigid.IsBest f n (knots D X) p q (u ++ r :: z :: q' :: v))
    (hz : z.1 ∉ range X) (hc : ContinuousAt f z.1) : Rigid.force f n r z q' = 0 := by
  have hch := h.1.chain
  rw [List.isChain_append] at hch
  simp only [List.isChain_cons_cons] at hch
  obtain ⟨c1, ⟨⟨h1, k1⟩, ⟨h2, k2⟩, c2⟩, c3⟩ := hch
  have hr := h.1.mem r (by simp)
  have hw := h.1.mem q' (by simp)
  have hz' := h.1.mem z (by simp)
  refine IsLocalMin.hasDerivAt_eq_zero ?_ (Gap.hasDerivAt_cutLoss hf hn hc h1 h2)
  filter_upwards [count_near hz, lt_mem_nhds h1, gt_mem_nhds h2] with t ht a b
  have := h.2 (u ++ r :: (t, z.2) :: q' :: v) ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [Rigid.loss_move u v r z q' t] at this
    linarith
  · rw [List.isChain_append]
    simp only [List.isChain_cons_cons]
    exact ⟨c1, ⟨⟨a, k1⟩, ⟨b, k2⟩, c2⟩, by simpa using c3⟩
  · have := h.1.first; cases u <;> simpa using this
  · have := h.1.last; simpa using this
  · by_cases hx' : x = (t, z.2)
    · subst hx'
      exact ⟨hD.out hr.1 hw.1 ⟨a.le, b.le⟩, by
        show below X t ≤ z.2 ∧ z.2 ≤ upto X t
        rw [ht.1, ht.2]; exact hz'.2⟩
    · refine h.1.mem x ?_
      simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto

/-! ### The contents -/

theorem jumps_sum : ∀ (s : List Knot) (p : Knot), IsSeg A p q (p :: s) →
    p.2 + (jumps (p :: s)).sum = q.2
  | [], p, h => by have := h.last; simp at this; simp [jumps, this]
  | z :: s, p, h => by
    have h1 := (List.isChain_cons_cons.1 h.chain).1.2
    have h2 := jumps_sum s z (Gap.seg_tail h)
    simp only [jumps, List.sum_cons]
    omega

/-- All bins are occupied. -/
def Occ (s : List Knot) : Prop := ∀ u y z v, s = u ++ y :: z :: v → y.2 < z.2

theorem Occ.sub (h : Occ (u ++ s ++ v)) : Occ s := fun a y z b e =>
  h (u ++ a) y z (b ++ v) (by simp [e])

theorem Occ.jumps : ∀ (s : List Knot), Occ s → ∀ m ∈ jumps s, 0 < m
  | [], _ => by simp [Last.jumps]
  | [_], _ => by simp [Last.jumps]
  | p :: z :: s, h => by
    intro m hm
    simp only [Last.jumps, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Nat.sub_pos_of_lt (h [] p z s rfl)
    · exact Occ.jumps (z :: s) (Occ.sub (u := [p]) (v := []) (by simpa using h)) m hm

/-! ### Types -/

/-- The list starts at `(X i, k)` and has the type `t`: each piece has the least loss for its
contents. -/
def HasType (f : ℝ → ℝ) (X : Fin n → ℝ) : Fin n → ℕ → List (List ℕ × Fin n) → List Knot → Prop
  | i, k, [], s => s = [(X i, k)]
  | i, k, (c, o) :: t, s => ∃ u w, s = u ++ (X o, k + c.sum) :: w ∧
      IsList c (X i) (X o) k (u ++ [(X o, k + c.sum)]) ∧
      loss f n (u ++ [(X o, k + c.sum)]) = least f n c (X i) (X o) ∧
      HasType f X o (k + c.sum) t ((X o, k + c.sum) :: w)

theorem HasType.loss_eq : ∀ {t} {i : Fin n} {k s}, HasType f X i k t s →
    loss f n s = val (least f n) X i t
  | [], _, _, _, h => by rw [h]; simp [loss, val]
  | (c, o) :: t, _, _, _, h => by
    obtain ⟨u, w, rfl, -, h2, h3⟩ := h
    rw [FreeCuts.loss_append, h2, HasType.loss_eq h3, val]

theorem HasType.head : ∀ {t} {i : Fin n} {k s}, HasType f X i k t s → s.head? = some (X i, k)
  | [], _, _, _, h => by rw [h]; rfl
  | (c, o) :: t, _, _, _, h => by
    obtain ⟨u, w, rfl, h1, -, -⟩ := h
    have := h1.1.first
    cases u <;> simpa using this

/-- The last knot. -/
theorem HasType.last : ∀ {t} {i : Fin n} {k s}, HasType f X i k t s → Valid Z X i t →
    s.getLast? = some q → (t = [] ∧ q = (X i, k)) ∨ (t ≠ [] ∧ X i < q.1)
  | [], _, _, _, h, _, hq => by rw [h] at hq; simp at hq; exact .inl ⟨rfl, hq.symm⟩
  | (c, o) :: t, i, k, _, h, hv, hq => by
    obtain ⟨u, w, rfl, -, -, h3⟩ := h
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hq
    refine .inr ⟨by simp, hv.2.1.trans_le ?_⟩
    rcases HasType.last h3 hv.2.2.2 hq with ⟨-, h⟩ | ⟨-, h⟩
    exacts [by rw [h], h.le]

/-- **Every best part has a type.** -/
theorem exists_type (hf : Density f) (hD : D.OrdConnected) (hn : 0 < n) (hZ : Z.OrdConnected)
    (hc : ∀ x ∈ Z, ContinuousAt f x)
    (hL : ∀ c a b m s, Full c → a ∈ Z → b ∈ Z → a < b → IsList c a b m s →
      Rigid.Stationary f n s → loss f n s = least f n c a b) :
    ∀ (N : ℕ) (s : List Knot) (i : Fin n) (k : ℕ), s.length ≤ N → X i ∈ Z → q.1 ∈ Z →
      q.1 ∈ range X → Occ ((X i, k) :: s) → Rigid.IsBest f n (knots D X) (X i, k) q ((X i, k) :: s) →
      ∃ t, Valid Z X i t ∧ HasType f X i k t ((X i, k) :: s) := by
  classical
  intro N
  induction N with
  | zero =>
    intro s i k hN hi _ _ _ _
    rw [List.length_eq_zero_iff.1 (by omega : s.length = 0)]
    exact ⟨[], hi, rfl⟩
  | succ N ih =>
    intro s i k hN hi hq hqX hO h
    by_cases hs : s = []
    · subst hs; exact ⟨[], hi, rfl⟩
    have hqs : q ∈ s := by
      have h1 := h.1.last
      obtain ⟨y, s', rfl⟩ := List.exists_cons_of_ne_nil hs
      rw [List.getLast?_cons_cons] at h1
      exact List.mem_of_getLast? h1
    -- the first knot at an observation
    obtain ⟨z, hz⟩ : ∃ z, s.find? (fun z => decide (z.1 ∈ range X)) = some z :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨q, hqs, by simpa using hqX⟩)
    obtain ⟨hzX, m, w, rfl, hm⟩ := List.find?_eq_some_iff_append.1 hz
    have hm : ∀ y ∈ m, y.1 ∉ range X := fun y hy => by simpa using hm y hy
    obtain ⟨o, ho⟩ : z.1 ∈ range X := by simpa using hzX
    have hp := Rest.seg_places h.1
    have hzp := hp z (by simp)
    have hzZ : z.1 ∈ Z := hZ.out hi hq hzp
    have hiz : X i < z.1 :=
      ((List.pairwise_cons.1 (Rest.steps_iff.1 h.1.chain)).1 z (by simp)).1
    obtain ⟨b1, b2⟩ := best_cut (u := (X i, k) :: m) h
    have hsum := jumps_sum _ _ b1.1
    set c := jumps ((X i, k) :: m ++ [z])
    have hk : k + c.sum = z.2 := hsum
    have hz2 : (X o, k + c.sum) = z := Prod.ext ho hk
    have hO1 : Occ ((X i, k) :: m ++ [z]) := Occ.sub (u := []) (v := w) (by simpa using hO)
    have hO2 : Occ (z :: w) := Occ.sub (u := (X i, k) :: m) (v := []) (by simpa using hO)
    have hc' : Full c := ⟨by cases m <;> simp [c, jumps], Occ.jumps _ hO1⟩
    have hl : IsList c (X i) (X o) k ((X i, k) :: m ++ [z]) :=
      ⟨by rw [hz2]; exact ⟨b1.1.chain, b1.1.first, b1.1.last, fun _ _ => mem_univ _⟩, rfl⟩
    have hst : Rigid.Stationary f n ((X i, k) :: m ++ [z]) := by
      intro u' a y b v' e
      have hy : y ∈ m := by
        have pw := Rest.steps_iff.1 b1.1.chain
        have e2 := e
        rw [e] at pw
        simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at pw
        have y1 : y ∈ (X i, k) :: m ++ [z] := by rw [e]; simp
        have y2 := (Rest.seg_places b1.1 a (by rw [e]; simp)).1
        have y3 := (Rest.seg_places b1.1 b (by rw [e]; simp)).2
        have y4 := (pw.2.1.1 y (by simp)).1
        have y5 := (pw.2.1.2.1 b (by simp)).1
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at y1
        rcases y1 with rfl | y1 | rfl
        · exact absurd (y2.trans_lt y4) (lt_irrefl _)
        · exact y1
        · exact absurd (y5.trans_le y3) (lt_irrefl _)
      have hyZ : y.1 ∈ Z := hZ.out hi hq (hp y (by simp [hy]))
      rw [e] at b1
      exact force_zero hf hD hn b1 (hm y hy) (hc _ hyZ)
    obtain ⟨t, ht1, ht2⟩ := ih w o z.2 (by simp at hN; omega) (ho ▸ hzZ) hq hqX
      (by rw [ho]; exact hO2) (by rw [ho]; exact b2)
    refine ⟨(c, o) :: t, ⟨hi, ho ▸ hiz, hc', ht1⟩, (X i, k) :: m, w, by rw [hz2]; rfl, ?_, ?_, ?_⟩
    · rw [hz2]; exact hl
    · rw [hz2]; exact hL c _ _ k _ hc' hi (ho ▸ hzZ) (ho ▸ hiz) hl hst
    · rw [hk]; exact ht2

/-! ### Agreement -/

/-- The samples outside the null sets. -/
structure Good (Z : Set ℝ) (L : List ℕ → ℝ → ℝ → ℝ) (X : Fin n → ℝ) : Prop where
  inj : Function.Injective X
  jump : ∀ i c o d m t c' o' t', Valid Z X i ((c, o) :: (d, m) :: t) →
    Valid Z X i ((c', o') :: t') → X o < X o' →
      val L X i ((c, o) :: (d, m) :: t) ≠ val L X i ((c', o') :: t')
  sum : ∀ i c o d m t c' d' m' t', c.sum ≠ c'.sum → Valid Z X i ((c, o) :: (d, m) :: t) →
    Valid Z X i ((c', o) :: (d', m') :: t') →
      val L X i ((c, o) :: (d, m) :: t) ≠ val L X i ((c', o) :: (d', m') :: t')
  pair : ∀ i o c c', Full c → Full c' → c ≠ c' → X i ∈ Z → X o ∈ Z → X i < X o →
    L c (X i) (X o) ≠ L c' (X i) (X o)

/-- The first step of one list does not end before the first step of the other one. -/
theorem HasType.not_lt (hX : Good Z (least f n) X) {c c' : List ℕ} {o o' : Fin n} {s s' : List Knot}
    (h : HasType f X i k ((c, o) :: t) s) (h' : HasType f X i k ((c', o') :: t') s')
    (hv : Valid Z X i ((c, o) :: t)) (hv' : Valid Z X i ((c', o') :: t'))
    (hq : s.getLast? = some q) (hq' : s'.getLast? = some q) (hl : loss f n s = loss f n s') :
    ¬ X o < X o' := by
  intro hoo
  rw [h.loss_eq, h'.loss_eq] at hl
  cases t with
  | cons x t => exact hX.jump i c o x.1 x.2 t c' o' t' hv hv' hoo hl
  | nil =>
    obtain ⟨u, w, rfl, -, -, h3⟩ := h
    obtain ⟨u', w', rfl, -, -, h3'⟩ := h'
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hq hq'
    have e1 := (h3.last hv.2.2.2 hq).resolve_right (by simp)
    rcases h3'.last hv'.2.2.2 hq' with ⟨-, e2⟩ | ⟨-, e2⟩
    · rw [e1.2] at e2
      exact hoo.ne (congrArg Prod.fst e2)
    · rw [e1.2] at e2
      exact (hoo.trans e2).false

/-- **Agreement.** For a good sample there is only one best part with a type. -/
theorem HasType.agree (hX : Good Z (least f n) X)
    (hL : ∀ c a b m, Full c → a ∈ Z → b ∈ Z → a < b →
      ∃! s, IsList c a b m s ∧ loss f n s = least f n c a b) :
    ∀ {t t'} {i : Fin n} {k} {s s' : List Knot}, HasType f X i k t s → HasType f X i k t' s' →
      Valid Z X i t → Valid Z X i t' → Rigid.IsBest f n A (X i, k) q s →
      Rigid.IsBest f n A (X i, k) q s' → s = s' := by
  intro t
  induction t with
  | nil =>
    intro t' i k s s' h h' hv hv' b b'
    have e := (h.last hv b.1.last).resolve_right (by simp)
    rcases h'.last hv' b'.1.last with ⟨rfl, -⟩ | ⟨-, e'⟩
    · exact Eq.trans h (Eq.symm h')
    · rw [e.2] at e'; exact (lt_irrefl _ e').elim
  | cons x t ih =>
    obtain ⟨c, o⟩ := x
    intro t' i k s s' h h' hv hv' b b'
    have hl : loss f n s = loss f n s' := le_antisymm (b.2 _ b'.1) (b'.2 _ b.1)
    cases t' with
    | nil =>
      have e := (h'.last hv' b'.1.last).resolve_right (by simp)
      have e' := ((h.last hv b.1.last).resolve_left (by simp)).2
      rw [e.2] at e'; exact (lt_irrefl _ e').elim
    | cons x t' =>
      obtain ⟨c', o'⟩ := x
      obtain rfl : o = o' := hX.inj (le_antisymm
        (_root_.not_lt.1 (h'.not_lt hX h hv' hv b'.1.last b.1.last hl.symm))
        (_root_.not_lt.1 (h.not_lt hX h' hv hv' b.1.last b'.1.last hl)))
      have hl' := hl
      rw [h.loss_eq, h'.loss_eq] at hl'
      obtain ⟨u, w, rfl, a1, a2, a3⟩ := h
      obtain ⟨u', w', rfl, a1', a2', a3'⟩ := h'
      have q1 := b.1.last
      have q2 := b'.1.last
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at q1 q2
      have hsum : c.sum = c'.sum := by
        by_contra hne
        rcases a3.last hv.2.2.2 q1 with ⟨-, e⟩ | ⟨h1, e⟩ <;>
          rcases a3'.last hv'.2.2.2 q2 with ⟨-, e'⟩ | ⟨h2, e'⟩
        · rw [e] at e'
          have := congrArg Prod.snd e'
          exact hne (by simpa using this)
        · rw [e] at e'; exact lt_irrefl _ e'
        · rw [e'] at e; exact lt_irrefl _ e
        · obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h1
          obtain ⟨x', t', rfl⟩ := List.exists_cons_of_ne_nil h2
          exact hX.sum i c o x.1 x.2 t c' x'.1 x'.2 t' hne hv hv' hl'
      rw [← hsum] at a1' a2' a3' b' ⊢
      obtain ⟨b1, b2⟩ := best_cut b
      obtain ⟨b1', b2'⟩ := best_cut b'
      have hoZ := hv.2.2.2.mem
      obtain rfl : c = c' := by
        by_contra hne
        refine hX.pair i o c c' hv.2.2.1 hv'.2.2.1 hne hv.1 hoZ hv.2.1 ?_
        rw [← a2, ← a2']
        exact le_antisymm (b1.2 _ b1'.1) (b1'.2 _ b1.1)
      have e1 := (hL c _ _ k hv.2.2.1 hv.1 hoZ hv.2.1).unique ⟨a1, a2⟩ ⟨a1', a2'⟩
      have e2 := ih a3 a3' hv.2.2.2 hv'.2.2.2 b2 b2'
      rw [List.append_cancel_right e1, e2]

end TameBins.Last.Types
