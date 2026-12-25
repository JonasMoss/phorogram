module

public import TameBins.EdgeOuter
public import TameBins.EdgeRowCut
public import TameBins.EdgeSmall
public import TameBins.EdgeMove
import Mathlib.Tactic

/-!
# Best histograms and the count of a row, for one sample

A best histogram has the least or the greatest count, and we compare its bins in the arm with the
count of the best lists of the row. At a pole it has a knot `κ` between the pole and the row, and it
can take the knot `z` of `Out.Held` in the outer shell. Its part between `κ` and `z` has nearly the
extreme count (`ext_part`). By exchanges at `z` and at a knot in the first good cell this is nearly the
count of the row (`near_left`, `near_right`). At an infinite end the order of the places is reversed,
and the lists go to infinity. The results are `pole_bound` and `tail_bound`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Edge.Err
open OracleCount (draw countIn)
open FreeCuts (Knot below upto bins loss)
open Rest (inside inside_univ inside_mono)
open Cells (Take ext_near ext_add at' LeftEnd RightEnd take_first take_last)
open TameBins.Edge.Dense (Around length_eq swap_left swap_right)
open Out (opt_congr bins_append)

variable {V : ℝ → ℝ} {f : ℝ → ℝ} {I D : Set ℝ} {n m : ℕ} {X : Fin m → ℝ} {p p' q z u : Knot}
  {e e' : Option Knot} {s t : List Knot} {a b c B B' E ε ε' : ℝ} {ext : Set ℕ → ℕ}

/-! ### Bins and observations -/

/-- There is one observation in each bin. -/
theorem inside_obs (hs : IsPart I X p e s) {A : Set ℝ} (hA : A.OrdConnected) :
    inside A s ≤ countIn A (draw m X) := by
  classical
  let F := (s.filter fun z => z.1 ∈ A).map Prod.fst
  have hF {x : ℝ} : x ∈ F ↔ (∃ z ∈ s, z.1 = x) ∧ x ∈ A := by
    simp only [F, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨z, h1, rfl⟩, h2⟩
    · rintro ⟨⟨z, h1, rfl⟩, h2⟩; exact ⟨z, ⟨h1, h2⟩, rfl⟩
  rcases F.toFinset.eq_empty_or_nonempty with h0 | h0
  · have h1 : inside A s = inside (∅ : Set ℝ) s := Rest.inside_same s fun z hz =>
      ⟨fun h => by
        have : z.1 ∈ F.toFinset := List.mem_toFinset.2 (hF.2 ⟨⟨z, hz, rfl⟩, h⟩)
        simp [h0] at this, fun h => h.elim⟩
    have h2 : ∀ l : List Knot, inside (∅ : Set ℝ) l = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => cases l with
        | nil => rfl
        | cons b l => rw [inside, ih]; simp
    rw [h1, h2]; exact Nat.zero_le _
  · set a := F.toFinset.min' h0
    set b := F.toFinset.max' h0
    have ha : a ∈ A := (hF.1 (List.mem_toFinset.1 (F.toFinset.min'_mem h0))).2
    have hb : b ∈ A := (hF.1 (List.mem_toFinset.1 (F.toFinset.max'_mem h0))).2
    have h1 : inside A s = inside (Icc a b) s := Rest.inside_same s fun z hz =>
      ⟨fun h => by
        have : z.1 ∈ F.toFinset := List.mem_toFinset.2 (hF.2 ⟨⟨z, hz, rfl⟩, h⟩)
        exact ⟨Finset.min'_le _ _ this, Finset.le_max' _ _ this⟩, fun h => hA.out ha hb h⟩
    rw [h1]
    exact (inside_le_count hs).trans (OracleCount.CLT.countIn_mono (hA.out ha hb) _)

theorem counts_bdd' : BddAbove (counts V I X p e) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [length_eq]
  exact (inside_obs hs.1 ordConnected_univ).trans (OracleCount.AlmostSure.countIn_le _ _)

/-! ### Two sets of best lists with a common knot -/

theorem near_left (he : ext = sInf ∨ ext = sSup) (n1 : (counts V I X p e).Nonempty)
    (n2 : (counts V I X p' e).Nonempty) (h1 : Take V I X p e u ε) (h2 : Take V I X p' e u ε')
    (b1 : ∀ s, Opt V I X p e s → (inside (Iic u.1) s : ℝ) ≤ B)
    (b2 : ∀ s, Opt V I X p' e s → (inside (Iic u.1) s : ℝ) ≤ B') :
    |(ext (counts V I X p e) : ℝ) - ext (counts V I X p' e)| ≤ ε + ε' + (B + B') := by
  have key {p p' : Knot} {ε ε' B B' : ℝ} (n2 : (counts V I X p' e).Nonempty)
      (h1 : Take V I X p e u ε) (h2 : Take V I X p' e u ε')
      (b1 : ∀ s, Opt V I X p e s → (inside (Iic u.1) s : ℝ) ≤ B)
      (b2 : ∀ s, Opt V I X p' e s → (inside (Iic u.1) s : ℝ) ≤ B') :
      Around (counts V I X p e) (counts V I X p' e) (ε + ε' + (B + B')) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨_, t, ht, -⟩ := n2
    obtain ⟨s', a1, a2, a3⟩ := h1 s hs
    obtain ⟨t', c1, c2, c3⟩ := h2 t ht
    obtain ⟨r, d1, d2⟩ := swap_left a1 c1 a2 c2
    refine ⟨_, ⟨r, d1, rfl⟩, ?_⟩
    rw [length_eq, length_eq] at a3 ⊢
    have d3 : (inside univ r : ℝ) + inside (Iic u.1) s' = inside univ s' + inside (Iic u.1) t' := by
      exact_mod_cast d2
    have e1 := b1 _ a1
    have e2 := b2 _ c1
    have e3 : (0 : ℝ) ≤ inside (Iic u.1) s' := Nat.cast_nonneg _
    have e4 : (0 : ℝ) ≤ inside (Iic u.1) t' := Nat.cast_nonneg _
    have e5 := (abs_nonneg _).trans c3
    rw [abs_le] at a3 ⊢
    constructor <;> linarith
  refine ext_near he n1 n2 counts_bdd' counts_bdd' (key n2 h1 h2 b1 b2) ?_
  have := key n1 h2 h1 b2 b1
  rwa [show ε' + ε + (B' + B) = ε + ε' + (B + B') by ring] at this

theorem near_right (he : ext = sInf ∨ ext = sSup) (n1 : (counts V I X p e).Nonempty)
    (n2 : (counts V I X p e').Nonempty) (h1 : Take V I X p e u ε) (h2 : Take V I X p e' u ε')
    (b1 : ∀ s, Opt V I X p e s → (inside (Ici u.1) s : ℝ) ≤ B)
    (b2 : ∀ s, Opt V I X p e' s → (inside (Ici u.1) s : ℝ) ≤ B') :
    |(ext (counts V I X p e) : ℝ) - ext (counts V I X p e')| ≤ ε + ε' + (B + B') := by
  have key {e e' : Option Knot} {ε ε' B B' : ℝ} (n2 : (counts V I X p e').Nonempty)
      (h1 : Take V I X p e u ε) (h2 : Take V I X p e' u ε')
      (b1 : ∀ s, Opt V I X p e s → (inside (Ici u.1) s : ℝ) ≤ B)
      (b2 : ∀ s, Opt V I X p e' s → (inside (Ici u.1) s : ℝ) ≤ B') :
      Around (counts V I X p e) (counts V I X p e') (ε + ε' + (B + B')) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨_, t, ht, -⟩ := n2
    obtain ⟨s', a1, a2, a3⟩ := h1 s hs
    obtain ⟨t', c1, c2, c3⟩ := h2 t ht
    obtain ⟨r, d1, d2⟩ := swap_right a1 c1 a2 c2
    refine ⟨_, ⟨r, d1, rfl⟩, ?_⟩
    rw [length_eq, length_eq] at a3 ⊢
    have d3 : (inside univ r : ℝ) + inside (Ici u.1) s' = inside univ s' + inside (Ici u.1) t' := by
      exact_mod_cast d2
    have e1 := b1 _ a1
    have e2 := b2 _ c1
    have e3 : (0 : ℝ) ≤ inside (Ici u.1) s' := Nat.cast_nonneg _
    have e4 : (0 : ℝ) ≤ inside (Ici u.1) t' := Nat.cast_nonneg _
    have e5 := (abs_nonneg _).trans c3
    rw [abs_le] at a3 ⊢
    constructor <;> linarith
  refine ext_near he n1 n2 counts_bdd' counts_bdd' (key n2 h1 h2 b1 b2) ?_
  have := key n1 h2 h1 b2 b1
  rwa [show ε' + ε + (B' + B) = ε + ε' + (B + B') by ring] at this

/-! ### Parts of a best histogram -/

section Core
variable {X : Fin n → ℝ}

/-- A best histogram is a best list, and lists that are as good are best histograms. -/
theorem core_opt (hf : Density f) (hn : 0 < n) (h : Gap.IsBest f D X s) : ∃ p e,
    Opt (mass f n) D X p e s ∧ (¬ BddAbove D → e = none) ∧
      ∀ t, Opt (mass f n) D X p e t → Gap.IsBest f D X t := by
  classical
  obtain ⟨h0, h1, h2, h3, h4⟩ := FlatPiece.core_iff.1 h.1
  obtain ⟨p, s', rfl⟩ := List.exists_cons_of_ne_nil h0
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set q := (p :: s').getLast (by simp)
  have hq : (p :: s').getLast? = some q := List.getLast?_eq_some_getLast _
  set e : Option Knot := if BddAbove D then some q else none with he
  have hs : IsPart D X p e (p :: s') := ⟨Rest.steps_iff.2 h1, rfl, fun r hr => (by
    by_cases hD : BddAbove D
    · rw [he, ite_eq_left hD] at hr; cases hr; exact hq
    · rw [he, ite_eq_right hD] at hr; cases hr), h2⟩
  have core {t} (ht : IsPart D X p e t) : Gap.IsCore D X t := by
    refine FlatPiece.core_iff.2 ⟨fun h => by simpa [h] using ht.first, Rest.steps_iff.1 ht.chain, ht.mem,
      fun r hr => ?_, fun r hr => ?_⟩
    · rw [ht.first] at hr; cases hr; exact h3 p rfl
    · by_cases hD : BddAbove D
      · have := ht.last q (by rw [he, ite_eq_left hD]; rfl)
        rw [this] at hr; cases hr; exact h4 q hq
      · exact .inr hD
  have hle {t} (ht : IsPart D X p e t) : total (mass f n) (p :: s') ≤ total (mass f n) t := by
    have := h.2 _ (core ht)
    rwa [loss_eq hf.integrable hn, loss_eq hf.integrable hn, div_le_div_iff_of_pos_right hn'] at this
  refine ⟨p, e, ⟨hs, fun t ht => hle ht⟩, fun hD => by rw [he, ite_eq_right hD], fun t ht =>
    ⟨core ht.1, fun r hr => le_trans ?_ (h.2 r hr)⟩⟩
  rw [loss_eq hf.integrable hn, loss_eq hf.integrable hn, div_le_div_iff_of_pos_right hn']
  exact ht.2 _ hs

/-- The part of a list between two knots, or from a knot to infinity, and its exchange. -/
def Piece (V : ℝ → ℝ) (I D : Set ℝ) (X : Fin n → ℝ) (p : Knot) (e : Option Knot) (s : List Knot)
    (x : Knot) (e' : Option Knot) (J : Set ℝ) : Prop := ∃ r, Opt V I X x e' r ∧
  inside univ r = inside J s ∧ ∀ t, Opt V I X x e' t → ∃ s', Opt V D X p e s' ∧
    inside univ s' + inside univ r = inside univ s + inside univ t

theorem piece_tail (h : Opt V D X p none s) (hz : z ∈ s) (hI : ∀ x, z.1 ≤ x → (x ∈ I ↔ x ∈ D)) :
    Piece V I D X p none s z none (Ici z.1) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
  obtain ⟨h1, h2⟩ := h.split
  have hc {t} : Opt V I X z none t ↔ Opt V D X z none t := opt_congr fun x hx => hI x hx.1
  refine ⟨_, hc.2 h2, ((Dense.inside_two h.1.chain).2.2).symm, fun t ht => ?_⟩
  obtain ⟨w, w1, -, w2⟩ := h.glue h1 (hc.1 ht)
  refine ⟨w, w1, ?_⟩
  rw [inside_univ, inside_univ, inside_univ, inside_univ, w2, bins_append z v u]
  ring

theorem piece_part {x y : Knot} (h : Opt V D X p e s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x.1 < y.1)
    (hI : ∀ t ∈ Icc x.1 y.1, t ∈ I ↔ t ∈ D) : Piece V I D X p e s x (some y) (Icc x.1 y.1) := by
  obtain ⟨u, k, v, rfl⟩ := Gap.exists_split h.1.chain hx hy hxy
  have hc {t} : Opt V I X x (some y) t ↔ Opt V D X x (some y) t :=
    opt_congr fun t ht => hI t ⟨ht.1, ht.2 y rfl⟩
  obtain ⟨h1, h2⟩ := h.split
  rw [← List.cons_append] at h2
  obtain ⟨h3, h4⟩ := h2.split
  refine ⟨_, hc.2 h3, ?_, fun t ht => ?_⟩
  · rw [inside_univ, Rest.inside_part h.1.chain, List.cons_append]
  obtain ⟨w, w1, -, w2⟩ := h2.glue (hc.1 ht) h4
  obtain ⟨w', w3, -, w4⟩ := h.glue h1 w1
  refine ⟨w', w3, ?_⟩
  rw [inside_univ, inside_univ, inside_univ, inside_univ, w4, w2, bins_append x (k ++ y :: v) u,
    ← List.cons_append, bins_append y v (x :: k)]
  ring

/-- **The part of a best histogram with nearly the extreme count has nearly the extreme count.** -/
theorem ext_part (hf : Density f) (he : ext = sInf ∨ ext = sSup)
    {x : Knot} {J : Set ℝ} (h : ∀ t, Opt (mass f n) D X p e t → Gap.IsBest f D X t)
    (hs : |((Gap.cells n s).length : ℝ) - ext (List.length '' best f D X)| ≤ E)
    (hP : Piece (mass f n) I D X p e s x e' J) :
    |(inside J s : ℝ) - ext (counts (mass f n) I X x e')| ≤ E + 2 := by
  obtain ⟨r, r1, r2, r3⟩ := hP
  rw [← r2]
  have hr : inside univ r ∈ counts (mass f n) I X x e' := ⟨r, r1, length_eq r⟩
  have cell (t : List Knot) : (inside univ t : ℝ) ≤ (Gap.cells n t).length ∧
      ((Gap.cells n t).length : ℝ) ≤ inside univ t + 2 := by
    exact_mod_cast Rest.cells_length n t
  have key {t} (ht : Opt (mass f n) I X x e' t) : ∃ s', (Gap.cells n s').length ∈
      List.length '' best f D X ∧
        (inside univ s' : ℝ) + inside univ r = inside univ s + inside univ t := by
    obtain ⟨s', a1, a2⟩ := r3 t ht
    exact ⟨s', ⟨_, (h _ a1).mem_best hf, rfl⟩, by exact_mod_cast a2⟩
  have c1 := cell s
  rw [abs_le] at hs ⊢
  rcases he with rfl | rfl
  · obtain ⟨t, ht, e1⟩ := Nat.sInf_mem ⟨_, hr⟩
    obtain ⟨s', a1, a2⟩ := key ht
    have a3 : ((sInf (List.length '' best f D X) : ℕ) : ℝ) ≤ (Gap.cells n s').length := by
      exact_mod_cast Nat.sInf_le a1
    have a4 : ((sInf (counts (mass f n) I X x e') : ℕ) : ℝ) ≤ inside univ r := by
      exact_mod_cast Nat.sInf_le hr
    rw [length_eq] at e1
    rw [← e1] at a4 ⊢
    have c2 := cell s'
    constructor <;> linarith
  · obtain ⟨t, ht, e1⟩ := Nat.sSup_mem ⟨_, hr⟩ counts_bdd'
    obtain ⟨s', a1, a2⟩ := key ht
    have a3 : ((Gap.cells n s').length : ℝ) ≤ (sSup (List.length '' best f D X) : ℕ) := by
      exact_mod_cast le_csSup (bddAbove_best f D X) a1
    have a4 : (inside univ r : ℝ) ≤ ((sSup (counts (mass f n) I X x e') : ℕ) : ℝ) := by
      exact_mod_cast le_csSup counts_bdd' hr
    rw [length_eq] at e1
    rw [← e1] at a4 ⊢
    have c2 := cell s'
    constructor <;> linarith

end Core

/-! ### The two kinds of arms -/

/-- No bin lies in a point. -/
theorem inside_point (x : ℝ) : ∀ s : List Knot, Steps s → inside (Icc x x) s = 0
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    rw [inside, inside_point x (q :: s) h2, ite_eq_right]
    rintro ⟨-, hp, hq⟩
    simp only [Icc_self, mem_singleton_iff] at hp hq
    exact absurd h1.1 (by rw [hp, hq]; exact lt_irrefl _)

/-- All knots of a list lie below some place. -/
theorem exists_above (s : List Knot) (b : ℝ) : ∃ c, b ≤ c ∧ ∀ z ∈ s, z.1 ≤ c := by
  induction s with
  | nil => exact ⟨b, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨c, h1, h2⟩ := ih
    refine ⟨max a.1 c, h1.trans (le_max_right _ _), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [le_max_left _ _, (h2 z hz).trans (le_max_right _ _)]

theorem cover_Ici (h : Steps s) (hab : a ≤ b) :
    inside (Ici a) s ≤ inside (Icc a b) s + inside (Ici b) s + 1 := by
  obtain ⟨c, h1, h2⟩ := exists_above s b
  have e (x : ℝ) : inside (Ici x) s = inside (Icc x c) s :=
    Rest.inside_same s fun z hz => ⟨fun h => ⟨h, h2 z hz⟩, fun h => h.1⟩
  rw [e a, e b]
  exact Dense.inside_cover h hab h1

theorem split_Ici (h : Steps s) (hz : z ∈ s) (ha : a ≤ z.1) :
    inside (Ici a) s = inside (Icc a z.1) s + inside (Ici z.1) s := by
  obtain ⟨c, h1, h2⟩ := exists_above s z.1
  have e (x : ℝ) : inside (Ici x) s = inside (Icc x c) s :=
    Rest.inside_same s fun z hz => ⟨fun h => ⟨h, h2 z hz⟩, fun h => h.1⟩
  rw [e a, e z.1]
  exact Zone.inside_Icc h hz ha h1

section Arms
variable {X : Fin n → ℝ} {J : ℤ} {N : ℕ} {y : ℕ → ℝ} {G : Set ℕ} {M : ℕ → ℝ}

/-- **An arm at a pole.** -/
theorem pole_bound (hf : Density f) (hD : IsDomain f D) (hn : 0 < n) (hX : Function.Injective X)
    (hS : Slow f (Kind.pole.arm J)) (he : ext = sInf ∨ ext = sSup) (hN : 0 < N)
    (hy : ∀ j < N, y j < y (j + 1)) (h0 : 0 < y 0) (hJ : y 0 ≤ 2 ^ (J - 1)) (hyN : y N = 2 ^ J)
    (hM : ∀ j < N, 0 ≤ M j)
    (hs : ∀ j < N, Site (mass f n) (Kind.pole.arm J) X (y j) (y (j + 1)) (j ∈ G) (M j))
    (hz : Out.Held f (Kind.pole.arm J) D X (Kind.pole.shell J).1 (Kind.pole.shell J).2 E z
      (Kind.pole.outside J z.1))
    (hκ : ∀ s, Gap.IsBest f D X s → ∃ z ∈ s, z.1 ∈ Icc 0 (y 0)) (hb : Gap.IsBest f D X s)
    (hc : (Gap.cells n s).length = ext (List.length '' best f D X)) :
    |(inside (Kind.pole.arm J) s : ℝ) - extreme ext (mass f n) (Kind.pole.arm J) X (y 0) (y N)| ≤
      5 * E + 2 * countIn (Icc 0 (y 0)) (draw n X) + 4 * Cells.cost G M 0 0 N := by
  have hsub := hS.subset hD
  have hI := Kind.pole.closed J
  obtain ⟨s', b1, b2, b3, b4⟩ := hz.change s hb
  obtain ⟨κ, k1, k2⟩ := hκ s' b1
  rw [hc] at b4
  have hz1 : (2 : ℝ) ^ (J - 1) < z.1 := hz.place.1
  have hz2 : z.1 < 2 ^ J := hz.place.2
  have hκz : κ.1 < z.1 := by linarith [k2.2]
  have hκN : κ.1 < y N := by rw [hyN]; linarith
  have h0N : y 0 < y N := by rw [hyN]; linarith
  have hNI : y N ∈ Kind.pole.arm J := ⟨by linarith [k2.1], hyN.le⟩
  have h0I : y 0 ∈ Kind.pole.arm J := ⟨h0.le, by linarith⟩
  obtain ⟨p, e, o1, -, o3⟩ := core_opt hf hn b1
  have hκI : κ ∈ Gap.knots (Kind.pole.arm J) X := ⟨⟨k2.1, by linarith⟩, (o1.1.mem κ k1).2⟩
  have at_mem {x : ℝ} (hx : x ∈ Kind.pole.arm J) : at' X x ∈ Gap.knots (Kind.pole.arm J) X :=
    ⟨hx, le_rfl, FreeCuts.below_le_upto X _⟩
  -- the lists exist
  have ne {q : Knot} (hq : q ∈ Gap.knots (Kind.pole.arm J) X) (hqN : q.1 < y N) :
      (counts (mass f n) (Kind.pole.arm J) X q (some (at' X (y N)))).Nonempty := by
    refine optExists f _ n n X _ _ hf hn hX hI ⟨[q, at' X (y N)], ?_, rfl, by simp, ?_⟩
    · have := Gap.knots_mono _ X q hq _ (at_mem hNI) hqN
      simpa using ⟨hqN, this⟩
    · simpa using ⟨hq, at_mem hNI⟩
  have hP := piece_part (V := mass f n) (I := Kind.pole.arm J) o1 k1 b2 hκz fun t ht => by
    have h1 : t ∈ Kind.pole.arm J := ⟨k2.1.trans ht.1, ht.2.trans hz2.le⟩
    exact ⟨fun _ => hsub h1, fun _ => h1⟩
  have e1 := ext_part hf he o3 b4 hP
  -- from `z` to the end of the row
  have e2 := near_right he (u := z) (ε := 0) (ε' := E) (B := 0) (B' := E)
    (by obtain ⟨r, r1, -⟩ := hP; exact ⟨_, r, r1, rfl⟩) (ne hκI hκN) take_last
    (hz.pass κ (some (at' X (y N))) (k2.2.trans hJ) (fun q hq => by cases hq; exact hyN.ge) (by simp))
    (fun t ht => by
      rw [Rest.inside_same (I' := Icc z.1 z.1) t fun x hx =>
        ⟨fun h => ⟨h, Dense.part_le ht.1 x hx⟩, fun h => h.1⟩, inside_point _ _ ht.1.chain]
      simp)
    fun t ht => by
      rw [Rest.inside_same (I' := Kind.pole.outside J z.1) t fun x hx =>
        ⟨fun h => ⟨h, (Dense.part_le ht.1 x hx).trans hyN.le⟩, fun h => h.1⟩]
      exact hz.list _ _ _ ht
  -- from `κ` to the start of the row
  obtain ⟨v, B, hv⟩ := Cells.exists_right hy hM hs le_rfl (N - 1) 0 (by omega)
  have e3 := near_left he (u := v) (ne hκI hκN) (ne (at_mem h0I) h0N) (hv.take κ k2.2)
    (hv.take _ le_rfl) (B := countIn (Icc 0 (y 0)) (draw n X) + B + 1) (B' := B)
    (fun t ht => by
      rw [Rest.inside_same (I' := Icc κ.1 v.1) t fun x hx =>
        ⟨fun h => ⟨Dense.part_ge ht.1 x hx, h⟩, fun h => h.2⟩]
      have h1 : (inside (Icc κ.1 v.1) t : ℝ) ≤
          inside (Icc κ.1 (y 0)) t + inside (Icc (y 0) v.1) t + 1 := by
        exact_mod_cast Dense.inside_cover ht.1.chain k2.2 hv.le
      have h2 : (inside (Icc κ.1 (y 0)) t : ℝ) ≤ countIn (Icc 0 (y 0)) (draw n X) := Nat.cast_le.2
        ((inside_mono (Icc_subset_Icc_left k2.1) t).trans (inside_obs ht.1 ordConnected_Icc))
      linarith [hv.few _ _ _ ht])
    fun t ht => by
      rw [Rest.inside_same (I' := Icc (y 0) v.1) t fun x hx =>
        ⟨fun h => ⟨Dense.part_ge ht.1 x hx, h⟩, fun h => h.2⟩]
      exact hv.few _ _ _ ht
  -- the other bins in the arm
  have e4 : inside (Kind.pole.arm J) s' = inside (Icc 0 κ.1) s' +
      (inside (Icc κ.1 z.1) s' + inside (Icc z.1 (2 ^ J)) s') := by
    rw [← Zone.inside_Icc o1.1.chain b2 hκz.le hz2.le]
    exact Zone.inside_Icc o1.1.chain k1 k2.1 (by linarith)
  have e4' : (inside (Kind.pole.arm J) s' : ℝ) = inside (Icc 0 κ.1) s' +
      (inside (Icc κ.1 z.1) s' + inside (Icc z.1 (2 ^ J)) s') := by exact_mod_cast e4
  have e5 : (inside (Icc 0 κ.1) s' : ℝ) ≤ countIn (Icc 0 (y 0)) (draw n X) := Nat.cast_le.2
    ((inside_mono (Icc_subset_Icc_right k2.2) s').trans (inside_obs o1.1 ordConnected_Icc))
  have e6 : (inside (Icc z.1 (2 ^ J)) s' : ℝ) ≤ E := hz.core s' b1
  have e7 : (0 : ℝ) ≤ inside (Icc 0 κ.1) s' := Nat.cast_nonneg _
  have e8 : (0 : ℝ) ≤ inside (Icc z.1 (2 ^ J)) s' := Nat.cast_nonneg _
  have e9 := hv.cost
  have e10 := hv.nonneg
  change |_ - ((ext (counts (mass f n) (Kind.pole.arm J) X (at' X (y 0))
    (some (at' X (y N)))) : ℕ) : ℝ)| ≤ _
  rw [abs_le] at b3 e1 e2 e3 ⊢
  constructor <;> linarith

/-- **An arm at an infinite end.** -/
theorem tail_bound (hf : Density f) (hD : IsDomain f D) (hn : 0 < n) (hX : Function.Injective X)
    (hS : Slow f (Kind.tail.arm J)) (he : ext = sInf ∨ ext = sSup) (hN : 0 < N)
    (hy : ∀ j < N, y j < y (j + 1)) (hJ : y 0 = 2 ^ J) (hyN : 2 ^ (J + 1) ≤ y N)
    (hM : ∀ j < N, 0 ≤ M j)
    (hs : ∀ j < N, Site (mass f n) (Kind.tail.arm J) X (y j) (y (j + 1)) (j ∈ G) (M j))
    (hz : Out.Held f (Kind.tail.arm J) D X (Kind.tail.shell J).1 (Kind.tail.shell J).2 E z
      (Kind.tail.outside J z.1)) (hb : Gap.IsBest f D X s)
    (hc : (Gap.cells n s).length = ext (List.length '' best f D X)) :
    |(inside (Kind.tail.arm J) s : ℝ) - extreme ext (mass f n) (Kind.tail.arm J) X (y 0) (y N)| ≤
      5 * E + 2 * countIn (Ici (y N)) (draw n X) + 4 * Cells.cost G M N 0 N := by
  have hsub := hS.subset hD
  have hI := Kind.tail.closed J
  have hu : ¬ BddAbove (Kind.tail.arm J) := not_bddAbove_Ici _
  obtain ⟨s', b1, b2, b3, b4⟩ := hz.change s hb
  rw [hc] at b4
  have hz1 : (2 : ℝ) ^ J < z.1 := hz.place.1
  have hz2 : z.1 < 2 ^ (J + 1) := hz.place.2
  have h0N : y 0 < y N := by linarith
  have h0I : y 0 ∈ Kind.tail.arm J := hJ.ge
  have hNI : y N ∈ Kind.tail.arm J := hJ.ge.trans h0N.le
  obtain ⟨p, e, o1, o2, o3⟩ := core_opt hf hn b1
  obtain rfl := o2 fun h => hu (h.mono hsub)
  have at_mem {x : ℝ} (hx : x ∈ Kind.tail.arm J) : at' X x ∈ Gap.knots (Kind.tail.arm J) X :=
    ⟨hx, le_rfl, FreeCuts.below_le_upto X _⟩
  -- the lists exist
  have n1 : (counts (mass f n) (Kind.tail.arm J) X (at' X (y 0)) none).Nonempty :=
    optExists f _ n n X _ _ hf hn hX hI ⟨[at' X (y 0)], List.isChain_singleton _, rfl, by simp, by
      simpa using at_mem h0I⟩
  have n2 : (counts (mass f n) (Kind.tail.arm J) X (at' X (y 0)) (some (at' X (y N)))).Nonempty := by
    refine optExists f _ n n X _ _ hf hn hX hI ⟨[at' X (y 0), at' X (y N)], ?_, rfl, by simp, ?_⟩
    · simpa using ⟨h0N, FreeCuts.below_mono X h0N.le⟩
    · simpa using ⟨at_mem h0I, at_mem hNI⟩
  have hP := piece_tail (V := mass f n) (I := Kind.tail.arm J) o1 b2 fun t ht => by
    have h1 : t ∈ Kind.tail.arm J := hz1.le.trans ht
    exact ⟨fun _ => hsub h1, fun _ => h1⟩
  have e1 := ext_part hf he o3 b4 hP
  -- from `z` to the start of the row
  have e2 := near_left he (u := z) (ε := 0) (ε' := E) (B := 0) (B' := E)
    (by obtain ⟨r, r1, -⟩ := hP; exact ⟨_, r, r1, rfl⟩) n1 take_first
    (hz.pass (at' X (y 0)) none hJ.le (by simp) fun _ => hu)
    (fun t ht => by
      rw [Rest.inside_same (I' := Icc z.1 z.1) t fun x hx =>
        ⟨fun h => ⟨Dense.part_ge ht.1 x hx, h⟩, fun h => h.2⟩, inside_point _ _ ht.1.chain]
      simp)
    fun t ht => by
      rw [Rest.inside_same (I' := Kind.tail.outside J z.1) t fun x hx =>
        ⟨fun h => ⟨hJ.ge.trans (Dense.part_ge ht.1 x hx), h⟩, fun h => h.2⟩]
      exact hz.list _ _ _ ht
  -- from infinity to the end of the row
  obtain ⟨u, B, hv⟩ := Cells.exists_left hy hM hs hN le_rfl
  have e3 := near_right he (u := u) n1 n2 (hv.take none (by simp) fun _ => hu) (hv.take_some le_rfl)
    (B := B + countIn (Ici (y N)) (draw n X) + 1) (B' := B)
    (fun t ht => by
      have h1 : (inside (Ici u.1) t : ℝ) ≤ inside (Icc u.1 (y N)) t + inside (Ici (y N)) t + 1 := by
        exact_mod_cast cover_Ici ht.1.chain hv.le
      have h2 : (inside (Ici (y N)) t : ℝ) ≤ countIn (Ici (y N)) (draw n X) :=
        Nat.cast_le.2 (inside_obs ht.1 ordConnected_Ici)
      linarith [hv.few _ _ _ ht])
    fun t ht => by
      rw [Rest.inside_same (I' := Icc u.1 (y N)) t fun x hx =>
        ⟨fun h => ⟨h, Dense.part_le ht.1 x hx⟩, fun h => h.1⟩]
      exact hv.few _ _ _ ht
  -- the other bins in the arm
  have e4 : (inside (Kind.tail.arm J) s' : ℝ) = inside (Icc (2 ^ J) z.1) s' + inside (Ici z.1) s' := by
    exact_mod_cast split_Ici o1.1.chain b2 hz1.le
  have e6 : (inside (Icc (2 ^ J) z.1) s' : ℝ) ≤ E := hz.core s' b1
  have e8 : (0 : ℝ) ≤ inside (Icc (2 ^ J) z.1) s' := Nat.cast_nonneg _
  have e9 := hv.cost
  have e10 := hv.nonneg
  have e11 : (0 : ℝ) ≤ countIn (Ici (y N)) (draw n X) := Nat.cast_nonneg _
  change |_ - ((ext (counts (mass f n) (Kind.tail.arm J) X (at' X (y 0))
    (some (at' X (y N)))) : ℕ) : ℝ)| ≤ _
  rw [abs_le] at b3 e1 e2 e3 ⊢
  constructor <;> linarith

end Arms

end TameBins.Edge.Err
