module

public import TameBins.EdgeParts
public import TameBins.EdgeDenseLists
import Mathlib.Tactic

/-!
# A cut at a fixed place in a row of cells

`rowCut`: the change of the least and the greatest count by a cut at the place `y i` is bounded by the
sizes of the cells next to `y i`, up to the first good cell on both sides.

On the left side there is a knot `u` that all best lists can take: it is in the first good cell, or it
is the left end of the row. There are few bins between `u` and `y i` (`LeftEnd`, `exists_left`). In the
same way there is a knot `v` on the right side (`RightEnd`, `exists_right`). So all three counts are
close to those of the lists to the left of `u` and to the right of `v` (`parts_near`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Edge.Cells
open FreeCuts (Knot below upto)
open Rest (inside)
open TameBins.Edge.Dense (Around length_eq)
open Parts (split join eq_cons eq_snoc length_append)

variable {V : ℝ → ℝ} {I : Set ℝ} {m N : ℕ} {X : Fin m → ℝ} {p q u v z : Knot} {e : Option Knot}
  {s t : List Knot} {G : Set ℕ} {M : ℕ → ℝ} {y : ℕ → ℝ} {B B' E ε ε' : ℝ} {ext : Set ℕ → ℕ}
  {S T : Set ℕ} {i j a b : ℕ}

/-! ### Extreme elements -/

theorem ext_near (he : ext = sInf ∨ ext = sSup) (hS : S.Nonempty) (hT : T.Nonempty)
    (bS : BddAbove S) (bT : BddAbove T) (h : Around S T ε) (h' : Around T S ε) :
    |(ext S : ℝ) - ext T| ≤ ε := by
  have := Around.ends h h' hS hT bS bT
  rcases he with rfl | rfl
  exacts [this.1, this.2]

theorem ext_add (he : ext = sInf ∨ ext = sSup) (hS : S.Nonempty) (hT : T.Nonempty)
    (bS : BddAbove S) (bT : BddAbove T) : ext (image2 (· + ·) S T) = ext S + ext T := by
  rcases he with rfl | rfl
  · refine le_antisymm (Nat.sInf_le (mem_image2_of_mem (Nat.sInf_mem hS) (Nat.sInf_mem hT))) ?_
    obtain ⟨a, ha, b, hb, h⟩ := Nat.sInf_mem (hS.image2 (f := (· + ·)) hT)
    exact h ▸ add_le_add (Nat.sInf_le ha) (Nat.sInf_le hb)
  · have h1 : ∀ k ∈ image2 (· + ·) S T, k ≤ sSup S + sSup T := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact add_le_add (le_csSup bS ha) (le_csSup bT hb)
    exact le_antisymm (csSup_le (hS.image2 hT) h1)
      (le_csSup ⟨_, h1⟩ (mem_image2_of_mem (Nat.sSup_mem hS bS) (Nat.sSup_mem hT bT)))

theorem counts_le (hk : a ∈ counts V I X p (some q)) : a ≤ m := by
  obtain ⟨s, hs, rfl⟩ := hk
  have hs := hs.1
  obtain ⟨t, rfl⟩ := eq_cons hs
  have h1 := Gap.seg_sum ((Parts.isSeg_iff rfl).2 hs)
  have h2 := List.length_le_sum_of_one_le _ (contents_pos (p :: t))
  have h3 := (hs.mem q (List.mem_of_getLast? (hs.last q rfl))).2.2.trans (FreeCuts.upto_le X _)
  omega

theorem counts_bdd : BddAbove (counts V I X p (some q)) := ⟨m, fun _ => counts_le⟩

theorem counts_self (hp : p ∈ Gap.knots I X) : counts V I X p (some p) = {0} := by
  have h {s} (hs : IsPart I X p (some p) s) : s = [p] := by
    obtain ⟨t, rfl⟩ := eq_cons hs
    cases t with
    | nil => rfl
    | cons z t =>
      have h1 := List.pairwise_cons.1 (Rest.steps_iff.1 hs.chain)
      have h2 : p ∈ z :: t := List.mem_of_getLast? (by simpa using hs.last p rfl)
      exact absurd (h1.1 p h2).1 (lt_irrefl _)
  have h1 : IsPart I X p (some p) [p] := ⟨by simp, rfl, by simp, by simpa using hp⟩
  ext k
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [h hs.1]; rfl
  · rintro rfl
    exact ⟨[p], ⟨h1, fun s hs => by rw [h hs]⟩, rfl⟩

/-! ### Lists through two knots -/

theorem glue (h : Opt V I X p e s) (hz : z ∈ s) {s₁ s₂ : List Knot} (h1 : Opt V I X p (some z) s₁)
    (h2 : Opt V I X z e s₂) : ∃ t, Opt V I X p e t ∧ z ∈ t ∧
      (contents t).length = (contents s₁).length + (contents s₂).length := by
  obtain ⟨a, rfl⟩ := eq_snoc h1.1
  obtain ⟨b, rfl⟩ := eq_cons h2.1
  exact ⟨_, join h hz h1 h2, by simp, length_append ..⟩

theorem cut (h : Opt V I X p e s) (hz : z ∈ s) : ∃ s₁ s₂, Opt V I X p (some z) s₁ ∧
    Opt V I X z e s₂ ∧ (contents s).length = (contents s₁).length + (contents s₂).length := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hz
  exact ⟨_, _, (split h).1, (split h).2, length_append ..⟩

/-- All best lists can take the knot `z`, and the number of bins changes by at most `ε`. -/
def Take (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (p : Knot) (e : Option Knot) (z : Knot) (ε : ℝ) :
    Prop := ∀ s, Opt V I X p e s → ∃ s', Opt V I X p e s' ∧ z ∈ s' ∧
  |((contents s').length : ℝ) - (contents s).length| ≤ ε

theorem take_first : Take V I X p e p 0 := fun s hs =>
  ⟨s, hs, List.mem_of_head? hs.1.first, by simp⟩

theorem take_last : Take V I X p (some q) q 0 := fun s hs =>
  ⟨s, hs, List.mem_of_getLast? (hs.1.last q rfl), by simp⟩

theorem Take.mono (h : Take V I X p e z ε) (hε : ε ≤ ε') : Take V I X p e z ε' := fun s hs => by
  obtain ⟨s', h1, h2, h3⟩ := h s hs
  exact ⟨s', h1, h2, h3.trans hε⟩

/-- If best lists from `p` to `q` can take the knots `u` and `v`, with few bins between them, then
their count is nearly that of the parts to the left of `u` and to the right of `v`. -/
theorem parts_near (he : ext = sInf ∨ ext = sSup) (hne : (counts V I X p (some q)).Nonempty)
    (hu : Take V I X p (some q) u ε) (hv : Take V I X u (some q) v ε')
    (hE : ∀ s, Opt V I X u (some v) s → ((contents s).length : ℝ) ≤ E) :
    |(ext (counts V I X p (some q)) : ℝ) - ext (counts V I X p (some u)) -
      ext (counts V I X v (some q))| ≤ ε + ε' + E := by
  have key {s} (hs : Opt V I X p (some q) s) : ∃ s' s₁ s₂ s₃ s₄, Opt V I X p (some q) s' ∧ u ∈ s' ∧
      Opt V I X u (some q) s₄ ∧ v ∈ s₄ ∧ Opt V I X p (some u) s₁ ∧ Opt V I X u (some v) s₂ ∧
      Opt V I X v (some q) s₃ ∧ |((contents s).length : ℝ) - ((contents s₁).length +
        (contents s₃).length : ℕ)| ≤ ε + ε' + E := by
    obtain ⟨s', a1, a2, a3⟩ := hu s hs
    obtain ⟨s₁, r, b1, b2, b3⟩ := cut a1 a2
    obtain ⟨r', c1, c2, c3⟩ := hv r b2
    obtain ⟨s₂, s₃, d1, d2, d3⟩ := cut c1 c2
    refine ⟨s', s₁, s₂, s₃, r', a1, a2, c1, c2, b1, d1, d2, ?_⟩
    have h1 := hE _ d1
    have h2 : (0 : ℝ) ≤ (contents s₂).length := Nat.cast_nonneg _
    rw [b3] at a3
    rw [d3] at c3
    push_cast at a3 c3 ⊢
    rw [abs_le] at a3 c3 ⊢
    constructor <;> linarith
  obtain ⟨-, s, hs, -⟩ := id hne
  obtain ⟨s', s₁, s₂, s₃, r, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key hs
  have h0 : 0 ≤ ε + ε' := by
    obtain ⟨_, -, -, k1⟩ := hu s hs
    obtain ⟨_, -, -, k2⟩ := hv r a3
    linarith [(abs_nonneg _).trans k1, (abs_nonneg _).trans k2]
  have n1 : (counts V I X p (some u)).Nonempty := ⟨_, s₁, a5, rfl⟩
  have n2 : (counts V I X v (some q)).Nonempty := ⟨_, s₃, a7, rfl⟩
  have e1 := ext_add he n1 n2 counts_bdd counts_bdd
  rw [sub_sub, ← Nat.cast_add, ← e1]
  refine ext_near he hne (n1.image2 n2) counts_bdd ⟨m + m, ?_⟩ ?_ ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (counts_le ha) (counts_le hb)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, t₁, -, t₃, -, -, -, -, -, b1, -, b2, b3⟩ := key hs
    exact ⟨_, ⟨_, ⟨t₁, b1, rfl⟩, _, ⟨t₃, b2, rfl⟩, rfl⟩, b3⟩
  · rintro _ ⟨_, ⟨t₁, b1, rfl⟩, _, ⟨t₃, b2, rfl⟩, rfl⟩
    obtain ⟨r', c1, -, c3⟩ := glue a3 a4 a6 b2
    obtain ⟨t, d1, -, d3⟩ := glue a1 a2 b1 c1
    refine ⟨_, ⟨t, d1, rfl⟩, ?_⟩
    have h1 := hE _ a6
    have h2 : (0 : ℝ) ≤ (contents s₂).length := Nat.cast_nonneg _
    rw [d3, c3]
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-! ### The cells next to the cut -/

/-- The knot at the place `x` with the left count. -/
def at' (X : Fin m → ℝ) (x : ℝ) : Knot := (x, below X x)

/-- The part of the bound that belongs to the cells in `[a,b)`. -/
def cost (G : Set ℕ) (M : ℕ → ℝ) (i a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico a b, open Classical in if Clear G i j then M j + 1 else 0

/-- A knot `u` to the left of `y i`. -/
structure LeftEnd (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (G : Set ℕ) (M : ℕ → ℝ) (y : ℕ → ℝ)
    (a i : ℕ) (u : Knot) (B : ℝ) : Prop where
  le : u.1 ≤ y i
  nonneg : 0 ≤ B
  take : ∀ e, (∀ q ∈ e, y i ≤ q.1) → (e = none → ¬ BddAbove I) → Take V I X (at' X (y a)) e u B
  few : ∀ p e s, Opt V I X p e s → (inside (Icc u.1 (y i)) s : ℝ) ≤ B
  cost : B + 1 ≤ cost G M i a i

theorem LeftEnd.take_some (h : LeftEnd V I X G M y a i u B) (hq : y i ≤ q.1) :
    Take V I X (at' X (y a)) (some q) u B :=
  h.take _ (fun r hr => by cases hr; exact hq) (by simp)

/-- A knot `v` to the right of `y i`. -/
structure RightEnd (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (G : Set ℕ) (M : ℕ → ℝ) (y : ℕ → ℝ)
    (b i : ℕ) (v : Knot) (B : ℝ) : Prop where
  le : y i ≤ v.1
  nonneg : 0 ≤ B
  take : ∀ p : Knot, p.1 ≤ y i → Take V I X p (some (at' X (y b))) v B
  few : ∀ p e s, Opt V I X p e s → (inside (Icc (y i) v.1) s : ℝ) ≤ B
  cost : B + 1 ≤ cost G M i i b

theorem few_add {x x₁ x₂ : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂)
    (a1 : ∀ p e s, Opt V I X p e s → (inside (Icc x₁ x) s : ℝ) ≤ B)
    (a2 : ∀ p e s, Opt V I X p e s → (inside (Icc x x₂) s : ℝ) ≤ B') :
    ∀ p e s, Opt V I X p e s → (inside (Icc x₁ x₂) s : ℝ) ≤ B + B' + 1 := fun p e s hs => by
  have h3 : (inside (Icc x₁ x₂) s : ℝ) ≤ inside (Icc x₁ x) s + inside (Icc x x₂) s + 1 := by
    exact_mod_cast Dense.inside_cover hs.1.chain h1 h2
  linarith [a1 p e s hs, a2 p e s hs]

theorem cost_nonneg_term (hM : ∀ j < N, 0 ≤ M j) (hj : j < N) :
    0 ≤ (open Classical in if Clear G i j then M j + 1 else 0) := by
  split_ifs
  exacts [by linarith [hM j hj], le_rfl]

theorem exists_left (hy : ∀ j < N, y j < y (j + 1)) (hM : ∀ j < N, 0 ≤ M j)
    (hs : ∀ j < N, Site V I X (y j) (y (j + 1)) (j ∈ G) (M j)) {a i : ℕ} (hai : a < i) :
    i ≤ N → ∃ u B, LeftEnd V I X G M y a i u B := by
  classical
  have mono := strictMonoOn_of_lt_succ (f := y) (s := Iic N) ordConnected_Iic
    fun j _ _ h => hy j (Nat.lt_of_succ_le h)
  induction i, hai using Nat.le_induction with
  | base =>
    intro hN
    have hM0 := hM a hN
    have e1 : cost G M (a + 1) a (a + 1) = M a + 1 := by
      simp only [cost, Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact ite_eq_left ⟨fun k _ _ => by omega, fun k _ _ => by omega⟩
    by_cases hg : a ∈ G
    · obtain ⟨z, -, z', -, -, h2, h3, h4⟩ := (hs a hN).shared hg
      exact ⟨z', M a, h2.2.le, hM0, fun e hq hu => (h3 _ e le_rfl hq hu).2,
        fun p e s hs => (h4 p e s hs).2, e1.ge⟩
    · exact ⟨at' X (y a), M a, (hy a hN).le, hM0, fun _ _ _ => take_first.mono hM0,
        (hs a hN).all hg, e1.ge⟩
  | succ i hai ih =>
    intro hN
    have hM0 := hM i hN
    have hm : ∀ j ∈ Finset.Ico a (i + 1), 0 ≤ if Clear G (i + 1) j then M j + 1 else 0 :=
      fun j hj => cost_nonneg_term hM (by have := (Finset.mem_Ico.1 hj).2; omega)
    have hi : Clear G (i + 1) i := ⟨fun k _ _ => by omega, fun k _ _ => by omega⟩
    by_cases hg : i ∈ G
    · obtain ⟨z, -, z', -, -, h2, h3, h4⟩ := (hs i hN).shared hg
      refine ⟨z', M i, h2.2.le, hM0, fun e hq hu => ?_, fun p e s hs => (h4 p e s hs).2, ?_⟩
      · exact (h3 (at' X (y a)) e (mono.monotoneOn (by simp; omega) (by simp; omega)
          (by omega : a ≤ i)) hq hu).2
      · have := Finset.single_le_sum hm (Finset.mem_Ico.2 ⟨(by omega : a ≤ i), Nat.lt_succ_self i⟩)
        rwa [ite_eq_left hi] at this
    · obtain ⟨u, B, h⟩ := ih (by omega)
      have h1 := hy i hN
      refine ⟨u, B + M i + 1, h.le.trans h1.le, by linarith [h.nonneg], fun e hq hu =>
        (h.take e (fun q hq' => h1.le.trans (hq q hq')) hu).mono (by linarith), few_add h.le h1.le h.few ((hs i hN).all hg), ?_⟩
      have h2 : cost G M i a i ≤ ∑ j ∈ Finset.Ico a i, if Clear G (i + 1) j then M j + 1 else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_Ico.1 hj
        have h3 := hM j (by omega)
        by_cases hc : Clear G i j
        · have : Clear G (i + 1) j := ⟨fun k _ _ => by omega, fun k k1 k2 => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 k2 with k2 | rfl
            exacts [hc.2 k k1 k2, hg]⟩
          rw [ite_eq_left hc, ite_eq_left this]
        · rw [ite_eq_right hc]
          split_ifs <;> linarith
      have h4 : cost G M (i + 1) a (i + 1) = (∑ j ∈ Finset.Ico a i,
          if Clear G (i + 1) j then M j + 1 else 0) + (M i + 1) := by
        rw [cost, Finset.sum_Ico_succ_top (by omega : a ≤ i), ite_eq_left hi]
      linarith [h.cost]

theorem exists_right (hy : ∀ j < N, y j < y (j + 1)) (hM : ∀ j < N, 0 ≤ M j)
    (hs : ∀ j < N, Site V I X (y j) (y (j + 1)) (j ∈ G) (M j)) {b : ℕ} (hb : b ≤ N) (k : ℕ) :
    ∀ i, i + (k + 1) = b → ∃ v B, RightEnd V I X G M y b i v B := by
  classical
  have mono := strictMonoOn_of_lt_succ (f := y) (s := Iic N) ordConnected_Iic
    fun j _ _ h => hy j (Nat.lt_of_succ_le h)
  induction k with
  | zero =>
    rintro i rfl
    have hN : i < N := by omega
    have hM0 := hM i hN
    have e1 : cost G M i i (i + 1) = M i + 1 := by
      simp only [cost, Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact ite_eq_left ⟨fun k _ _ => by omega, fun k _ _ => by omega⟩
    by_cases hg : i ∈ G
    · obtain ⟨z, -, z', -, h1, -, h3, h4⟩ := (hs i hN).shared hg
      refine ⟨z, M i, h1.1.le, hM0, fun p hp => ?_, fun p e s hs => (h4 p e s hs).1, e1.ge⟩
      exact (h3 _ (some _) hp (fun r hr => by cases hr; exact le_rfl) (by simp)).1
    · exact ⟨at' X (y (i + 1)), M i, (hy i hN).le, hM0, fun q _ => take_last.mono hM0,
        (hs i hN).all hg, e1.ge⟩
  | succ k ih =>
    rintro i rfl
    have hN : i < N := by omega
    have hM0 := hM i hN
    have hm : ∀ j ∈ Finset.Ico i (i + (k + 1 + 1)), 0 ≤ if Clear G i j then M j + 1 else 0 :=
      fun j hj => cost_nonneg_term hM (by have := (Finset.mem_Ico.1 hj).2; omega)
    have hi : Clear G i i := ⟨fun k _ _ => by omega, fun k _ _ => by omega⟩
    by_cases hg : i ∈ G
    · obtain ⟨z, -, z', -, h1, -, h3, h4⟩ := (hs i hN).shared hg
      refine ⟨z, M i, h1.1.le, hM0, fun p hp => ?_, fun p e s hs => (h4 p e s hs).1, ?_⟩
      · exact (h3 p (some _) hp (fun r hr => by
          cases hr
          exact mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)) (by simp)).1
      · have := Finset.single_le_sum hm (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        rwa [ite_eq_left hi] at this
    · obtain ⟨v, B, h⟩ := ih (i + 1) (by omega)
      have h1 := hy i hN
      refine ⟨v, M i + B + 1, h1.le.trans h.le, by linarith [h.nonneg], fun p hp =>
        (h.take p (hp.trans h1.le)).mono (by linarith), few_add h1.le h.le ((hs i hN).all hg) h.few, ?_⟩
      have h2 : cost G M (i + 1) (i + 1) (i + (k + 1 + 1)) ≤
          ∑ j ∈ Finset.Ico (i + 1) (i + (k + 1 + 1)), if Clear G i j then M j + 1 else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_Ico.1 hj
        have h3 := hM j (by omega)
        by_cases hc : Clear G (i + 1) j
        · have : Clear G i j := ⟨fun k k1 k2 => by
            rcases k1.eq_or_lt with rfl | k1
            exacts [hg, hc.1 k k1 k2], fun k _ _ => by omega⟩
          rw [ite_eq_left hc, ite_eq_left this]
        · rw [ite_eq_right hc]
          split_ifs <;> linarith
      have h4 : cost G M i i (i + (k + 1 + 1)) = (M i + 1) +
          ∑ j ∈ Finset.Ico (i + 1) (i + (k + 1 + 1)), if Clear G i j then M j + 1 else 0 := by
        rw [cost, Finset.sum_eq_sum_Ico_succ_bot (by omega), ite_eq_left hi]
      linarith [h.cost]

/-- **A cut at a fixed place changes the count only near this place.** -/
theorem _root_.TameBins.Edge.rowCut : RowCut := by
  intro f I n m X N y G M ext hf hn hX hI _ he hmem hy hM hs a i b hai hib hb
  have mono := strictMonoOn_of_lt_succ (f := y) (s := Iic N) ordConnected_Iic
    fun j _ _ h => hy j (Nat.lt_of_succ_le h)
  have hk {j} (hj : j ≤ N) : at' X (y j) ∈ Gap.knots I X :=
    ⟨hmem j hj, le_rfl, FreeCuts.below_le_upto X _⟩
  have hne {j k} (hjk : j < k) (hk' : k ≤ N) :
      (counts (mass f n) I X (at' X (y j)) (some (at' X (y k)))).Nonempty := by
    have h1 := mono (show j ∈ Iic N by simp; omega) (show k ∈ Iic N by simpa) hjk
    refine optExists f I n m X _ _ hf hn hX hI ⟨[at' X (y j), at' X (y k)], ?_, rfl, by simp, ?_⟩
    · simpa using ⟨h1, FreeCuts.below_mono X h1.le⟩
    · simpa using ⟨hk (by omega), hk hk'⟩
  have h0 {j} (hj : j ≤ N) : ext (counts (mass f n) I X (at' X (y j)) (some (at' X (y j)))) = 0 := by
    rw [counts_self (hk hj)]
    rcases he with rfl | rfl <;> simp
  change |(ext (counts (mass f n) I X (at' X (y a)) (some (at' X (y b)))) : ℝ) -
    ext (counts (mass f n) I X (at' X (y a)) (some (at' X (y i)))) -
    ext (counts (mass f n) I X (at' X (y i)) (some (at' X (y b))))| ≤ 4 * cost G M i a b
  have hc : 0 ≤ cost G M i a b := Finset.sum_nonneg fun j hj =>
    cost_nonneg_term hM (by have := (Finset.mem_Ico.1 hj).2; omega)
  rcases hai.eq_or_lt with rfl | hai
  · rw [h0 (by omega)]; simpa using hc
  rcases hib.eq_or_lt with rfl | hib
  · rw [h0 hb]; simpa using hc
  obtain ⟨u, B, hu⟩ := exists_left hy hM hs hai (by omega)
  obtain ⟨v, B', hv⟩ := exists_right hy hM hs hb (b - i - 1) i (by omega)
  have len {p q : Knot} {s} (hs : Opt (mass f n) I X p (some q) s) :
      ((contents s).length : ℝ) = inside (Icc p.1 q.1) s := by
    rw [length_eq, Dense.all_Icc hs.1 le_rfl le_rfl]
  have k1 := parts_near he (hne (hai.trans hib) hb)
    (hu.take_some (mono.monotoneOn (by simp; omega) (by simpa) hib.le)) (hv.take u hu.le)
    fun s hs => (len hs).trans_le (few_add hu.le hv.le hu.few hv.few _ _ s hs)
  have k2 := parts_near he (hne hai (by omega)) (hu.take_some le_rfl) take_last
    fun s hs => (len hs).trans_le (hu.few _ _ s hs)
  have k3 := parts_near he (hne hib hb) take_first (hv.take _ le_rfl)
    fun s hs => (len hs).trans_le (hv.few _ _ s hs)
  rw [h0 (by omega)] at k2 k3
  have k4 : cost G M i a b = cost G M i a i + cost G M i i b :=
    (Finset.sum_Ico_consecutive _ hai.le hib.le).symm
  have := hu.cost
  have := hv.cost
  rw [abs_le] at *
  push_cast at k2 k3
  constructor <;> linarith

end TameBins.Edge.Cells
