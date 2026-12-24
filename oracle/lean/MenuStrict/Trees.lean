module

public import CountGap.UpTree
import Mathlib.Tactic

/-! # Trees that may use a cut only in some places

`Ok a T u v`: every cut of the tree T on [u,v] is allowed, where `a s u v` says that the node [u,v]
may be cut at the fraction s. The lemmas here bound the cost of a tree from below: by one knot at a
large value of the path (`cost_left`, `cost_right`), and by gaps without knots (`cost_gaps`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

variable {S : Finset ℝ}

/-- Every cut of T on [u,v] is allowed. -/
def Ok (a : ℝ → ℝ → ℝ → Prop) : Shape S → ℝ → ℝ → Prop
  | .leaf, _, _ => True
  | .fork p L R, u, v => a p.val u v ∧ Ok a L u (u+p.val*(v-u)) ∧ Ok a R (u+p.val*(v-u)) v

theorem Ok.mono {a a' : ℝ → ℝ → ℝ → Prop} (h : ∀ s u v, a s u v → a' s u v) {T : Shape S} {u v : ℝ}
    (hT : Ok a T u v) : Ok a' T u v := by
  induction T generalizing u v with
  | leaf => trivial
  | fork p L R ih jh => exact ⟨h _ _ _ hT.1, ih hT.2.1, jh hT.2.2⟩

/-- P holds for all inner knots. -/
def All (P : ℝ → Prop) (T : Shape S) (u v : ℝ) : Prop := ∀ t ∈ knots T u v, P t

theorem all_fork {P : ℝ → Prop} {p : S} {L R : Shape S} {u v : ℝ} :
    All P (.fork p L R) u v ↔
      All P L u (u+p.val*(v-u)) ∧ P (u+p.val*(v-u)) ∧ All P R (u+p.val*(v-u)) v := by
  simp only [All, knots, List.mem_append, List.mem_cons]
  constructor
  · intro h
    exact ⟨fun t ht => h t (.inl ht), h _ (.inr (.inl rfl)), fun t ht => h t (.inr (.inr ht))⟩
  · rintro ⟨h1, h2, h3⟩ t (ht | rfl | ht)
    exacts [h1 t ht, h2, h3 t ht]

theorem All.mono {P Q : ℝ → Prop} {T : Shape S} {u v : ℝ} (h : All P T u v)
    (hPQ : ∀ t, P t → Q t) : All Q T u v := fun t ht => hPQ t (h t ht)

/-- The cut of a node. -/
theorem cut_in {s u v : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (h : u < v) : u < u+s*(v-u) ∧ u+s*(v-u) < v := by
  have h1 := sub_pos.2 h
  constructor
  · linarith [mul_pos hs.1 h1]
  · linarith [mul_lt_of_lt_one_left h1 hs.2]

section
variable (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {B : ℝ → ℝ}
include hs

theorem knots_in (T : Shape S) {u v : ℝ} (h : u < v) : All (fun t => u < t ∧ t < v) T u v :=
  fun t ht => (knots_sorted hs T h).2 t ht

omit hs in
theorem bin_nonneg {u v : ℝ} (h : u < v) : 0 ≤ binCost B u v := by
  have := sub_pos.2 h
  unfold binCost; positivity

theorem cost_nonneg (T : Shape S) {u v : ℝ} (h : u < v) : 0 ≤ treeCost B T u v := by
  induction T generalizing u v with
  | leaf => rw [treeCost_leaf]; exact bin_nonneg h
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs p p.2) h
    rw [treeCost_fork]
    exact add_nonneg (ih h1) (jh h2)

omit hs in
/-- Two increments. -/
theorem two_inc {u z v : ℝ} (h1 : u < z) (h2 : z < v) :
    (B v - B u)^2/(v-u) ≤ (B z - B u)^2/(z-u) + (B v - B z)^2/(v-z) := by
  have ha := sub_pos.2 h1
  have hb := sub_pos.2 h2
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by linarith) (by positivity)]
  have e : (((B z - B u)^2*(v-z) + (z-u)*(B v - B z)^2)*(v-u)) - (B v - B u)^2*((z-u)*(v-z)) =
      ((B z - B u)*(v-z) - (B v - B z)*(z-u))^2 := by ring
  linarith [sq_nonneg ((B z - B u)*(v-z) - (B v - B z)*(z-u))]

/-- The cost is at least that of the increment between the ends. -/
theorem cost_ends (T : Shape S) {u v : ℝ} (h : u < v) : (B v - B u)^2/(v-u) ≤ treeCost B T u v := by
  induction T generalizing u v with
  | leaf =>
    have := sub_pos.2 h
    rw [treeCost_leaf, binCost]
    exact le_add_of_nonneg_left (by positivity)
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs p p.2) h
    rw [treeCost_fork]
    exact (two_inc h1 h2).trans (add_le_add (ih h1) (jh h2))

theorem cost_left (T : Shape S) {u v t : ℝ} (h : u < v) (ht : t ∈ knots T u v) :
    (B t - B u)^2/(t-u) ≤ treeCost B T u v := by
  induction T generalizing u v with
  | leaf => simp [knots] at ht
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs p p.2) h
    rw [treeCost_fork]
    rw [knots, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact (ih h1 ht).trans (le_add_of_nonneg_right (cost_nonneg hs R h2))
    · exact (cost_ends hs L h1).trans (le_add_of_nonneg_right (cost_nonneg hs R h2))
    · exact (two_inc h1 (knots_in hs R h2 t ht).1).trans
        (add_le_add (cost_ends hs L h1) (jh h2 ht))

theorem cost_right (T : Shape S) {u v t : ℝ} (h : u < v) (ht : t ∈ knots T u v) :
    (B v - B t)^2/(v-t) ≤ treeCost B T u v := by
  induction T generalizing u v with
  | leaf => simp [knots] at ht
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs p p.2) h
    rw [treeCost_fork]
    rw [knots, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact (two_inc (knots_in hs L h1 t ht).2 h2).trans
        (add_le_add (ih h1 ht) (cost_ends hs R h2))
    · exact (cost_ends hs R h2).trans (le_add_of_nonneg_left (cost_nonneg hs L h1))
    · exact (jh h2 ht).trans (le_add_of_nonneg_left (cost_nonneg hs L h1))

end

/-- The bias of the gap [c,d] if it lies in [u,v]. -/
def gapIn (c d u v : ℝ) : ℝ := by
  classical exact if u ≤ c ∧ d ≤ v then (d-c)^3/12 else 0

theorem gapIn_cut {c d u v z : ℝ} (hcd : c < d) (hz : z ≤ c ∨ d ≤ z) :
    gapIn c d u v ≤ gapIn c d u z + gapIn c d z v := by
  have h0 : 0 ≤ (d-c)^3/12 := by have := sub_pos.2 hcd; positivity
  unfold gapIn
  split_ifs with a b e e <;> try linarith
  rcases hz with hz | hz
  · exact absurd ⟨hz, a.2⟩ e
  · exact absurd ⟨a.1, hz⟩ b

/-- Not in one of the three gaps. -/
def Off (c d : Fin 3 → ℝ) (t : ℝ) : Prop := ∀ i, t ≤ c i ∨ d i ≤ t

/-- **Gaps without knots** cost at least their bias. -/
theorem cost_gaps (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {B : ℝ → ℝ} {c d : Fin 3 → ℝ}
    (hcd : ∀ i, c i < d i) (h01 : d 0 ≤ c 1) (h12 : d 1 ≤ c 2) (T : Shape S) {u v : ℝ} (h : u < v)
    (hT : All (Off c d) T u v) : ∑ i, gapIn (c i) (d i) u v ≤ treeCost B T u v := by
  induction T generalizing u v with
  | leaf =>
    rw [treeCost_leaf, binCost]
    have h0 := sub_pos.2 h
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have a (i) := sub_pos.2 (hcd i)
    have key : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z ≤ w →
        x^3/12+y^3/12+z^3/12 ≤ w^3/12 := by
      intro x y z w hx hy hz hw
      have h1 : (x+y+z)^3 ≤ w^3 := pow_le_pow_left₀ (by positivity) hw 3
      have h2 : x^3+y^3+z^3 ≤ (x+y+z)^3 := by
        have : (x+y+z)^3 - (x^3+y^3+z^3) = 3*(x+y)*(y+z)*(z+x) := by ring
        have : 0 ≤ 3*(x+y)*(y+z)*(z+x) := by positivity
        linarith
      linarith
    have g (i) : gapIn (c i) (d i) u v = (if u ≤ c i ∧ d i ≤ v then d i - c i else 0)^3/12 := by
      classical
      unfold gapIn; split_ifs <;> simp
    rw [Fin.sum_univ_three, g, g, g]
    have a0 := a 0; have a1 := a 1; have a2 := a 2
    refine key _ _ _ _ ?_ ?_ ?_ ?_ <;> split_ifs <;> linarith
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs p p.2) h
    obtain ⟨a1, a2, a3⟩ := all_fork.1 hT
    rw [treeCost_fork]
    refine le_trans ?_ (add_le_add (ih h1 a1) (jh h2 a3))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => gapIn_cut (hcd i) (a2 i)

/-- Trees that see the same values have the same cost. -/
theorem cost_congr {B B' : ℝ → ℝ} (T : Shape S) {u v : ℝ} (hu : B u = B' u) (hv : B v = B' v)
    (h : All (fun t => B t = B' t) T u v) : treeCost B T u v = treeCost B' T u v := by
  induction T generalizing u v with
  | leaf => rw [treeCost_leaf, treeCost_leaf, binCost, binCost, hu, hv]
  | fork p L R ih jh =>
    obtain ⟨a1, a2, a3⟩ := all_fork.1 h
    rw [treeCost_fork, treeCost_fork, ih hu a2 a1, jh a2 hv a3]

end OracleCount.MenuStrict
