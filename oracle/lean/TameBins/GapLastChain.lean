module

public import TameBins.GapLastChainRoot
public import TameBins.GapSeg
import Mathlib.Tactic

/-!
# The least loss for given contents

`chainLeast : ChainLeast` (Lemma 6 of `oracle/notes/gap-critical-lean.md`). A list without a force is
the chain of its energy at the right end (`Prim.stationary`). By induction on the contents there is a
chain between any two places, and its loss is the least one (`Prim.best`): the loss as a function of
the first inner knot falls before the knot of the chain and grows after it (`valley`).
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)
open FreeCuts (Knot loss binLoss height mean)

variable {k : Kind} {f F : ℝ → ℝ} {R a b E : ℝ} {n j m : ℕ} {c : List ℕ} {s : List Knot}

/-- The contents divided by `n`. -/
def rel (n : ℕ) (c : List ℕ) : List ℝ := c.map fun j : ℕ => (j : ℝ) / n

/-- The list of the knots of a chain. -/
def build (k : Kind) (f F : ℝ → ℝ) (R : ℝ) (n : ℕ) : List ℕ → ℕ → ℝ × ℝ → List Knot
  | [], m, z => [(z.1, m)]
  | j :: c, m, z => ((state k f F R (rel n (j :: c)) z).1, m) :: build k f F R n c (m + j) z

theorem rel_pos (hn : 0 < n) (hc : ∀ j ∈ c, 0 < j) : ∀ κ ∈ rel n c, 0 < κ := by
  intro κ hκ
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hκ
  have : (0 : ℝ) < j := by exact_mod_cast hc j hj
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-! ## Lists and their contents -/

theorem isList_nil : IsList [] a b m s ↔ a = b ∧ s = [(a, m)] := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1.first
    cases t with
    | nil =>
      have := h1.last
      simp only [List.getLast?_singleton, Option.some_inj, Prod.mk.injEq] at this
      exact ⟨this.1, rfl⟩
    | cons z t => simp [jumps] at h2
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simpa using! Gap.seg_one (mem_univ (a, m)), rfl⟩

theorem isList_cons : IsList (j :: c) a b m s ↔
    ∃ x t, a < x ∧ IsList c x b (m + j) t ∧ s = (a, m) :: t := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1.first
    cases t with
    | nil => simp [jumps] at h2
    | cons z t =>
      have h3 := (List.isChain_cons_cons.1 h1.chain).1
      simp only [jumps, List.cons.injEq] at h2
      have h4 : z = (z.1, m + j) := Prod.ext rfl (by have := h3.2; simp only at this; omega)
      refine ⟨z.1, z :: t, h3.1, ⟨?_, h2.2⟩, rfl⟩
      have h5 := Gap.seg_tail h1
      rw [List.sum_cons, ← add_assoc] at h5
      rwa [← h4]
  · rintro ⟨x, t, h1, ⟨h2, h3⟩, rfl⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2.first
    refine ⟨?_, by simp [jumps, h3]⟩
    rw [List.sum_cons, ← add_assoc]
    exact Gap.seg_cons h2 (mem_univ _) h1 (Nat.le_add_right _ _)

theorem isList_le (h : IsList c a b m s) : a ≤ b := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.1.first
  exact (Gap.seg_le h.1).1

theorem isList_lt (hc : c ≠ []) (h : IsList c a b m s) : a < b := by
  cases c with
  | nil => exact absurd rfl hc
  | cons j c =>
    obtain ⟨x, t, h1, h2, -⟩ := isList_cons.1 h
    exact h1.trans_le (isList_le h2)

theorem isList_head (h : IsList c a b m s) : ∃ t, s = (a, m) :: t :=
  List.head?_eq_some_iff.1 h.1.first

/-! ## Losses -/

theorem exists_prim (h : Near k f R) : ∃ F, Prim k f F R := by
  obtain ⟨x₁, h1⟩ : (zone R k).Nonempty := by
    cases k
    exacts [nonempty_Ioo.2 h.R_pos, nonempty_Ioi]
  have hc : ContinuousOn f (zone R k) := h.anal.continuousOn
  refine ⟨fun x => ∫ t in x₁..x, f t, h, fun x hx => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono ((ordConnected_zone R k).uIcc_subset h1 hx)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_zone x hx) (h.anal x hx).continuousAt

namespace Prim
variable (h : Prim k f F R)
include h

theorem integral (ha : a ∈ zone R k) (hb : b ∈ zone R k) : ∫ x in a..b, f x = F b - F a := by
  have hs := (ordConnected_zone R k).uIcc_subset ha hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => h.der x (hs hx))
    (h.near.anal.continuousOn.mono hs).intervalIntegrable

theorem binLoss_eq (hn : 0 < n) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    binLoss f n (a, m) (b, m + j) = cost F (j / n) a b := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := (sub_pos.2 hab).ne'
  simp only [binLoss, height, h.integral ha hb, cost, av]
  push_cast
  field_simp
  ring

theorem edge_eq (hn : 0 < n) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    Rigid.edge f n (a, m) (b, m + j) a = El f F (j / n) a b ∧
    Rigid.edge f n (a, m) (b, m + j) b = Er f F (j / n) a b := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := (sub_pos.2 hab).ne'
  constructor <;>
  · simp only [Rigid.edge, height, mean, h.integral ha hb, El, Er, ht, av]
    push_cast
    field_simp
    ring

/-! ## Lists without a force -/

theorem build_spec (hn : 0 < n) : ∀ {c : List ℕ}, (∀ j ∈ c, 0 < j) → ∀ {m},
    (b, E) ∈ dom k f F R (rel n c) →
    IsList c (state k f F R (rel n c) (b, E)).1 b m (build k f F R n c m (b, E)) ∧
      loss f n (build k f F R n c m (b, E)) = total k f F R (rel n c) (b, E)
  | [], _, m, _ => ⟨isList_nil.2 ⟨rfl, rfl⟩, rfl⟩
  | j :: c, hc, m, hz => by
    have hc' := fun x hx => hc x (List.mem_cons_of_mem j hx)
    obtain ⟨h1, h2⟩ := build_spec hn hc' (m := m + j) hz.1
    obtain ⟨s1, s2, s3⟩ := root_spec hz.2
    refine ⟨isList_cons.2 ⟨_, _, s2, h1, rfl⟩, ?_⟩
    obtain ⟨t, ht⟩ := isList_head h1
    rw [build, ht, loss, ← ht, h2]
    exact congrArg (· + _) (h.binLoss_eq hn s1 hz.2.1 s2)

theorem stationary (hn : 0 < n) (hb : b ∈ zone R k) : ∀ {c : List ℕ}, c ≠ [] → (∀ j ∈ c, 0 < j) →
    ∀ {a m s}, a ∈ zone R k → IsList c a b m s → Rigid.Stationary f n s →
    ∃ E, (b, E) ∈ dom k f F R (rel n c) ∧ s = build k f F R n c m (b, E) ∧
      (state k f F R (rel n c) (b, E)).1 = a ∧
      ∀ p z t, s = p :: z :: t → (state k f F R (rel n c) (b, E)).2 = Rigid.edge f n p z p.1
  | [], h0, _, _, _, _, _, _, _ => absurd rfl h0
  | [j], _, hc, a, m, s, ha, hs, _ => by
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    obtain ⟨rfl, rfl⟩ := isList_nil.1 h2
    have hκ := rel_pos hn hc (j / n) (by simp [rel])
    have hr := h.root_eq hκ hb ha h1 rfl
    refine ⟨Er f F (j / n) a x, ⟨hb, hb, a, ha, h1, rfl⟩, ?_, hr, ?_⟩
    · simp only [build, rel, List.map_cons, List.map_nil, state, step, hr]
    · intro p z t e
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      rw [(h.edge_eq hn ha hb h1).1]
      simp only [rel, List.map_cons, List.map_nil, state, step, hr]
  | j :: i :: c, _, hc, a, m, s, ha, hs, hst => by
    have hc' := fun x hx => hc x (List.mem_cons_of_mem j hx)
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    have hxb := isList_lt (by simp) h2
    have hx := h.sub ha hb ⟨h1.le, hxb.le⟩
    obtain ⟨E, e1, e2, e3, e4⟩ := stationary hn hb (by simp) hc' hx h2
      fun u p z q v e => hst ((a, m) :: u) p z q v (by simp [e])
    have hκ := rel_pos hn hc (j / n) (by simp [rel])
    obtain ⟨y, t', h3, h4, h5⟩ := isList_cons.1 h2
    obtain ⟨t'', rfl⟩ := isList_head h4
    have h6 := hst [] (a, m) (x, m + j) (y, m + j + i) t'' (by simp [h5])
    have h7 := e4 _ _ _ h5
    have h8 : Er f F (j / n) a x = (state k f F R (rel n (i :: c)) (b, E)).2 := by
      rw [h7, ← (h.edge_eq (m := m) hn ha hx h1).2]
      unfold Rigid.force at h6
      linarith
    have h9 : state k f F R (rel n (i :: c)) (b, E) = (x, Er f F (j / n) a x) := Prod.ext e3 h8.symm
    have hr := h.root_eq hκ hx ha h1 rfl
    have hsr : state k f F R (rel n (j :: i :: c)) (b, E) = (a, El f F (j / n) a x) := by
      change step k f F R (j / n) (state k f F R (rel n (i :: c)) (b, E)) = _
      rw [h9, step, hr]
    refine ⟨E, ⟨e1, ?_⟩, ?_, by rw [hsr], ?_⟩
    · change state k f F R (rel n (i :: c)) (b, E) ∈ _
      rw [h9]
      exact ⟨hx, a, ha, h1, rfl⟩
    · rw [build, hsr, ← e2]
    · intro p z t e
      rw [hsr]
      rw [h5] at e
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact (h.edge_eq hn ha hx h1).1.symm

end Prim

/-! ## The least loss -/

/-- A function `W` with `W' = N x'`, where `x' > 0` and `N` crosses zero only upwards, at `e₁`. -/
theorem valley {W N N' x' : ℝ → ℝ} {e₀ e₁ t : ℝ} (h1 : ∀ s > e₀, HasDerivAt N (N' s) s)
    (h2 : ∀ s > e₀, N s = 0 → 0 < N' s) (h3 : ∀ s > e₀, HasDerivAt W (N s * x' s) s)
    (h4 : ∀ s > e₀, 0 < x' s) (he : e₀ < e₁) (h0 : N e₁ = 0) (ht : e₀ < t) (hne : t ≠ e₁) :
    W e₁ < W t := by
  rcases hne.lt_or_gt with h | h
  · have hN (s) (h5 : e₀ < s) (h6 : s < e₁) : N s < 0 := by
      by_contra! hc
      have := up_pos h6 (fun x hx => h1 x (h5.trans_le hx.1)) (fun x hx => h2 x (h5.trans_le hx.1)) hc
      exact this.ne' h0
    obtain ⟨y, hy1, hy2⟩ := exists_between h
    have g1 := up_pos (N := fun s => W t - W s) hy1
      (fun x hx => (h3 x (ht.trans_le hx.1)).const_sub _) (fun x hx _ => by
        have h5 := ht.trans_le hx.1
        nlinarith [mul_pos_of_neg_of_neg (hN x h5 (hx.2.trans_lt hy2)) (neg_neg_of_pos (h4 x h5))])
      (sub_self _).ge
    have g2 := le_of_der (u := fun s => -W s) hy2.le
      (fun x hx => (h3 x ((ht.trans hy1).trans_le hx.1)).neg) (fun x hx => by
        have h5 := (ht.trans hy1).trans_le hx.1
        have h6 : N x ≤ 0 := hx.2.eq_or_lt.elim (fun e => by rw [e, h0]) fun e => (hN x h5 e).le
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h6 (neg_neg_of_pos (h4 x h5)).le])
    linarith
  · have hN (s) (h6 : e₁ < s) : 0 < N s :=
      up_pos h6 (fun x hx => h1 x (he.trans_le hx.1)) (fun x hx => h2 x (he.trans_le hx.1)) h0.ge
    obtain ⟨y, hy1, hy2⟩ := exists_between h
    have g1 := up_pos (N := fun s => W s - W y) hy2
      (fun x hx => (h3 x ((he.trans hy1).trans_le hx.1)).sub_const _) (fun x hx _ =>
        mul_pos (hN x (hy1.trans_le hx.1)) (h4 x ((he.trans hy1).trans_le hx.1))) (sub_self _).ge
    have g2 := le_of_der (u := W) hy1.le (fun x hx => h3 x (he.trans_le hx.1)) (fun x hx =>
      mul_nonneg (hx.1.eq_or_lt.elim (fun e => by rw [← e, h0]) fun e => (hN x e).le)
        (h4 x (he.trans_le hx.1)).le)
    linarith

end TameBins.Last.Chain
