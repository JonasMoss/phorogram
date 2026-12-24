module

public import MenuStrict.Gadget
import Mathlib.Tactic

/-! # Trees around a block where the path is flat

The path B₀ is nearly constant on the block |x-c| ≤ b and grows at most linearly beyond (`Flat`).
`base`: every tree can be changed, at no cost, into one with a node of length at most 1 around c.
`fine`: in the block there are trees of very small cost. `items`: if B is another path that differs
from B₀ only inside (u,v), then every tree for B gives a tree for B₀ that saves the cost of the
subtrees around (u,v). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

/-- Nearly constant near c, and of linear growth. -/
structure Flat (B : ℝ → ℝ) (c b η : ℝ) : Prop where
  near : ∀ x, |x-c| ≤ b → |B x - B c| ≤ η
  far : ∀ x, b ≤ |x-c| → |B x - B c| ≤ |x-c|

theorem two_bins {B : ℝ → ℝ} {a a' s s0 y D : ℝ} (h : a < a') (h0 : 0 < s0) (h1 : s0 ≤ s)
    (h2 : s ≤ 1-s0) (ha : |B a - y| ≤ D) (hz : |B (a+s*(a'-a)) - y| ≤ D) (ha' : |B a' - y| ≤ D) :
    binCost B a (a+s*(a'-a)) + binCost B (a+s*(a'-a)) a' ≤
      (a'-a)^3/12 - s0*(a'-a)^3/8 + 8*D^2/(s0*(a'-a)) := by
  set z := a+s*(a'-a) with hzd
  set l := a'-a with hl
  have hl0 : 0 < l := sub_pos.2 h
  have e1 : z-a = s*l := by rw [hzd]; ring
  have e2 : a'-z = (1-s)*l := by rw [hzd, hl]; ring
  have hD : 0 ≤ D := (abs_nonneg _).trans ha
  have key {x x' q : ℝ} (hx : |B x - y| ≤ D) (hx' : |B x' - y| ≤ D) (hq : s0*l ≤ q) :
      (B x' - B x)^2/q ≤ 4*D^2/(s0*l) := by
    have hx := abs_le.1 hx
    have hx' := abs_le.1 hx'
    have : (B x' - B x)^2 ≤ 4*D^2 := by nlinarith
    exact div_le_div₀ (by positivity) this (by positivity) hq
  have k1 := key ha hz (mul_le_mul_of_nonneg_right h1 hl0.le)
  have k2 := key hz ha' (mul_le_mul_of_nonneg_right (by linarith : s0 ≤ 1-s) hl0.le)
  unfold binCost
  rw [e1, e2]
  have h3 : (s*l)^3/12 + ((1-s)*l)^3/12 ≤ l^3/12 - s0*l^3/8 := by
    have h4 : s0/2 ≤ s*(1-s) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos hl0 3).le
    have : (s*l)^3/12 + ((1-s)*l)^3/12 = l^3/12 - s*(1-s)*l^3/4 := by ring
    rw [this]; linarith
  have h6 : 8*D^2/(s0*l) = 4*D^2/(s0*l) + 4*D^2/(s0*l) := by ring
  linarith

variable {S S' : Finset ℝ} {B₀ B : ℝ → ℝ} {c b η s0 τ κ : ℝ} {a a' : ℝ → ℝ → ℝ → Prop}

section
variable (hF : Flat B₀ c b η) (hs0 : 0 < s0) (hs' : ∀ s ∈ S', s0 ≤ s ∧ s ≤ 1-s0)
  (hη0 : 0 ≤ η) (hη : η ≤ s0/8) (hb : 40/s0 ≤ b)
include hs0 hs'

theorem menu_in : ∀ s ∈ S', s ∈ Ioo (0:ℝ) 1 := fun s h =>
  ⟨hs0.trans_le (hs' s h).1, by linarith [(hs' s h).2]⟩

omit hs0 in
theorem cut_len {s u v : ℝ} (hs : s ∈ S') (h : u < v) :
    s0*(v-u) ≤ (u+s*(v-u))-u ∧ s0*(v-u) ≤ v-(u+s*(v-u)) := by
  have h0 := sub_pos.2 h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (hs' s hs).1 h0.le]
  · nlinarith [mul_le_mul_of_nonneg_right (hs' s hs).2 h0.le]

include hF hη hb

/-- Cutting a long bin once saves at least 1. -/
theorem long_bin {s u v : ℝ} (hs : s ∈ S') (hl : b-1 ≤ v-u) (h1 : u ≤ c+1) (h2 : c-1 ≤ v)
    (h01 : s0 ≤ 1/2) :
    binCost B₀ u (u+s*(v-u)) + binCost B₀ (u+s*(v-u)) v + 1 ≤ (v-u)^3/12 := by
  have hb' : 80 ≤ b := le_trans (by rw [le_div_iff₀ hs0]; linarith) hb
  have hb2 : 40 ≤ s0*b := by rwa [div_le_iff₀' hs0] at hb
  set l := v-u with hld
  have hl0 : 79 ≤ l := by linarith
  have h : u < v := by linarith
  obtain ⟨k1, k2⟩ := cut_in (menu_in hs0 hs' s hs) h
  have key {x : ℝ} (hx : u ≤ x) (hx' : x ≤ v) : |B₀ x - B₀ c| ≤ 2*l := by
    have h3 : |x-c| ≤ l+1 := abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_total (|x-c|) b with h4 | h4
    · linarith [hF.near x h4]
    · linarith [hF.far x h4]
  have h5 := two_bins h hs0 (hs' s hs).1 (hs' s hs).2 (key le_rfl h.le) (key k1.le k2.le)
    (key h.le le_rfl)
  rw [← hld] at h5
  have h6 : 8*(2*l)^2/(s0*l) = 32*l/s0 := by field_simp; ring
  rw [h6] at h5
  have h7 : 32*l/s0 + 1 ≤ s0*l^3/8 := by
    have h8 : 39 ≤ s0*l := by nlinarith
    have h9 : 32*l/s0 ≤ 32*l*(s0*l^2/1024) := by
      rw [div_le_iff₀ hs0]
      have : 1024 ≤ (s0*l)^2 := by nlinarith
      nlinarith
    have h10 : (39:ℝ)*79*79 ≤ s0*l*l*l := by gcongr
    nlinarith
  linarith

include hη0 in
/-- Cutting a bin of length at least 1 around c does not cost anything. -/
theorem mid_bin {s u v : ℝ} (hs : s ∈ S') (hl : 1 ≤ v-u) (h1 : u ≤ c) (h2 : c ≤ v)
    (h01 : s0 ≤ 1/2) :
    binCost B₀ u (u+s*(v-u)) + binCost B₀ (u+s*(v-u)) v ≤ binCost B₀ u v := by
  have hb' : 80 ≤ b := le_trans (by rw [le_div_iff₀ hs0]; linarith) hb
  have h : u < v := by linarith
  have h3 : (v-u)^3/12 ≤ binCost B₀ u v := by
    unfold binCost
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.2 h).le)
  rcases le_total (b-1) (v-u) with h4 | h4
  · linarith [long_bin hF hs0 hs' hη hb hs h4 (by linarith) (by linarith) h01]
  obtain ⟨k1, k2⟩ := cut_in (menu_in hs0 hs' s hs) h
  have key {x : ℝ} (hx : u ≤ x) (hx' : x ≤ v) : |B₀ x - B₀ c| ≤ η :=
    hF.near x (abs_le.2 ⟨by linarith, by linarith⟩)
  have h5 := two_bins h hs0 (hs' s hs).1 (hs' s hs).2 (key le_rfl h.le) (key k1.le k2.le)
    (key h.le le_rfl)
  have h6 : 8*η^2/(s0*(v-u)) ≤ s0*(v-u)^3/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : η^2 ≤ (s0/8)^2 := pow_le_pow_left₀ hη0 hη 2
    have h8 : 1 ≤ (v-u)^3*(v-u) := by
      have := one_le_pow₀ (n := 4) hl; rw [pow_succ] at this; exact this
    nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg s0)]
  linarith

include hη0 in
/-- **A node of length at most 1 around c**, whose subtree can be chosen freely. -/
theorem base (hsub : S ⊆ S') (hne : S.Nonempty) (h01 : s0 ≤ 1/2)
    (ha : ∀ s ∈ S, ∀ u v, a s u v) (haa : ∀ s u v, a s u v → a' s u v)
    (T : Shape S') {x y : ℝ} (hx : x ≤ c) (hy : c ≤ y) (hl : s0 ≤ y-x) (hT : Ok a T x y) :
    ∃ u v, x ≤ u ∧ v ≤ y ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
      ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' x y ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' x y ≤ treeCost B₀ T x y + treeCost B TK u v := by
  have hin := menu_in hs0 hs'
  have triv {x y : ℝ} (hx : x ≤ c) (hy : c ≤ y) (hl : s0 ≤ y-x) (h1 : y-x ≤ 1) (T : Shape S') :
      ∃ u v, x ≤ u ∧ v ≤ y ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
      ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' x y ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' x y ≤ treeCost B₀ T x y + treeCost B TK u v :=
    ⟨x, y, le_rfl, le_rfl, hx, hy, hl, h1, fun TK h => ⟨TK, h, fun B _ =>
      le_add_of_nonneg_left (cost_nonneg hin T (by linarith))⟩⟩
  -- one cut, and the node is found in one of the children
  have step {x y : ℝ} (s : S') (L R : Shape S') (has : a s.1 x y) (hx : x ≤ c) (hy : c ≤ y)
      (hl : 1 < y-x) (hL : Ok a L x (x+s.1*(y-x))) (hR : Ok a R (x+s.1*(y-x)) y)
      (ihL : c ≤ x+s.1*(y-x) → ∃ u v, x ≤ u ∧ v ≤ x+s.1*(y-x) ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
        ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' x (x+s.1*(y-x)) ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' x (x+s.1*(y-x)) ≤ treeCost B₀ L x (x+s.1*(y-x)) + treeCost B TK u v)
      (ihR : x+s.1*(y-x) ≤ c → ∃ u v, x+s.1*(y-x) ≤ u ∧ v ≤ y ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
        ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' (x+s.1*(y-x)) y ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' (x+s.1*(y-x)) y ≤ treeCost B₀ R (x+s.1*(y-x)) y + treeCost B TK u v) :
      ∃ u v, x ≤ u ∧ v ≤ y ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
        ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' x y ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' x y ≤ treeCost B₀ (.fork s L R) x y + treeCost B TK u v := by
    obtain ⟨k1, k2⟩ := cut_in (hin s s.2) (by linarith : x < y)
    rcases le_total c (x+s.1*(y-x)) with h | h
    · obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := ihL h
      refine ⟨u, v, h1, h2.trans k2.le, h3, h4, h5, h6, fun TK hTK => ?_⟩
      obtain ⟨T', o, h8⟩ := h7 TK hTK
      refine ⟨.fork s T' R, ⟨haa _ _ _ has, o, hR.mono haa⟩, fun B hB => ?_⟩
      have e := cost_congr (B := B) (B' := B₀) R (hB _ (.inr h2)) (hB _ (.inr (h2.trans k2.le)))
        fun t ht => hB t (.inr (h2.trans (knots_in hin R k2 t ht).1.le))
      rw [treeCost_fork, treeCost_fork, e]
      linarith [h8 B hB]
    · obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := ihR h
      refine ⟨u, v, k1.le.trans h1, h2, h3, h4, h5, h6, fun TK hTK => ?_⟩
      obtain ⟨T', o, h8⟩ := h7 TK hTK
      refine ⟨.fork s L T', ⟨haa _ _ _ has, hL.mono haa, o⟩, fun B hB => ?_⟩
      have e := cost_congr (B := B) (B' := B₀) L (hB _ (.inl (k1.le.trans h1))) (hB _ (.inl h1))
        fun t ht => hB t (.inl ((knots_in hin L k1 t ht).2.le.trans h1))
      rw [treeCost_fork, treeCost_fork, e]
      linarith [h8 B hB]
  have len {x y : ℝ} (s : S') (hl : 1 < y-x) : s0 ≤ x+s.1*(y-x)-x ∧ s0 ≤ y-(x+s.1*(y-x)) := by
    obtain ⟨g1, g2⟩ := cut_len hs' s.2 (by linarith : x < y)
    have : s0*1 ≤ s0*(y-x) := mul_le_mul_of_nonneg_left hl.le hs0.le
    constructor <;> linarith
  induction T generalizing x y with
  | fork s L R ih jh =>
    rcases le_or_gt (y-x) 1 with h1 | h1
    · exact triv hx hy hl h1 _
    obtain ⟨o1, o2, o3⟩ := hT
    exact step s L R o1 hx hy h1 o2 o3 (fun h => ih hx h (len s h1).1 o2)
      fun h => jh h hy (len s h1).2 o3
  | leaf =>
    obtain ⟨s, hs⟩ := hne
    suffices H : ∀ (n : ℕ) (x y : ℝ), x ≤ c → c ≤ y → s0 ≤ y-x → y-x ≤ 1+n*s0 →
        ∃ u v, x ≤ u ∧ v ≤ y ∧ u ≤ c ∧ c ≤ v ∧ s0 ≤ v-u ∧ v-u ≤ 1 ∧
        ∀ TK : Shape S', Ok a' TK u v → ∃ T' : Shape S', Ok a' T' x y ∧
        ∀ B : ℝ → ℝ, (∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t) →
          treeCost B T' x y ≤ treeCost B₀ (.leaf : Shape S') x y + treeCost B TK u v by
      obtain ⟨n, hn⟩ := exists_nat_ge ((y-x-1)/s0)
      rw [div_le_iff₀ hs0] at hn
      exact H n x y hx hy hl (by linarith)
    intro n
    induction n with
    | zero => intro x y hx hy hl h; exact triv hx hy hl (by simpa using h) _
    | succ n ih =>
      intro x y hx hy hl h
      rcases le_or_gt (y-x) 1 with h1 | h1
      · exact triv hx hy hl h1 _
      push_cast at h
      obtain ⟨g1, g2⟩ := len ⟨s, hsub hs⟩ h1
      obtain ⟨u, v, h2, h3, h4, h5, h6, h7, h8⟩ := step ⟨s, hsub hs⟩ .leaf .leaf (ha s hs x y) hx hy
        h1 trivial trivial (fun h => ih _ _ hx h g1 (by linarith))
        fun h => ih _ _ h hy g2 (by linarith)
      refine ⟨u, v, h2, h3, h4, h5, h6, h7, fun TK hTK => ?_⟩
      obtain ⟨T', o, h9⟩ := h8 TK hTK
      refine ⟨T', o, fun B hB => (h9 B hB).trans (add_le_add_left ?_ _)⟩
      rw [treeCost_fork, treeCost_leaf, treeCost_leaf, treeCost_leaf]
      exact mid_bin hF hs0 hs' hη0 hη hb (hsub hs) h1.le hx hy h01

omit hη hb in
/-- **Trees of small cost** on a node inside the block. -/
theorem fine (hsub : S ⊆ S') (hne : S.Nonempty) (h01 : s0 ≤ 1/2)
    (ha : ∀ s ∈ S, ∀ u v, a s u v) (hτ : 0 < τ) (hκ : τ^2/12 + 4*η^2/(s0*τ)^2 ≤ κ)
    {x y : ℝ} (hx : c-b ≤ x) (hy : y ≤ c+b) (hl : s0*τ ≤ y-x) :
    ∃ T : Shape S', Ok a T x y ∧ treeCost B₀ T x y ≤ κ*(y-x) := by
  obtain ⟨s, hs⟩ := hne
  have hst : 0 < s0*τ := by positivity
  suffices H : ∀ (n : ℕ) (x y : ℝ), c-b ≤ x → y ≤ c+b → s0*τ ≤ y-x → y-x ≤ τ+n*(s0*τ) →
      ∃ T : Shape S', Ok a T x y ∧ treeCost B₀ T x y ≤ κ*(y-x) by
    obtain ⟨n, hn⟩ := exists_nat_ge ((y-x-τ)/(s0*τ))
    rw [div_le_iff₀ hst] at hn
    exact H n x y hx hy hl (by linarith)
  have small {x y : ℝ} (hx : c-b ≤ x) (hy : y ≤ c+b) (hl : s0*τ ≤ y-x) (h1 : y-x ≤ τ) :
      ∃ T : Shape S', Ok a T x y ∧ treeCost B₀ T x y ≤ κ*(y-x) := by
    refine ⟨.leaf, trivial, ?_⟩
    rw [treeCost_leaf, binCost]
    set l := y-x
    have hl0 : 0 < l := hst.trans_le hl
    have k1 := abs_le.1 (hF.near x (abs_le.2 ⟨by linarith, by linarith⟩))
    have k2 := abs_le.1 (hF.near y (abs_le.2 ⟨by linarith, by linarith⟩))
    have h2 : (B₀ y - B₀ x)^2 ≤ 4*η^2 := by nlinarith
    have h3 : (B₀ y - B₀ x)^2/l ≤ 4*η^2/(s0*τ)^2*l := by
      rw [div_le_iff₀ hl0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : (s0*τ)^2 ≤ l*l := by nlinarith
      nlinarith [mul_le_mul h2 this (by positivity) (by positivity)]
    have h4 : l^3/12 ≤ τ^2/12*l := by
      have : l^2 ≤ τ^2 := pow_le_pow_left₀ hl0.le h1 2
      nlinarith
    calc _ ≤ (τ^2/12 + 4*η^2/(s0*τ)^2)*l := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ hl0.le
  intro n
  induction n with
  | zero => intro x y hx hy hl h; exact small hx hy hl (by simpa using h)
  | succ n ih =>
    intro x y hx hy hl h
    rcases le_or_gt (y-x) τ with h1 | h1
    · exact small hx hy hl h1
    push_cast at h
    have hxy : x < y := by linarith
    obtain ⟨k1, k2⟩ := cut_in (menu_in hs0 hs' s (hsub hs)) hxy
    obtain ⟨g1, g2⟩ := cut_len hs' (hsub hs) hxy
    have g3 : s0*τ ≤ s0*(y-x) := mul_le_mul_of_nonneg_left h1.le hs0.le
    obtain ⟨L, o1, h2⟩ := ih x (x+s*(y-x)) hx (by linarith) (by linarith) (by linarith)
    obtain ⟨R, o2, h3⟩ := ih (x+s*(y-x)) y (by linarith) hy (by linarith) (by linarith)
    refine ⟨.fork ⟨s, hsub hs⟩ L R, ⟨ha s hs _ _, o1, o2⟩, ?_⟩
    rw [treeCost_fork]
    linarith

end

/-- What remains of the tree T for B: a tree for B₀ on the same node that costs less by the cost of
the subtrees around (u,v). Or it costs less by a constant. -/
def Items (S : Finset ℝ) (a : ℝ → ℝ → ℝ → Prop) (B₀ B : ℝ → ℝ) (c b ε u v : ℝ) (T : Shape S')
    (x y : ℝ) : Prop :=
  ∃ T₀ : Shape S', Ok a T₀ x y ∧
    ((treeCost B₀ T₀ x y + 1/2 ≤ treeCost B T x y ∧
      (u < x ∨ y < v → treeCost B₀ T₀ x y + 1 ≤ treeCost B T x y)) ∨
    (∃ x' y', ∃ T₁ : Shape S', c-b ≤ x' ∧ y' ≤ c+b ∧ x' < y' ∧ x ≤ x' ∧ y' ≤ y ∧ (x' = x ∨ x' ≤ u) ∧
      (y' = y ∨ v ≤ y') ∧ Ok (inMenu S) T₁ x' y' ∧
      treeCost B₀ T₀ x y + treeCost B T₁ x' y' ≤ treeCost B T x y + ε) ∨
    (x ≤ u ∧ v ≤ y ∧ ∃ x' z y', ∃ T₁ T₂ : Shape S', c-b ≤ x' ∧ y' ≤ c+b ∧ x' ≤ u ∧ u < z ∧ z < v ∧
      v ≤ y' ∧ Ok (inMenu S) T₁ x' z ∧ Ok (inMenu S) T₂ z y' ∧
      treeCost B₀ T₀ x y + treeCost B T₁ x' z + treeCost B T₂ z y' ≤ treeCost B T x y + 2*ε))

theorem items (hF : Flat B₀ c b η) (hs0 : 0 < s0) (hs' : ∀ s ∈ S', s0 ≤ s ∧ s ≤ 1-s0)
    (_ : 0 ≤ η) (hη : η ≤ s0/8) (hb : 40/s0 ≤ b) (hsub : S ⊆ S') (hne : S.Nonempty)
    (h01 : s0 ≤ 1/2) (ha : ∀ s ∈ S, ∀ u v, a s u v)
    (hac : ∀ s u v, c-b ≤ u → v ≤ c+b → u < v → a s u v → s ∈ S)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : τ^2/12 + 4*η^2/(s0*τ)^2 ≤ κ) {ε : ℝ} (hε : κ*(2*b) ≤ ε)
    (hε1 : ε ≤ 1/2) {u v : ℝ} (huv : u < v) (huv1 : v-u ≤ 1) (hu : c-1 ≤ u) (hv : v ≤ c+1)
    (hB : ∀ t, t ≤ u ∨ v ≤ t → B t = B₀ t)
    (T : Shape S') {x y : ℝ} (hx : x < v) (hy : u < y) (hl : 1 ≤ y-x) (hT : Ok a T x y) :
    Items S a B₀ B c b ε u v T x y := by
  have hin := menu_in hs0 hs'
  have hb' : 80 ≤ b := le_trans (by rw [le_div_iff₀ hs0]; linarith) hb
  have hb2 : 40 ≤ s0*b := by rwa [div_le_iff₀' hs0] at hb
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  -- a node in the block
  have inner (T : Shape S') {x y : ℝ} (hx : c-b ≤ x) (hy : y ≤ c+b) (hl : 1 ≤ y-x)
      (hT : Ok a T x y) : Items S a B₀ B c b ε u v T x y := by
    obtain ⟨T₀, o, h⟩ := fine hF hs0 hs' hsub hne h01 ha hτ hκ hx hy (by nlinarith)
    have hxy : x < y := by linarith
    have ho : Ok (inMenu S) T x y := by
      clear h o hl
      induction T generalizing x y with
      | leaf => trivial
      | fork s L R ih jh =>
        obtain ⟨k1, k2⟩ := cut_in (hin s s.2) hxy
        exact ⟨hac _ _ _ hx hy hxy hT.1, ih hx (by linarith) hT.2.1 k1, jh (by linarith) hy hT.2.2 k2⟩
    refine ⟨T₀, o, .inr (.inl ⟨x, y, T, hx, hy, hxy, le_rfl, le_rfl, .inl rfl, .inl rfl, ho, ?_⟩)⟩
    have : κ*(y-x) ≤ κ*(2*b) := mul_le_mul_of_nonneg_left (by linarith) hκ0
    linarith
  induction T generalizing x y with
  | leaf =>
    rcases em (c-b ≤ x ∧ y ≤ c+b) with h | h
    · exact inner _ h.1 h.2 hl hT
    have hl' : b-1 ≤ y-x := by
      rcases not_and_or.1 h with h | h <;> linarith
    obtain ⟨s, hs⟩ := hne
    have h1 := long_bin hF hs0 hs' hη hb (hsub hs) hl' (by linarith) (by linarith) h01
    have h2 : (y-x)^3/12 ≤ treeCost B (.leaf : Shape S') x y := by
      rw [treeCost_leaf, binCost]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith))
    have h3 : treeCost B₀ (.fork ⟨s, hsub hs⟩ .leaf .leaf : Shape S') x y + 1 ≤
        treeCost B (.leaf : Shape S') x y := by
      rw [treeCost_fork, treeCost_leaf, treeCost_leaf]; linarith
    exact ⟨.fork ⟨s, hsub hs⟩ .leaf .leaf, ⟨ha s hs _ _, trivial, trivial⟩,
      .inl ⟨by linarith, fun _ => h3⟩⟩
  | fork s L R ih jh =>
    rcases em (c-b ≤ x ∧ y ≤ c+b) with h | h
    · exact inner _ h.1 h.2 hl hT
    have hl' : b-1 ≤ y-x := by
      rcases not_and_or.1 h with h | h <;> linarith
    have hxy : x < y := by linarith
    obtain ⟨k1, k2⟩ := cut_in (hin s s.2) hxy
    obtain ⟨g1, g2⟩ := cut_len hs' s.2 hxy
    have g3 : 39 ≤ s0*(y-x) := by nlinarith
    obtain ⟨o1, o2, o3⟩ := hT
    set z := x+s.1*(y-x) with hz
    have eF (B : ℝ → ℝ) (L R : Shape S') : treeCost B (.fork s L R) x y =
      treeCost B L x z + treeCost B R z y := treeCost_fork B s L R x y
    rcases le_or_gt z u with h1 | h1
    · have e : treeCost B L x z = treeCost B₀ L x z :=
        cost_congr L (hB _ (.inl (by linarith))) (hB _ (.inl h1))
          fun t ht => hB t (.inl ((knots_in hin L k1 t ht).2.le.trans h1))
      obtain ⟨T₀, o, h2⟩ := jh (by linarith : z < v) hy (by linarith) o3
      refine ⟨.fork s L T₀, ⟨o1, o2, o⟩, ?_⟩
      rw [eF, eF, e]
      rcases h2 with h2 | ⟨x', y', T₁, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ | ⟨i1, i2, h2⟩
      · refine .inl ⟨by linarith [h2.1], fun h3 => ?_⟩
        have := h2.2 (h3.imp_left fun h3 => by linarith)
        linarith
      · refine .inr (.inl ⟨x', y', T₁, i1, i2, i3, by linarith, i5, .inr ?_, i7, i8, by linarith⟩)
        rcases i6 with rfl | i6 <;> assumption
      · obtain ⟨x', w, y', T₁, T₂, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := h2
        exact .inr (.inr ⟨by linarith, i2, x', w, y', T₁, T₂, j1, j2, j3, j4, j5, j6, j7, j8,
          by linarith⟩)
    rcases le_or_gt v z with h1' | h1'
    · have e : treeCost B R z y = treeCost B₀ R z y :=
        cost_congr R (hB _ (.inr h1')) (hB _ (.inr (by linarith)))
          fun t ht => hB t (.inr (h1'.trans (knots_in hin R k2 t ht).1.le))
      obtain ⟨T₀, o, h2⟩ := ih hx h1 (by linarith) o2
      refine ⟨.fork s T₀ R, ⟨o1, o, o3⟩, ?_⟩
      rw [eF, eF, e]
      rcases h2 with h2 | ⟨x', y', T₁, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ | ⟨i1, i2, h2⟩
      · refine .inl ⟨by linarith [h2.1], fun h3 => ?_⟩
        have := h2.2 (h3.imp_right fun h3 => by linarith)
        linarith
      · refine .inr (.inl ⟨x', y', T₁, i1, i2, i3, i4, by linarith, i6, .inr ?_, i8, by linarith⟩)
        rcases i7 with rfl | i7 <;> assumption
      · obtain ⟨x', w, y', T₁, T₂, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := h2
        exact .inr (.inr ⟨i1, by linarith, x', w, y', T₁, T₂, j1, j2, j3, j4, j5, j6, j7, j8,
          by linarith⟩)
    -- the cut is inside
    have hxu : x ≤ u := by linarith
    have hyv : v ≤ y := by linarith
    obtain ⟨L₀, p1, h2⟩ := ih hx h1 (by linarith) o2
    obtain ⟨R₀, p2, h3⟩ := jh h1' hy (by linarith) o3
    refine ⟨.fork s L₀ R₀, ⟨o1, p1, p2⟩, ?_⟩
    rw [eF, eF]
    rcases h2 with h2 | ⟨x', y', T₁, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ | ⟨i1, i2, h2⟩
    · have a1 := h2.2 (.inr h1')
      rcases h3 with h3 | ⟨x'', y'', T₂, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ | ⟨i1, i2, h3⟩
      · have a2 := h3.2 (.inl h1)
        exact .inl ⟨by linarith, fun _ => by linarith⟩
      · have a2 := cost_nonneg (B := B) hin T₂ j3
        refine .inl ⟨by linarith, fun h => ?_⟩
        rcases h with h | h <;> linarith
      · linarith
    · have ey : y' = z := by
        rcases i7 with h | h
        · exact h
        · linarith
      subst ey
      have hx' : x' ≤ u := by rcases i6 with rfl | h <;> linarith
      rcases h3 with h3 | ⟨x'', y'', T₂, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ | ⟨i1, i2, h3⟩
      · have a2 := h3.2 (.inl h1)
        have a1 := cost_nonneg (B := B) hin T₁ i3
        refine .inl ⟨by linarith, fun h => ?_⟩
        rcases h with h | h <;> linarith
      · have ex : x'' = z := by
          rcases j6 with h | h
          · exact h
          · linarith
        subst ex
        have hy' : v ≤ y'' := by rcases j7 with rfl | h <;> linarith
        exact .inr (.inr ⟨hxu, hyv, x', _, y'', T₁, T₂, i1, j2, hx', h1, h1', hy', i8, j8,
          by linarith⟩)
      · linarith
    · linarith

end OracleCount.MenuStrict
