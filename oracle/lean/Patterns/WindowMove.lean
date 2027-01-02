module
public import Patterns.WindowClock
public import Patterns.WindowGap
import Mathlib.Tactic

/-! # Transferring the lower bound off the endpoint grid

See oracle/notes/split-patterns.md, section 7.1. Expand the root
outwards. Every child expands by the same factor. Stop short
subtrees before moving them, charging the bias but saving noise.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open Real Set Grouping

variable {ι : Type} {S : ι → Pattern} {x y a b L N ε η : ℝ} {w : ℝ → ℝ}

theorem noise_lower (t : PTree S) (hL : 0 < L) (h : x < y) :
    (w y-w x)^2 / (y-x) / L ≤ t.fold (bill L w) x y := by
  let z := (w y-w x)/(y-x)
  let F := fun u => (2*z*w u - z^2*u)/L
  have eq : (w y-w x)^2 / (y-x) / L = F y - F x := by
    unfold F z
    have := sub_pos.mpr h
    field_simp
    ring
  rw [eq]
  apply lower_charge
  intro e he
  have hp := sub_pos.mpr (t.inside h he).2.1
  dsimp only [F,bill]
  rw [abs_of_pos hp,← sub_div]
  apply le_add_of_nonneg_of_le (by positivity)
  apply div_le_div_of_nonneg_right _ hL.le
  rw [le_div_iff₀ hp]
  linarith only [sq_nonneg (w e.2-w e.1-z*(e.2-e.1))]

/-- A perturbation of at most 1/L at each endpoint. -/
private theorem change_noise {u v h k : ℝ} (hL : 0 < L)
    (he : 0 < ε) (hη : 0 < η) (hi : 0 < h) (hk : h ≤ k)
    (hfloor : η*ε ≤ L*h) (hsize : 4*(ε+1) ≤ ε^4*η^2*L)
    (hsmall : |v-u| ≤ 2/L) :
    v^2/k/L ≤ (1+ε)^3*(u^2/h/L) + ε*h := by
  have h1 : ε*v^2 ≤ ε*(1+ε)*u^2 + (ε+1)*(v-u)^2 := by
    linarith only [sq_nonneg ((1+ε)*u-v)]
  have h2 : (ε+1)*(v-u)^2 ≤ ε^2*L*h^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    rw [sq_abs,div_pow] at hh
    apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L^2)]
    have h3 := pow_le_pow_left₀ (mul_pos hη he).le hfloor 2
    linarith only [hsize,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε^2*L)]
  have h4 : 1+ε ≤ (1+ε)^3 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε) (by decide : 1 ≤ 3)
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (sq_nonneg v) hi hk) hL.le) ?_
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ u^2/h/L))
    (le_refl (ε*h)))
  field_simp
  apply le_of_mul_le_mul_left _ he
  linarith only [h1,h2]

structure Move (N ε x y a b : ℝ) : Prop where
  src : x ∈ Icc (0:ℝ) 1
  dst : y ∈ Icc (0:ℝ) 1
  start : a ∈ Icc (0:ℝ) 1
  finish : b ∈ Icc (0:ℝ) 1
  order : x < y
  left : |x-a| ≤ 1/N
  right : |y-b| ≤ 1/N
  lo : y-x ≤ b-a
  hi : b-a ≤ (1+ε)*(y-x)

theorem Move.child (h : Move N ε x y a b) (Q : Pattern) (j : Fin Q.k) :
    Move N ε (Q.knot x y j) (Q.knot x y (j+1)) (Q.knot a b j) (Q.knot a b (j+1)) := by
  have hab := sub_pos.mp ((sub_pos.mpr h.order).trans_le h.lo)
  have source (i : ℕ) (hi : i ≤ Q.k) : Q.knot x y i ∈ Icc (0:ℝ) 1 :=
    ⟨h.src.1.trans (Q.le_knot h.order.le i),(Q.knot_le h.order.le hi).trans h.dst.2⟩
  have target (i : ℕ) (hi : i ≤ Q.k) : Q.knot a b i ∈ Icc (0:ℝ) 1 :=
    ⟨h.start.1.trans (Q.le_knot hab.le i),(Q.knot_le hab.le hi).trans h.finish.2⟩
  have move (i : ℕ) (hi : i ≤ Q.k) : |Q.knot x y i - Q.knot a b i| ≤ 1/N := by
    let c := Q.cut i
    have hc : 0 ≤ c := Q.cut_nonneg i
    have hc' : 0 ≤ 1-c := sub_nonneg.mpr (Q.cut_le hi)
    rw [show Q.knot x y i - Q.knot a b i = (1-c)*(x-a)+c*(y-b) by
      unfold Pattern.knot c; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hc']
    linarith only [mul_le_mul_of_nonneg_left h.left hc',mul_le_mul_of_nonneg_left h.right hc]
  refine ⟨source j j.isLt.le,source _ j.isLt,target j j.isLt.le,target _ j.isLt,
    Q.knot_lt h.order j,move j j.isLt.le,move _ j.isLt,?_,?_⟩
  · rw [Q.knot_diff,Q.knot_diff]
    exact mul_le_mul_of_nonneg_left h.lo (Q.pos j).le
  · rw [Q.knot_diff,Q.knot_diff,mul_left_comm (1+ε)]
    exact mul_le_mul_of_nonneg_left h.hi (Q.pos j).le

structure Accuracy (η ε L N : ℝ) (w : ℝ → ℝ) : Prop where
  pos : 0 < L
  eps : 0 < ε
  small : ε ≤ 1
  floor : 0 < η
  size : 4*(ε+1) ≤ ε^4*η^2*L
  calm : Calm L N w

theorem move_leaf (h : Move N ε x y a b) (c : Accuracy η ε L N w)
    (hw : η*ε ≤ L*(y-x)) :
    bill L w a b ≤ (1+ε)^3 * bill L w x y + ε*(y-x) := by
  have hp := sub_pos.mpr h.order
  have hp' := hp.trans_le h.lo
  have hd : |(w b-w a)-(w y-w x)| ≤ 2/L := by
    rw [show (w b-w a)-(w y-w x) = (w x-w a)-(w y-w b) by ring,
      show 2/L = 1/L + 1/L by ring]
    exact (abs_sub _ _).trans (add_le_add (c.calm _ h.src _ h.start h.left)
      (c.calm _ h.dst _ h.finish h.right))
  have hn := change_noise c.pos c.eps c.floor hp h.lo hw c.size hd
  have hb := pow_le_pow_left₀ hp'.le h.hi 3
  unfold bill
  rw [abs_of_pos hp,abs_of_pos hp']
  rw [mul_pow] at hb
  linarith only [hn,mul_le_mul_of_nonneg_left hb (sq_nonneg L)]

private theorem prune_price (c : Accuracy η ε L N w)
    (t : PTree S) (h : x < y) (hs : L*(y-x) ≤ ε) :
    (1+ε)^3 * bill L w x y ≤ (1+ε)^3 * t.fold (bill L w) x y + ε*(y-x) := by
  have hx := sub_pos.mpr h
  have he := c.eps
  have hc : (1+ε)^3 ≤ 8 := (pow_le_pow_left₀ (by positivity)
    (by linarith [c.small] : 1+ε ≤ 2) 3).trans_eq (by norm_num)
  have hsq : (L*(y-x))^2 ≤ ε :=
    (pow_le_pow_left₀ (mul_pos c.pos hx).le hs 2).trans (by nlinarith [c.small])
  have hprice : (1+ε)^3 * (L*(y-x))^2 ≤ 12*ε :=
    (mul_le_mul hc hsq (sq_nonneg _) (by norm_num)).trans (by linarith)
  rw [bill,abs_of_pos hx]
  linarith only [mul_le_mul_of_nonneg_right hprice hx.le,
    mul_le_mul_of_nonneg_left (noise_lower (w := w) t c.pos h) (by positivity : 0 ≤ (1+ε)^3)]

/-- For any old tree, find a possibly pruned old tree on the grid.
The error is per unit length and does not depend on the number of leaves. -/
theorem move_tree (h : Move N ε x y a b) (c : Accuracy η ε L N w)
    (hf : ∀ i j, η ≤ (S i).p j) (hw : η*ε ≤ L*(y-x)) (t : PTree S) :
    ∃ u : PTree S, u.fold (bill L w) a b ≤
      (1+ε)^3 * t.fold (bill L w) x y + 2*ε*(y-x) := by
  induction t generalizing x y a b with
  | leaf =>
    refine ⟨.leaf,?_⟩
    rw [PTree.fold,PTree.fold]
    linarith only [move_leaf h c hw,mul_pos c.eps (sub_pos.mpr h.order)]
  | node i f ih =>
    rcases le_or_gt (L*(y-x)) ε with hs|hs
    · refine ⟨.leaf,?_⟩
      rw [PTree.fold]
      linarith only [move_leaf h c hw,prune_price c (.node i f) h.order hs]
    have child (j : Fin (S i).k) :
        η*ε ≤ L*((S i).knot x y (j+1) - (S i).knot x y j) := by
      rw [Pattern.knot_diff,mul_left_comm]
      exact mul_le_mul (hf i j) hs.le c.eps.le ((S i).pos j).le
    choose u hu using fun j => ih j (h.child (S i) j) (child j)
    refine ⟨.node i u,?_⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      (S i).telescope (fun z => z) x y] at hh
    exact hh

#print axioms move_tree

end OracleCount.Patterns.Window
