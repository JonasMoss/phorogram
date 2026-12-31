module
public import BestWidth.Cuts
import Mathlib.Tactic

/-! Partitions that use only some cuts of a given partition, and the gain of one more bin.
The proof on paper is in oracle/notes/drop-cuts.md, Theorem 1. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth

variable {W : Path} {S : Set ℝ} {a b c d p s t L : ℝ} {l m : List Bin}

/-- l is a partition of [a,b) into bins of positive width whose right ends all lie in S. -/
inductive On (S : Set ℝ) : ℝ → ℝ → List Bin → Prop
  | nil (a : ℝ) : On S a a []
  | cons {a b c : ℝ} {l : List Bin} (hab : a < b) (hb : b ∈ S) (tail : On S b c l) : On S a c ((a,b)::l)

/-- The right ends of the bins of l. -/
def ends (l : List Bin) : Set ℝ := {x | ∃ e ∈ l, e.2 = x}

/-- l' comes from the partition l of [0,L) by dropping some of its cuts. -/
def Drops (L : ℝ) (l l' : List Bin) : Prop := On (ends l) 0 L l'

/-- l is an exact least squares fit to S(x) = x²/2 + W(x) on [0,L): bins of width at least d, price p for
each bin. -/
def IsFit (d p L : ℝ) (W : Path) (l : List Bin) : Prop :=
  BestWidth.Wide d 0 L l ∧ ∀ k, BestWidth.Wide d 0 L k → total (cost W 1 p 0) l ≤ total (cost W 1 p 0) k

theorem On.le (h : On S a b l) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ _ ih => exact hab.le.trans ih

theorem On.append (h : On S a b l) (h' : On S b c m) : On S a c (l++m) := by
  induction h with
  | nil => exact h'
  | cons hab hb _ ih => exact .cons hab hb (ih h')

theorem On.single (h : a < b) (hb : b ∈ S) : On S a b [(a,b)] := .cons h hb (.nil b)

theorem wide_on (hd : 0 < d) (h : BestWidth.Wide d a b l) (hS : ends l ⊆ S) : On S a b l := by
  induction h with
  | nil a => exact .nil a
  | @cons a b c l hab _ ih =>
    exact .cons (by linarith) (hS ⟨(a,b),by simp,rfl⟩) (ih fun x ⟨e,he,hx⟩ => hS ⟨e,by simp [he],hx⟩)

/-- The bin of l over t. -/
theorem wide_over (hd : 0 < d) (h : BestWidth.Wide d a b l) (h1 : a ≤ t) (h2 : t < b) :
    ∃ u x y v, l = u++(x,y)::v ∧ BestWidth.Wide d a x u ∧ x+d ≤ y ∧ BestWidth.Wide d y b v ∧ x ≤ t ∧ t < y := by
  induction h with
  | nil => linarith
  | @cons a b c l hab ht ih =>
    rcases lt_or_ge t b with h|h
    · exact ⟨[],a,b,l,rfl,.nil a,hab,ht,h1,h⟩
    · obtain ⟨u,x,y,v,rfl,g1,g2,g3,g4,g5⟩ := ih h h2
      exact ⟨(a,b)::u,x,y,v,rfl,.cons hab g1,g2,g3,g4,g5⟩

/-- x²/2 + W(x) -/
def data (W : Path) (x : ℝ) : ℝ := x^2/2+W x

/-- The mean of the data over a bin. -/
def level (W : Path) (a b : ℝ) : ℝ := (data W b-data W a)/(b-a)

def base (W : Path) (x : ℝ) : ℝ := x^3/3+2*x*W x-2*∫ y in (0:ℝ)..x, W y

/-- The cost is the least squares criterion, up to a term that is the same for all partitions. -/
theorem cost_level (W : Path) (p : ℝ) (h : a < b) :
    cost W 1 p 0 (a,b) = p-(b-a)*level W a b^2+(base W b-base W a) := by
  have hi : ∫ y in (0:ℝ)..b, W y = (∫ y in (0:ℝ)..a, W y)+∫ y in a..b, W y :=
    (intervalIntegral.integral_add_adjacent_intervals (W.continuous.intervalIntegrable _ _)
      (W.continuous.intervalIntegrable _ _)).symm
  have : b-a ≠ 0 := (sub_pos.mpr h).ne'
  simp only [cost,bias,noise,cross,level,data,base,hi]
  field_simp; ring

theorem square_split (h : a < b) (x z : ℝ) :
    -((b-a)*((x)/(b-a))^2) = -(2*z*x)+z^2*(b-a)-(b-a)*(x/(b-a)-z)^2 := by
  have : b-a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp; ring

/-- Two more cuts gain the squared distance of the levels. -/
theorem split_gain (W : Path) (p : ℝ) (h1 : a < s) (h2 : s < t) (h3 : t < b) :
    cost W 1 p 0 (a,s)+cost W 1 p 0 (s,t)+cost W 1 p 0 (t,b) ≤
      cost W 1 p 0 (a,b)+2*p-(t-s)*(level W s t-level W a b)^2 := by
  set z := level W a b with hz
  rw [cost_level W p h1,cost_level W p h2,cost_level W p h3,cost_level W p ((h1.trans h2).trans h3),← hz]
  have e1 := square_split h1 (data W s-data W a) z
  have e2 := square_split h2 (data W t-data W s) z
  have e3 := square_split h3 (data W b-data W t) z
  have hab : b-a ≠ 0 := by linarith
  have e4 : z*(b-a) = data W b-data W a := by rw [hz,level]; field_simp
  have n1 : 0 ≤ (s-a)*((data W s-data W a)/(s-a)-z)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have n3 : 0 ≤ (b-t)*((data W b-data W t)/(b-t)-z)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  simp only [level]
  have e5 : z^2*(b-a) = z*(data W b-data W a) := by rw [← e4]; ring
  linarith

/-- A bin of a fit cannot be cut twice with a gain above 2p. -/
theorem IsFit.no_gain (h : IsFit d p L W l) (hd : 0 < d) {u v : List Bin} {x y : ℝ} (hl : l = u++(x,y)::v)
    (hu : BestWidth.Wide d 0 x u) (hv : BestWidth.Wide d y L v) (h1 : x+d ≤ s) (h2 : s+d ≤ t) (h3 : t+d ≤ y) :
    (t-s)*(level W s t-level W x y)^2 ≤ 2*p := by
  have g := h.2 (u++(x,s)::(s,t)::(t,y)::v) (hu.join (.cons h1 (.cons h2 (.cons h3 hv))))
  have g' := split_gain W p (show x < s by linarith) (show s < t by linarith) (show t < y by linarith)
  rw [hl] at g
  simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at g
  linarith

/-- [u,u+D] holds a bin of width in [d,2d] with a large increment of the sign σ, away from the ends. -/
def Jump (σ w d D u : ℝ) (W : Path) : Prop :=
  ∃ s t, u+d ≤ s ∧ s+d ≤ t ∧ t ≤ s+2*d ∧ t+d ≤ u+D ∧ w*√(t-s) < σ*(W t-W s)

theorem jump_level (h : s < t) (z : ℝ) :
    (t-s)*(level W s t-z)^2 = (√(t-s)*((s+t)/2-z)+(W t-W s)/√(t-s))^2 := by
  have h0 : 0 < t-s := sub_pos.mpr h
  have h1 : 0 < √(t-s) := Real.sqrt_pos.mpr h0
  have e : √(t-s)*((s+t)/2-z)+(W t-W s)/√(t-s) = √(t-s)*(level W s t-z) := by
    have : level W s t = (s+t)/2+(W t-W s)/(t-s) := by
      simp only [level,data]; field_simp; ring
    rw [this,mul_sub,mul_sub,mul_add]
    have : √(t-s)*((W t-W s)/(t-s)) = (W t-W s)/√(t-s) := by
      nth_rewrite 2 [← Real.mul_self_sqrt h0.le]
      field_simp
    rw [this]; ring
  rw [e,mul_pow,Real.sq_sqrt h0.le]

/-- **Good cells.** If [u,u+D] has a large increment of each sign, every fit has a cut in it. -/
theorem IsFit.cut_in (h : IsFit d p L W l) (hd : 0 < d) (hp : 0 ≤ p) {u D w : ℝ} (hu : 0 ≤ u) (hD : 0 < D)
    (hL : u+D ≤ L) (hw : √(2*p)+√(2*d)*D ≤ w) (h1 : Jump 1 w d D u W) (h2 : Jump (-1) w d D u W) :
    ∃ x ∈ ends l, u < x ∧ x ≤ u+D := by
  obtain ⟨u',x,y,v,hl,g1,g2,g3,g4,g5⟩ := wide_over hd h.1 hu (by linarith : u < L)
  rcases le_or_gt y (u+D) with hy|hy
  · exact ⟨y,⟨(x,y),by simp [hl],rfl⟩,g5,hy⟩
  exfalso
  obtain ⟨s,t,a1,a2,a3,a4,a5⟩ := h1
  obtain ⟨s',t',b1,b2,b3,b4,b5⟩ := h2
  have hr : 0 ≤ √(2*p) := Real.sqrt_nonneg _
  have hr2 : √(2*p)^2 = 2*p := Real.sq_sqrt (by linarith)
  have hdD : 0 ≤ √(2*d)*D := by positivity
  set z := level W x y
  rcases le_or_gt z ((s+t)/2) with hz|hz
  · have k := h.no_gain hd hl g1 g3 (s := s) (t := t) (by linarith) a2 (by linarith)
    rw [jump_level (by linarith)] at k
    have k0 : 0 < √(t-s) := Real.sqrt_pos.mpr (by linarith)
    have k1 : w < (W t-W s)/√(t-s) := by rw [lt_div_iff₀ k0]; linarith
    have k2 : 0 ≤ √(t-s)*((s+t)/2-z) := mul_nonneg k0.le (by linarith)
    nlinarith
  · have k := h.no_gain hd hl g1 g3 (s := s') (t := t') (by linarith) b2 (by linarith)
    rw [jump_level (by linarith)] at k
    have k0 : 0 < √(t'-s') := Real.sqrt_pos.mpr (by linarith)
    have k1 : (W t'-W s')/√(t'-s') < -w := by rw [div_lt_iff₀ k0]; linarith
    have k3 : √(t'-s') ≤ √(2*d) := Real.sqrt_le_sqrt (by linarith)
    have k2 : √(t'-s')*((s'+t')/2-z) ≤ √(2*d)*D := by
      calc √(t'-s')*((s'+t')/2-z) ≤ √(t'-s')*D := mul_le_mul_of_nonneg_left (by linarith) k0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right k3 hD.le
    nlinarith

end OracleCount.DropCuts
