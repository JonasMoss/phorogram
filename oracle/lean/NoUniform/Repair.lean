module

public import NoUniform.Site
import Mathlib.Tactic

/-! # The change of a partition in one window

The histogram of any partition is far from one of the two densities with a bump at x. If the count
errors around x are small, then new knots around x give a loss that is smaller by a fixed amount for
that density. The count errors far away may grow linearly. It is enough that the density has the
right shape on an interval [lo,hi] and that the count errors are small there, if the partition has
two knots that keep the bins at the window inside [lo,hi]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P C : Bins} {p q x l b y c : ℝ}

variable {K lo hi : ℝ} {s : Bool}

/-- The old histogram is far from one of the two densities. -/
theorem far (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume x (x+2*l))
    (hG2 : IntervalIntegrable (fun t => G t^2) volume x (x+2*l)) : ∃ s : Bool,
    (if s then 3/2 else 3)*y^6*(b^2*l^3) ≤
      ∫ t in x..(x+2*l), (G t - (if s then 1 else -1)*(y^3*b*l*bump ((t-x)/l)))^2 := by
  let φ (t : ℝ) := y^3*b*l*bump ((t-x)/l)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hi (r : ℝ) : IntervalIntegrable (fun t => (G t - r*φ t)^2) volume x (x+2*l) := by
    have e : (fun t => (G t - r*φ t)^2) = fun t => G t^2 - 2*r*(φ t*G t) + r^2*φ t^2 := by
      ext t; ring
    rw [e]
    exact (hG2.sub ((hG.continuousOn_mul hφ.continuousOn).const_mul _)).add
      (((hφ.pow 2).intervalIntegrable _ _).const_mul _)
  have h1 : 4*∫ t in x..(x+2*l), φ t^2 ≤ 3*(∫ t in x..(x+2*l), (G t - 1*φ t)^2) +
      3/2*∫ t in x..(x+2*l), (G t - -1*φ t)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi 1).const_mul 3) ((hi (-1)).const_mul (3/2))]
    refine intervalIntegral.integral_mono_on (by linarith)
      (((hφ.pow 2).intervalIntegrable _ _).const_mul _)
      (((hi 1).const_mul 3).add ((hi (-1)).const_mul (3/2))) fun t _ => ?_
    nlinarith [sq_nonneg (2*(G t - 1*φ t) + (G t - -1*φ t))]
  have h2 : ∫ t in x..(x+2*l), φ t^2 = 12/5*(y^6*(b^2*l^3)) := by
    have := int_scale (fun r => (y^3*b*l*bump r)^2) hl x 0 2
    simp only [zero_mul, add_zero, mul_pow (y^3*b*l), intervalIntegral.integral_const_mul,
      int_bump_sq] at this
    simp only [φ, mul_pow (y^3*b*l), intervalIntegral.integral_const_mul]
    rw [this]; ring
  have h3 : 0 < y^6*(b^2*l^3) := by positivity
  by_contra! h
  have a := h true
  have a' := h false
  simp only [ite_true, Bool.false_eq_true, ite_false] at a a'
  rw [h2] at h1
  change ∫ t in x..(x+2*l), (G t - 1*φ t)^2 < _ at a
  change ∫ t in x..(x+2*l), (G t - -1*φ t)^2 < _ at a'
  linarith

/-! ### Knots that stay -/

theorem swap_knot {p q z : ℝ} {C : Bins} (h : OracleCount.IsKnot P z)
    (hp : Patch (fun _ => True) p q C) (hz : z ≤ p ∨ q ≤ z) :
    OracleCount.IsKnot (swap P p q C) z := by
  intro e he hlt
  simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter] at he
  rcases he with (he | he) | he
  · exact h e he.1 hlt
  · have := hp.proper e he
    rcases hz with hz | hz <;> linarith
  · exact h e he.1 hlt

/-- A partition of [0,1] with knots at z₁ and z₂. -/
def Kept (z₁ z₂ : ℝ) (P : Bins) : Prop :=
  FreePartition P ∧ OracleCount.IsKnot P z₁ ∧ OracleCount.IsKnot P z₂

/-- **One window.** Let P be any partition with knots on both sides of the window, in [lo,hi]. For
one of the two signs s there is a new partition with these knots that is better by a fixed amount
for every density that has the sign s at x and for which the sample has small count errors around
x. -/
theorem repair_on (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) {z₁ z₂ : ℝ}
    (hz₁ : lo ≤ z₁) (hx0 : z₁ ≤ x) (hx1 : x + 5*l ≤ z₂) (hz₂ : z₂ ≤ hi) (K : ℝ)
    (X : Fin n → ℝ) (hP : Kept z₁ z₂ P) : ∃ s, ∃ Q, Kept z₁ z₂ Q ∧
      ∀ f, Site lo hi f X x l b y K s → lossOf f X Q ≤ lossOf f X P - y^6/5*(b^2*l^3) := by
  obtain ⟨hP, kz₁, kz₂⟩ := hP
  obtain ⟨d, hd, hdx⟩ := hP.covers x ⟨by linarith, by linarith⟩
  obtain ⟨d', hd', hdx'⟩ := hP.covers (x+2*l) ⟨by linarith, by linarith⟩
  obtain ⟨k1, -, -⟩ := bin_knots hP hd
  obtain ⟨-, k3, -⟩ := bin_knots hP hd'
  have he := hdx'.2.le
  have he1 := (hP.proper _ hd').2.2
  have hsub : uIcc x (x+2*l) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hG0 := (hP.histogram_integrable X).mono_set hsub
  have hG1 := ((hP.integrate X (fun c t => (c - (K + b*(t-x)))^2) fun _ => by fun_prop).1).mono_set
    hsub
  obtain ⟨s, hs⟩ := far (y := y) hl hb hy
    (hG0.sub (Continuous.intervalIntegrable (u := fun t => K + b*(t-x)) (by fun_prop) _ _)) hG1
  have ha0 := (hP.proper _ hd).1
  have hae : d.1 < d'.2 := by linarith [hdx.1]
  have hzd : z₁ ≤ d.1 := by by_contra! h; linarith [kz₁ d hd h, hdx.2]
  have hzd' : d'.2 ≤ z₂ := kz₂ d' hd' (by linarith [hdx'.1])
  have np := new_patch (y := y) hl hdx.1 he s
  obtain ⟨r1, r2⟩ := swap_free (n := n) hP ha0 hae.le he1 k1 k3 np
  refine ⟨s, _, ⟨r1, swap_knot kz₁ np (.inl hzd), swap_knot kz₂ np (.inr hzd')⟩, fun f W => ?_⟩
  have key := W.new (hz₁.trans hzd) hdx.1 he (hzd'.trans hz₂) (H := histogram X P)
    (fun t ht => hP.histogram_eq X hd ⟨ht.1, ht.2.trans hdx.2⟩)
    (fun t ht => hP.histogram_eq X hd' ⟨hdx'.1.trans ht.1, ht.2⟩)
    (SharpRisk.hist_err_int W.cont X hP ha0 hae.le he1) (hs.trans_eq (by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])]
      ring))
  rw [r2, hP.inside_lossOf W.cont X ha0 hae he1 k1 k3]
  linarith

/-- `repair_on` when the density has the right shape on all of [0,1]: every partition of [0,1] has
knots at 0 and 1. -/
theorem repair (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) (hx0 : 0 ≤ x) (hx1 : x + 5*l ≤ 1) (K : ℝ)
    (X : Fin n → ℝ) (hP : FreePartition P) : ∃ s, ∃ Q, FreePartition Q ∧
      ∀ f, Window f X x l b y K s → lossOf f X Q ≤ lossOf f X P - y^6/5*(b^2*l^3) := by
  obtain ⟨s, Q, hQ, h⟩ := repair_on hl hb hy le_rfl le_rfl le_rfl hx0 hx1 le_rfl K X
    ⟨hP, fun e he ht => (ht.not_ge (hP.proper _ he).1).elim, fun e he _ => (hP.proper _ he).2.2⟩
  exact ⟨s, Q, hQ.1, h⟩

end OracleCount.NoUniform
