module

public import TautString.Penalty
public import Mathlib.Analysis.Convex.Deriv

/-! # The string is the shortest path in the tube

A path R here is a function on [0,1] with R(0) = 0 and R(1) = 1 inside the tube. Its length is the variation of
x ↦ (x, R x) in the plane, so R may be any function.

* `string_shortest`: the string is shorter than every other path in the tube.
* `string_convex`: for every convex φ it has the least ∫ φ(R') among the absolutely continuous paths, and it is the
  only one if φ is strictly convex.

The idea is the same in both. A convex function is above its tangent at the slope of the string. The linear parts sum to
∑ μ(vᵢ) (Dᵢ₊₁ - Dᵢ), where D is the difference of the paths at the vertices and μ is the slope of the tangent. This sum
is at least 0, since the string turns only at the walls (`turn_sum`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n m : ℕ} {X : Fin n → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {ε : ℝ} {t w : ℕ → ℝ} {R S φ : ℝ → ℝ}

/-- R runs from 0 to 1 inside the tube of radius ε. -/
structure InTube (X : Fin n → ℝ) (ε : ℝ) (R : ℝ → ℝ) : Prop where
  first : R 0 = 0
  last : R 1 = 1
  low : ∀ x ∈ Ioo (0:ℝ) 1, upCdf X x - ε ≤ R x
  high : ∀ x ∈ Ioo (0:ℝ) 1, R x ≤ loCdf X x + ε

theorem IsString.inTube (h : IsString X ε B v) : InTube X ε (path B v) :=
  ⟨path_zero _ _, h.last, h.low, h.high⟩

/-- The vertices t and the slopes w of the string, and how it turns away from a path R in the tube. -/
structure Knots (S R : ℝ → ℝ) (m : ℕ) (t w : ℕ → ℝ) : Prop where
  pos : 0 < m
  mono : Monotone t
  lt : ∀ i < m, t i < t (i+1)
  zero : t 0 = 0
  one : t m = 1
  lin : ∀ i < m, ∀ x ∈ Icc (t i) (t (i+1)), S x = S (t i) + w i * (x - t i)
  first : R 0 = S 0
  last : R 1 = S 1
  turn : ∀ i, i+1 < m → (w i ≤ w (i+1) ∧ R (t (i+1)) ≤ S (t (i+1))) ∨
    (w (i+1) ≤ w i ∧ S (t (i+1)) ≤ R (t (i+1)))

theorem IsString.knots (h : IsString X ε B v) (hR : InTube X ε R) :
    ∃ m t, Knots (path B v) R m t (fun i => v (t i, t (i+1))) ∧ ∀ i < m, (t i, t (i+1)) ∈ B := by
  obtain ⟨m, t, h1, h2, h3, h4, h5, h6, -⟩ := exists_knots h.part
  refine ⟨m, t, ⟨h1, h2, h3, h4, h5, fun i hi x hx => path_bin h.part v (h6 i hi) hx,
    by rw [hR.first, path_zero], by rw [hR.last, h.last], fun i hi => ?_⟩, h6⟩
  have h7 : t (i+1) ∈ Ioo (0:ℝ) 1 :=
    ⟨h4 ▸ (h2 (Nat.zero_le i)).trans_lt (h3 i (by omega)), h5 ▸ (h3 (i+1) hi).trans_le (h2 hi)⟩
  refine (h.turn _ (h6 i (by omega)) _ (h6 (i+1) hi) rfl).imp (fun a => ⟨a.1.le, ?_⟩) fun a => ⟨a.1.le, ?_⟩
  · rw [a.2]; exact hR.high _ h7
  · rw [a.2]; exact hR.low _ h7

namespace Knots
variable (h : Knots S R m t w)
include h

/-- Summation by parts, with the turns. -/
theorem turn_sum {μ : ℝ → ℝ} (hμ : Monotone μ) :
    0 ≤ ∑ i ∈ Finset.range m, μ (w i) * ((R (t (i+1)) - R (t i)) - (S (t (i+1)) - S (t i))) := by
  let D (i : ℕ) := R (t i) - S (t i)
  have key (j : ℕ) (hj : j < m) : μ (w j) * D (j+1) ≤
      ∑ i ∈ Finset.range (j+1), μ (w i) * ((R (t (i+1)) - R (t i)) - (S (t (i+1)) - S (t i))) := by
    induction j with
    | zero =>
      have : D 0 = 0 := by simp only [D, h.zero, h.first, sub_self]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      refine le_of_eq ?_
      simp only [D] at this ⊢
      linear_combination μ (w 0) * this
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 : 0 ≤ (μ (w j) - μ (w (j+1))) * D (j+1) := by
        rcases h.turn j hj with ⟨a, b⟩ | ⟨a, b⟩
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hμ a)) (sub_nonpos.mpr b)
        · exact mul_nonneg (sub_nonneg.mpr (hμ a)) (sub_nonneg.mpr b)
      have h3 : μ (w (j+1)) * ((R (t (j+1+1)) - R (t (j+1))) - (S (t (j+1+1)) - S (t (j+1)))) =
          μ (w (j+1)) * D (j+1+1) - μ (w (j+1)) * D (j+1) := by simp only [D]; ring
      rw [h3]; linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, (Nat.sub_add_cancel h.pos).symm⟩
  have h1 := key k (by omega)
  have : D (k+1) = 0 := by simp only [D, h.one, h.last, sub_self]
  rwa [this, mul_zero] at h1

/-- A path with the slopes of the string is the string. -/
theorem same (hl : ∀ i < m, ∀ x ∈ Icc (t i) (t (i+1)), R x = R (t i) + w i * (x - t i)) :
    ∀ x ∈ Icc (0:ℝ) 1, R x = S x := by
  have hk (i : ℕ) (hi : i ≤ m) : R (t i) = S (t i) := by
    induction i with
    | zero => rw [h.zero, h.first]
    | succ i ih =>
      have h1 : t (i+1) ∈ Icc (t i) (t (i+1)) := ⟨(h.lt i hi).le, le_rfl⟩
      rw [hl i hi _ h1, h.lin i hi _ h1, ih (by omega)]
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hx1
  · exact h.last
  obtain ⟨i, hi, h1⟩ : ∃ i < m, x ∈ Icc (t i) (t (i+1)) := by
    classical
    have hex : ∃ i, x < t i := ⟨m, by rwa [h.one]⟩
    have h0 : Nat.find hex ≠ 0 := fun h0 => by
      have := Nat.find_spec hex
      rw [h0, h.zero] at this; linarith [hx.1]
    have h2 : Nat.find hex ≤ m := Nat.find_min' hex (by rwa [h.one])
    refine ⟨Nat.find hex - 1, by omega, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact (Nat.find_spec hex).le
  rw [hl i hi x h1, h.lin i hi x h1, hk i hi.le]

/-- If the excess over the tangent is at least 0 in every bin, and the sum is at most 0, then every excess is 0. -/
theorem excess {μ : ℝ → ℝ} (hμ : Monotone μ) {c : ℝ → ℝ} {V : ℕ → ℝ}
    (hV : ∀ i < m, c (w i) * (t (i+1) - t i) + μ (w i) * ((R (t (i+1)) - R (t i)) - (S (t (i+1)) - S (t i))) ≤ V i) :
    ∑ i ∈ Finset.range m, c (w i) * (t (i+1) - t i) ≤ ∑ i ∈ Finset.range m, V i ∧
    (∑ i ∈ Finset.range m, V i ≤ ∑ i ∈ Finset.range m, c (w i) * (t (i+1) - t i) → ∀ i < m,
      V i = c (w i) * (t (i+1) - t i) + μ (w i) * ((R (t (i+1)) - R (t i)) - (S (t (i+1)) - S (t i)))) := by
  have h1 := h.turn_sum hμ
  have h2 := Finset.sum_le_sum fun i hi => hV i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib] at h2
  refine ⟨by linarith, fun h3 i hi => ?_⟩
  refine (((Finset.sum_eq_sum_iff_of_le fun i hi => hV i (Finset.mem_range.mp hi)).mp ?_) i
    (Finset.mem_range.mpr hi)).symm
  rw [Finset.sum_add_distrib]; linarith

end Knots

/-! ### Length -/

/-- The length of the graph of R over [a,b], as a curve in the plane. -/
def arc (R : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ := eVariationOn (fun x => (!₂[x, R x] : EuclideanSpace ℝ (Fin 2))) (Icc a b)

/-- The length of a chord. -/
def chord (R : ℝ → ℝ) (a b : ℝ) : ℝ := √((b-a)^2 + (R b - R a)^2)

theorem edist_graph (R : ℝ → ℝ) (a b : ℝ) :
    edist (!₂[a, R a] : EuclideanSpace ℝ (Fin 2)) !₂[b, R b] = ENNReal.ofReal (chord R a b) := by
  rw [edist_comm, edist_dist, EuclideanSpace.dist_eq]
  simp [chord, Real.dist_eq, sq_abs]

theorem chord_le (R : ℝ → ℝ) {a x b : ℝ} (hx : x ∈ Icc a b) :
    ENNReal.ofReal (chord R a x + chord R x b) ≤ arc R a b := by
  rw [ENNReal.ofReal_add (by exact Real.sqrt_nonneg _) (by exact Real.sqrt_nonneg _), ← edist_graph, ← edist_graph, arc,
    ← univ_inter (Icc a b), ← eVariationOn.Icc_add_Icc _ hx.1 hx.2 (mem_univ x), univ_inter, univ_inter]
  let γ (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, R x]
  exact add_le_add (eVariationOn.edist_le γ (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1))
    (eVariationOn.edist_le γ (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2))

/-- √(1+v²) and its derivative. -/
def unitLen (v : ℝ) : ℝ := √(1 + v^2)
def tilt (v : ℝ) : ℝ := v / unitLen v

theorem unitLen_pos (v : ℝ) : 0 < unitLen v := Real.sqrt_pos.mpr (by positivity)
theorem unitLen_sq (v : ℝ) : unitLen v ^ 2 = 1 + v^2 := Real.sq_sqrt (by positivity)

/-- A chord is above the tangent at the slope v, and equal to it only for the slope v. -/
theorem chord_tangent (R : ℝ → ℝ) (a b v : ℝ) :
    unitLen v * (b-a) + tilt v * (R b - R a - v * (b-a)) ≤ chord R a b ∧
    (chord R a b ≤ unitLen v * (b-a) + tilt v * (R b - R a - v * (b-a)) → R b = R a + v * (b-a)) := by
  have h1 := unitLen_pos v
  have h2 := unitLen_sq v
  have e : unitLen v * (b-a) + tilt v * (R b - R a - v * (b-a)) = ((b-a) + v * (R b - R a)) / unitLen v := by
    rw [tilt]; field_simp; rw [h2]; ring
  have h3 : 0 ≤ chord R a b := Real.sqrt_nonneg _
  have h4 : chord R a b ^ 2 = (b-a)^2 + (R b - R a)^2 := Real.sq_sqrt (by positivity)
  have h5 : (chord R a b * unitLen v)^2 - ((b-a) + v * (R b - R a))^2 = (R b - R a - v * (b-a))^2 := by
    rw [mul_pow, h2, h4]; ring
  have h6 := mul_nonneg h3 h1.le
  rw [e, div_le_iff₀ h1, le_div_iff₀ h1]
  have h7 : (b-a) + v * (R b - R a) ≤ chord R a b * unitLen v :=
    le_of_sq_le_sq (by linarith [sq_nonneg (R b - R a - v * (b-a))]) h6
  refine ⟨h7, fun h8 => ?_⟩
  have : R b - R a - v * (b-a) = 0 := by
    rw [le_antisymm h8 h7, sub_self] at h5
    exact pow_eq_zero_iff two_ne_zero |>.mp h5.symm
  linarith

theorem unitLen_tangent (u v : ℝ) : unitLen u + tilt u * (v - u) ≤ unitLen v := by
  simpa [chord, unitLen] using (chord_tangent (fun x => v * x) 0 1 u).1

theorem tilt_mono : Monotone tilt := fun u v huv => by
  rcases huv.eq_or_lt with rfl | h
  · exact le_rfl
  have h1 := unitLen_tangent u v
  have h2 := unitLen_tangent v u
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr h)

theorem arc_line {a b v : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, S x = S a + v * (x - a)) :
    arc S a b ≤ ENNReal.ofReal (unitLen v * (b-a)) := by
  have hl : LipschitzOnWith (unitLen v).toNNReal (fun x => (!₂[x, S x] : EuclideanSpace ℝ (Fin 2))) (Icc a b) := by
    intro x hx y hy
    rw [edist_graph, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (unitLen_pos v).le,
      ← ENNReal.ofReal_mul (unitLen_pos v).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [chord, h x hx, h y hy, unitLen, Real.dist_eq, abs_sub_comm, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have h1 := hl.comp_eVariationOn_le (g := id) (s := Icc a b) (fun x hx => hx)
  refine h1.trans (le_of_eq ?_)
  have h2 := (monotone_id (α := ℝ)).monotoneOn (Icc a b) |>.eVariationOn_eq (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab)
  rw [inter_self] at h2
  rw [h2, id, id, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (unitLen_pos v).le,
    ← ENNReal.ofReal_mul (unitLen_pos v).le]

/-- **The string is the only shortest path in the tube.** -/
theorem Knots.shortest (h : Knots S R m t w) : arc S 0 1 ≠ ⊤ ∧ arc S 0 1 ≤ arc R 0 1 ∧
    (arc R 0 1 ≤ arc S 0 1 → ∀ x ∈ Icc (0:ℝ) 1, R x = S x) := by
  have hsum (Q : ℝ → ℝ) : arc Q 0 1 = ∑ i ∈ Finset.range m, arc Q (t i) (t (i+1)) := by
    simp only [arc]; rw [eVariationOn.sum' _ h.mono, h.zero, h.one]
  have hS : arc S 0 1 ≤ ENNReal.ofReal (∑ i ∈ Finset.range m, unitLen (w i) * (t (i+1) - t i)) := by
    rw [hsum, ENNReal.ofReal_sum_of_nonneg fun i hi =>
      mul_nonneg (unitLen_pos _).le (sub_nonneg.mpr (h.lt i (Finset.mem_range.mp hi)).le)]
    exact Finset.sum_le_sum fun i hi => arc_line (h.lt i (Finset.mem_range.mp hi)).le
      (h.lin i (Finset.mem_range.mp hi))
  have hS0 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  refine ⟨hS0, ?_⟩
  by_cases htop : arc R 0 1 = ⊤
  · rw [htop]; exact ⟨le_top, fun h1 => absurd (top_le_iff.mp h1) hS0⟩
  have hfin (i : ℕ) (hi : i < m) : arc R (t i) (t (i+1)) ≠ ⊤ := by
    rw [hsum] at htop
    exact fun h1 => htop (ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_range.mpr hi, h1⟩)
  let V (i : ℕ) := (arc R (t i) (t (i+1))).toReal
  have hR : arc R 0 1 = ENNReal.ofReal (∑ i ∈ Finset.range m, V i) := by
    rw [hsum, ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i hi => (ENNReal.ofReal_toReal (hfin i (Finset.mem_range.mp hi))).symm
  have hlin (i : ℕ) (hi : i < m) : S (t (i+1)) - S (t i) = w i * (t (i+1) - t i) := by
    rw [h.lin i hi _ (right_mem_Icc.mpr (h.lt i hi).le)]; ring
  have hch (i : ℕ) (hi : i < m) {x} (hx : x ∈ Icc (t i) (t (i+1))) :
      chord R (t i) x + chord R x (t (i+1)) ≤ V i :=
    (ENNReal.ofReal_le_iff_le_toReal (hfin i hi)).mp (chord_le R hx)
  obtain ⟨h1, h2⟩ := h.excess (c := unitLen) (V := V) tilt_mono fun i hi => by
    have := hch i hi (left_mem_Icc.mpr (h.lt i hi).le)
    rw [hlin i hi]
    refine (chord_tangent R (t i) (t (i+1)) (w i)).1.trans (le_trans ?_ this)
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  refine ⟨hR ▸ hS.trans (ENNReal.ofReal_le_ofReal h1), fun h3 => ?_⟩
  have h0 : 0 ≤ ∑ i ∈ Finset.range m, unitLen (w i) * (t (i+1) - t i) := Finset.sum_nonneg fun i hi =>
    mul_nonneg (unitLen_pos _).le (sub_nonneg.mpr (h.lt i (Finset.mem_range.mp hi)).le)
  have h4 := h2 ((ENNReal.ofReal_le_ofReal_iff h0).mp (hR ▸ h3.trans hS))
  refine h.same fun i hi x hx => ?_
  have h5 := hch i hi hx
  rw [h4 i hi, hlin i hi] at h5
  have h6 := (chord_tangent R x (t (i+1)) (w i)).1
  refine (chord_tangent R (t i) x (w i)).2 ?_
  linarith

theorem IsString.shortest (h : IsString X ε B v) (hR : InTube X ε R) : arc (path B v) 0 1 ≠ ⊤ ∧
    arc (path B v) 0 1 ≤ arc R 0 1 ∧
    (arc R 0 1 ≤ arc (path B v) 0 1 → ∀ x ∈ Icc (0:ℝ) 1, R x = path B v x) :=
  let ⟨_, _, h1, _⟩ := h.knots hR
  h1.shortest

/-! ### Convex functions of the slope -/

/-- The slope of the right tangent of φ. -/
def tangent (φ : ℝ → ℝ) (u : ℝ) : ℝ := derivWithin φ (Ioi u) u

theorem tangent_mono (hφ : ConvexOn ℝ univ φ) : Monotone (tangent φ) := by
  have := hφ.monotoneOn_rightDeriv
  rwa [interior_univ, monotoneOn_univ] at this

theorem tangent_le (hφ : ConvexOn ℝ univ φ) (u y : ℝ) : φ u + tangent φ u * (y - u) ≤ φ y := by
  have hu : u ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy u y with h | rfl | h
  · have := hφ.rightDeriv_le_slope_of_mem_interior hu (mem_univ y) h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at this
    unfold tangent; linarith
  · simp
  · have := (hφ.slope_le_leftDeriv_of_mem_interior (mem_univ y) hu h).trans
      (hφ.leftDeriv_le_rightDeriv_of_mem_interior hu)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at this
    unfold tangent; linarith

theorem tangent_lt (hφ : StrictConvexOn ℝ univ φ) {u y : ℝ} (h : φ y ≤ φ u + tangent φ u * (y - u)) : y = u := by
  by_contra hne
  have h1 := hφ.2 (mem_univ u) (mem_univ y) (Ne.symm hne) (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have h2 := tangent_le hφ.convexOn u ((1/2:ℝ) • u + (1/2:ℝ) • y)
  simp only [smul_eq_mul] at h1 h2
  have e : tangent φ u * (1/2 * u + 1/2 * y - u) = 1/2 * (tangent φ u * (y - u)) := by ring
  linarith

/-- The same for ∫ φ(R'). -/
theorem Knots.convex (h : Knots S R m t w) {s : ℝ → ℝ} (hs : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), s x = w i)
    (hφ : ConvexOn ℝ univ φ) (hR : AbsolutelyContinuousOnInterval R 0 1)
    (hi : IntervalIntegrable (fun x => φ (deriv R x)) volume 0 1) :
    ∫ x in (0:ℝ)..1, φ (s x) ≤ ∫ x in (0:ℝ)..1, φ (deriv R x) ∧
    (StrictConvexOn ℝ univ φ → ∫ x in (0:ℝ)..1, φ (deriv R x) ≤ ∫ x in (0:ℝ)..1, φ (s x) →
      ∀ x ∈ Icc (0:ℝ) 1, R x = S x) := by
  have ht (i : ℕ) (hm : i ≤ m) : t i ∈ Icc (0:ℝ) 1 := ⟨h.zero ▸ h.mono (Nat.zero_le i), h.one ▸ h.mono hm⟩
  have hsub {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
  have hd : IntervalIntegrable (deriv R) volume 0 1 := hR.intervalIntegrable_deriv
  have hconst (i : ℕ) (hm : i < m) : ∀ᵐ x, x ∈ uIoc (t i) (t (i+1)) → φ (s x) = φ (w i) := by
    have h3 : ∀ᵐ x : ℝ, x ≠ t (i+1) := by simp [ae_iff, measure_singleton]
    filter_upwards [h3] with x hx hx'
    rw [uIoc_of_le (h.lt i hm).le] at hx'
    rw [hs i hm x ⟨hx'.1.le, hx'.2.lt_of_ne hx⟩]
  have hsi (i : ℕ) (hm : i < m) : IntervalIntegrable (fun x => φ (s x)) volume (t i) (t (i+1)) :=
    (intervalIntegrable_const (c := φ (w i))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ((hconst i hm).mono fun x hx hx' => (hx hx').symm))
  have sum (F : ℝ → ℝ) (hF : ∀ i < m, IntervalIntegrable F volume (t i) (t (i+1))) :
      ∑ i ∈ Finset.range m, ∫ x in t i..t (i+1), F x = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hF, h.zero, h.one]
  have hin (i : ℕ) (hm : i < m) : IntervalIntegrable (fun x => φ (deriv R x)) volume (t i) (t (i+1)) :=
    hi.mono_set (hsub (ht i hm.le) (ht (i+1) hm))
  have hdn (i : ℕ) (hm : i < m) : IntervalIntegrable (deriv R) volume (t i) (t (i+1)) :=
    hd.mono_set (hsub (ht i hm.le) (ht (i+1) hm))
  have ftc {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : ∫ x in a..b, deriv R x = R b - R a :=
    (hR.mono (hsub ha hb)).integral_deriv_eq_sub
  have hlin (i : ℕ) (hm : i < m) : S (t (i+1)) - S (t i) = w i * (t (i+1) - t i) := by
    rw [h.lin i hm _ (right_mem_Icc.mpr (h.lt i hm).le)]; ring
  have hTi (i : ℕ) (hm : i < m) : IntervalIntegrable
      (fun x => φ (w i) + tangent φ (w i) * (deriv R x - w i)) volume (t i) (t (i+1)) :=
    intervalIntegrable_const.add (((hdn i hm).sub intervalIntegrable_const).const_mul _)
  have hT (i : ℕ) (hm : i < m) : ∫ x in t i..t (i+1), (φ (w i) + tangent φ (w i) * (deriv R x - w i)) =
      φ (w i) * (t (i+1) - t i) +
        tangent φ (w i) * ((R (t (i+1)) - R (t i)) - (S (t (i+1)) - S (t i))) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (((hdn i hm).sub intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hdn i hm) intervalIntegrable_const, ftc (ht i hm.le) (ht (i+1) hm),
      intervalIntegral.integral_const, intervalIntegral.integral_const, hlin i hm]
    simp only [smul_eq_mul]; ring
  have hsum : ∑ i ∈ Finset.range m, φ (w i) * (t (i+1) - t i) = ∫ x in (0:ℝ)..1, φ (s x) := by
    rw [← sum _ hsi]
    refine Finset.sum_congr rfl fun i hm => ?_
    rw [intervalIntegral.integral_congr_ae (hconst i (Finset.mem_range.mp hm)), intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  obtain ⟨h1, h2⟩ := h.excess (c := φ) (V := fun i => ∫ x in t i..t (i+1), φ (deriv R x)) (tangent_mono hφ)
    fun i hm => by
      rw [← hT i hm]
      exact intervalIntegral.integral_mono (h.lt i hm).le (hTi i hm) (hin i hm) fun x => tangent_le hφ _ _
  rw [hsum, sum _ hin] at h1 h2
  refine ⟨h1, fun hφ' h3 => h.same fun i hm x hx => ?_⟩
  have h4 := h2 h3 i hm
  rw [← hT i hm, ← sub_eq_zero, ← intervalIntegral.integral_sub (hin i hm) (hTi i hm),
    intervalIntegral.integral_of_le (h.lt i hm).le, integral_eq_zero_iff_of_nonneg
      (fun x => sub_nonneg.mpr (tangent_le hφ _ _)) ((hin i hm).sub (hTi i hm)).1] at h4
  have h5 : ∫ y in t i..x, deriv R y = ∫ _ in t i..x, w i := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h4] with y hy hy'
    rw [uIoc_of_le hx.1] at hy'
    have := hy ⟨hy'.1, hy'.2.trans hx.2⟩
    simp only [Pi.zero_apply] at this
    exact tangent_lt hφ' (by linarith)
  rw [ftc (ht i hm.le) ⟨(ht i hm.le).1.trans hx.1, hx.2.trans (ht (i+1) hm).2⟩,
    intervalIntegral.integral_const, smul_eq_mul] at h5
  linarith

theorem IsString.convex (h : IsString X ε B v) (hR : InTube X ε R) (hφ : ConvexOn ℝ univ φ)
    (hc : AbsolutelyContinuousOnInterval R 0 1)
    (hi : IntervalIntegrable (fun x => φ (deriv R x)) volume 0 1) :
    ∫ x in (0:ℝ)..1, φ (stepFn B v x) ≤ ∫ x in (0:ℝ)..1, φ (deriv R x) ∧
    (StrictConvexOn ℝ univ φ → ∫ x in (0:ℝ)..1, φ (deriv R x) ≤ ∫ x in (0:ℝ)..1, φ (stepFn B v x) →
      ∀ x ∈ Icc (0:ℝ) 1, R x = path B v x) :=
  let ⟨_, _, h1, h2⟩ := h.knots hR
  h1.convex (fun i hi _ hx => stepFn_eq h.part v (h2 i hi) hx) hφ hc hi

/-- The length is of this kind. -/
theorem unitLen_convex : StrictConvexOn ℝ univ unitLen := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hne {u z : ℝ} (h : z ≠ u) : unitLen u + tilt u * (z - u) < unitLen z := by
    refine (unitLen_tangent u z).lt_of_ne fun h1 => h ?_
    have := (chord_tangent (fun x => z * x) 0 1 u).2
    simp only [mul_zero, mul_one, sub_zero, zero_add] at this
    exact this (le_of_eq (by rw [h1, chord, unitLen]; simp))
  set u := a*x + b*y
  have e1 : x - u = b * (x - y) := by simp only [u]; linear_combination (-x) * hab
  have e2 : y - u = -(a * (x - y)) := by simp only [u]; linear_combination (-y) * hab
  have h0 := sub_ne_zero.mpr hxy
  have h1 := mul_lt_mul_of_pos_left (hne (u := u) (z := x) (sub_ne_zero.mp (by rw [e1]; positivity))) ha
  have h2 := mul_lt_mul_of_pos_left (hne (u := u) (z := y)
    (sub_ne_zero.mp (by rw [e2]; exact neg_ne_zero.mpr (by positivity)))) hb
  rw [e1] at h1
  rw [e2] at h2
  have h3 : unitLen u = a * unitLen u + b * unitLen u := by rw [← add_mul, hab, one_mul]
  nlinarith

end OracleCount.TautString
