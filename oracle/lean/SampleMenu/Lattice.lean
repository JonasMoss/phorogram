module

public import GridGeneral.PlacedLimit

/-! # The knots of a placement in a good block

A block [u,u+h] on which the distribution function of the placement s is within θ/G of a line with
slope ρ. There the knots are within θ d of a lattice with spacing d = 1/(G ρ), counted from the
first knot of the block. So they are close to one of finitely many lattices that start near u. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {s : ℝ → ℝ} {c u h ρ θ d : ℝ} {G m K : ℕ} {p : ℕ → ℝ}

open Classical in
/-- The first point of the mesh at or after y. -/
def firstAt (p : ℕ → ℝ) (G : ℕ) (y : ℝ) : ℕ := if h : ∃ i, i ≤ G ∧ y ≤ p i then Nat.find h else G

theorem firstAt_spec (hp : Mesh p G) {y : ℝ} (hy : y ≤ 1) : firstAt p G y ≤ G ∧
    y ≤ p (firstAt p G y) ∧ ∀ i < firstAt p G y, p i < y := by
  classical
  have h : ∃ i, i ≤ G ∧ y ≤ p i := ⟨G, le_rfl, by rw [hp.last]; exact hy⟩
  rw [firstAt, dite_eq_left h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun i hi => ?_⟩
  by_contra h1
  exact Nat.find_min h hi ⟨hi.le.trans (Nat.find_spec h).1, not_lt.1 h1⟩

theorem firstAt_le (hp : Mesh p G) {y : ℝ} (hy : y ≤ 1) {i : ℕ} (h : y ≤ p i) :
    firstAt p G y ≤ i := by
  by_contra h1
  exact absurd h (not_le.2 ((firstAt_spec hp hy).2.2 i (not_le.1 h1)))

theorem firstAt_mono (hp : Mesh p G) {y z : ℝ} (hyz : y ≤ z) (hz : z ≤ 1) :
    firstAt p G y ≤ firstAt p G z :=
  firstAt_le hp (hyz.trans hz) (hyz.trans (firstAt_spec hp hz).2.1)

/-- The distribution function of s is nearly linear on the block. -/
def Nearly (s : ℝ → ℝ) (u h ρ e : ℝ) : Prop :=
  ∀ x y, u ≤ x → x ≤ y → y ≤ u + h → |prim s y - prim s x - ρ * (y-x)| ≤ e

section
variable (hs : Placement s c) (hc : 0 < c) (hG : 0 < G) (hp : Mesh p G)
  (hm : ∀ i ≤ G, prim s (p i) = i / G) (hu : 0 ≤ u) (hu1 : u + h ≤ 1) (hρ : 0 < ρ)
  (hθ : 0 ≤ θ) (hN : Nearly s u h ρ (θ/G)) (hd : d = 1/(G*ρ))
include hs hc hG hp hm hu hu1 hρ hθ hN hd

/-- The first knot of the block. -/
theorem first_knot (hh : (1+θ)*d ≤ h) :
    u ≤ p (firstAt p G u) ∧ p (firstAt p G u) ≤ u + (1+θ)*d := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hd0 : 0 < d := by rw [hd]; positivity
  have hu2 : u ≤ 1 := by nlinarith
  obtain ⟨h1, h2, h3⟩ := firstAt_spec hp hu2
  refine ⟨h2, ?_⟩
  set k := firstAt p G u
  rcases Nat.eq_zero_or_pos k with h4 | h4
  · rw [h4, hp.first]; nlinarith
  have h5 := h3 (k-1) (by omega)
  have hy : u + (1+θ)*d ∈ Icc (0:ℝ) 1 := ⟨by nlinarith, by linarith⟩
  refine (hs.le_iff hc (hp.win_all.mem h1) hy).1 ?_
  rw [hm k h1]
  have h6 := (hs.le_iff hc (hp.win_all.mem (show k-1 ≤ G by omega)) ⟨hu, hu2⟩).2 h5.le
  rw [hm _ (by omega)] at h6
  have h7 := abs_le.1 (hN u (u + (1+θ)*d) le_rfl (by nlinarith) (by linarith))
  have h8 : ρ * (u + (1+θ)*d - u) = 1/G + θ/G := by rw [hd]; field_simp; ring
  rw [h8] at h7
  have h9 : ((k-1:ℕ):ℝ)/G + 1/G = k/G := by
    rw [← add_div]; congr 1; exact_mod_cast Nat.sub_add_cancel h4
  linarith [h7.1]

/-- The next m knots. -/
theorem next_knots (hh : (m+2)*d ≤ h) (hθ2 : θ ≤ 1/2) {i : ℕ} (hi : i ≤ m) :
    firstAt p G u + i ≤ G ∧
      |p (firstAt p G u + i) - (p (firstAt p G u) + i*d)| ≤ θ*d := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hd0 : 0 < d := by rw [hd]; positivity
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := i.cast_nonneg
  obtain ⟨h1, h2⟩ := first_knot hs hc hG hp hm hu hu1 hρ hθ hN hd (by nlinarith)
  have hkG := (firstAt_spec hp (show u ≤ 1 by nlinarith)).1
  set k := firstAt p G u
  let y := p k + (i+θ)*d
  have hy1 : p k ≤ y := by simp only [y]; nlinarith [mul_nonneg (add_nonneg hi0 hθ) hd0.le]
  have hy2 : y ≤ u + h := by
    have : (1+θ)*d + (i+θ)*d ≤ (m+2)*d := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
    simp only [y]; linarith
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h3 := abs_le.1 (hN (p k) y h1 hy1 hy2)
  have h4 : ρ * (y - p k) = i/G + θ/G := by simp only [y]; rw [hd]; field_simp; ring
  rw [h4, hm k hkG] at h3
  have h5 : ((k+i:ℕ):ℝ)/G ≤ prim s y := by push_cast; rw [add_div]; linarith [h3.1]
  have h6 : k + i ≤ G := by
    have h7 : prim s y ≤ 1 := by
      have := (hs.le_iff hc hy ⟨zero_le_one, le_rfl⟩).2 hy.2
      rwa [show prim s 1 = 1 from hs.mass] at this
    have := (div_le_one hG').1 (h5.trans h7)
    exact_mod_cast this
  refine ⟨h6, ?_⟩
  have h7 : p (k+i) ≤ y := (hs.le_iff hc (hp.win_all.mem h6) hy).1 (by rw [hm _ h6]; exact h5)
  have h8 := hN (p k) (p (k+i)) h1 (hp.win_all.le (by omega) h6) (h7.trans hy2)
  rw [hm _ h6, hm k hkG] at h8
  have h9 : p (k+i) - (p k + i*d) =
      -(((k+i:ℕ):ℝ)/G - (k:ℝ)/G - ρ*(p (k+i) - p k)) * (1/ρ) := by
    rw [hd]; push_cast; field_simp; ring
  rw [h9, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1/ρ)]
  refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq ?_
  rw [hd]; field_simp

/-- **The nearest phase.** The knots are within (2/K) d of one of K+1 lattices. -/
theorem near_phase (hK : 0 < K) (hθK : θ ≤ 1/(2*K)) (hh : (m+2)*d ≤ h) : ∃ j ≤ K, ∀ i ≤ m,
    firstAt p G u + i ≤ G ∧
      |p (firstAt p G u + i) - pt (u + j/K*d) d i| ≤ 2/K*d := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hd0 : 0 < d := by rw [hd]; positivity
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  have hθ2 : θ ≤ 1/2 := hθK.trans (one_div_le_one_div_of_le two_pos (by linarith))
  obtain ⟨h1, h2⟩ := first_knot hs hc hG hp hm hu hu1 hρ hθ hN hd (by nlinarith)
  set k := firstAt p G u with hk
  set v := (p k - u)/d
  have hv0 : 0 ≤ v := div_nonneg (by linarith) hd0.le
  have hv : p k = u + v*d := by simp only [v]; field_simp; ring
  have hv1 : v ≤ 1+θ := by rw [hv] at h2; nlinarith
  refine ⟨⌊K*v⌋₊, ?_, fun i hi => ?_⟩
  · refine Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 ?_)
    push_cast
    have : K*θ ≤ 1/2 := by
      rw [le_div_iff₀ (by positivity)] at hθK; linarith
    nlinarith
  · obtain ⟨h3, h4⟩ := next_knots hs hc hG hp hm hu hu1 hρ hθ hN hd hh hθ2 hi
    rw [← hk] at h3 h4
    refine ⟨h3, ?_⟩
    have a1 := Nat.floor_le (show 0 ≤ K*v by positivity)
    have a2 := Nat.lt_floor_add_one (K*v)
    set j := ⌊K*v⌋₊
    have b1 : (j:ℝ)/K ≤ v := by rw [div_le_iff₀ hK']; linarith
    have b2 : v ≤ (j:ℝ)/K + 1/K := by rw [← add_div, le_div_iff₀ hK']; linarith
    have b3 : θ + 1/K ≤ 2/K := by
      have : 1/(2*(K:ℝ)) ≤ 1/K := one_div_le_one_div_of_le hK' (by linarith)
      have e : (2:ℝ)/K = 1/K + 1/K := by ring
      linarith
    have b4 : θ*d + 1/K*d ≤ 2/K*d := by rw [← add_mul]; gcongr
    have b5 := mul_le_mul_of_nonneg_right b1 hd0.le
    have b6 := mul_le_mul_of_nonneg_right b2 hd0.le
    rw [add_mul] at b6
    have b7 := abs_le.1 h4
    rw [hv] at b7
    rw [abs_le, pt]
    constructor <;> linarith [b7.1, b7.2]

end

end OracleCount.SampleMenu
