module
public import GridH1.ThreeBands

/-! Integer powers of x = n^(1/240) for all three windows. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

structure WindowBase (n G Q : ℕ) (x H : ℝ) : Prop where
  size : (n:ℝ) = x^240
  grid : x^319 ≤ G
  up : G ≤ n^2
  qpos : 0 < Q
  trials : (Q:ℝ) ≤ G*(1/x^174)
  radius : x^26 ≤ H
  height : H ≤ x*x^32
  eq : H^2 = (n:ℝ)/G*Q

structure WindowScale (n G Q : ℕ) (x R v H y κ : ℝ) : Prop where
  base : WindowBase n G Q x H
  den : 0 < R
  low : x^55 ≤ y
  high : y ≤ x^80
  mesh : x*(y^2)^2 ≤ G
  band : (n:ℝ)/G*R^2 ≤ y^2/κ
  thick : 0 ≤ v
  thin : v ≤ 1/(x*y^2)

variable {n G Q : ℕ} {x R v H a C L : ℝ}

theorem WindowScale.geometry (ha : a ≠ 0) (hc : 0 ≤ C) (hl : 0 < L) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ x : ℝ in atTop, ∀ n G Q R v H y, WindowScale n G Q x R v H y κ →
      ∀ N, width N ≤ L*(1/y^2) →
      BandGeometry n G N a C R v (|a|/4096*(1/y^2)) (1/y^2) H := by
  let e := |a|/4096
  have ap := abs_pos.mpr ha
  have ep : 0 < e := by unfold e; positivity
  let B := 2*(|a| *(L+(L+1)/8))+e
  have bp : 0 < B := by unfold B; positivity
  refine ⟨4*B+1,by linarith,?_⟩
  filter_upwards [eventually_gt_atTop 1,grow (1/e) (by decide : 0 < 1),
    grow (2*e*L) (by decide : 0 < 6),
    grow ((C+2*e)*32/|a|) (by decide : 0 < 1),grow (|a|/32) (by decide : 0 < 6)]
    with x hx small ch me de n G Q R v H y s N hN
  have xp : 0 < x := by linarith
  have yl := s.low
  have yp := (show 0 < x^55 by positivity).trans_le yl
  have yo := (one_le_pow₀ hx.le).trans yl
  have gp := (show 0 < x^319 by positivity).trans_le s.base.grid
  have rp := s.den
  have vp := s.thick
  have vs : v ≤ e*(1/y^2) := by
    refine s.thin.trans ?_
    field_simp
    rw [pow_one] at small
    linarith only [(div_lt_iff₀ ep).mp small]
  have vh : v+e*(1/y^2) ≤ 2*e*(1/y^2) := by linarith
  refine ⟨ha,vp,by positivity,?_,?_,?_,?_,?_⟩
  · have up : 2*(|a| *(width N+(width N+1/y^2)/8))+v ≤ B/y^2 := by
      calc
        _ ≤ 2*(|a| *(L*(1/y^2)+(L*(1/y^2)+1/y^2)/8))+e*(1/y^2) := by gcongr
        _ = _ := by unfold B; ring
    have np : 0 < (n:ℝ) := by rw [s.base.size]; positivity
    refine up.trans_lt ?_
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ (by positivity)]
    calc
      _ ≤ B/y^2*4*(y^2/(4*B+1)) := by gcongr; exact s.band
      _ < 1 := by field_simp; linarith
  · exact vh.trans_eq (by unfold e; ring)
  · refine le_trans ?_ s.base.radius
    rw [s.base.size]
    calc
      _ ≤ x^240*(2*e*(1/y^2))*(L*(1/y^2)) := by gcongr; exact (width_pos _).le
      _ ≤ x^240*(2*e*(1/(x^55)^2))*(L*(1/(x^55)^2)) := by gcongr
      _ ≤ _ := by field_simp; linarith only [ch]
  · have vl : v+e*(1/y^2) ≤ 2*e := vh.trans (mul_le_of_le_one_right (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ yo) |>.trans (by norm_num)))
    calc
      _ ≤ (C+2*e)*((n:ℝ)/(x*(y^2)^2)) := by gcongr; exact s.mesh
      _ ≤ _ := by
        have np : (0:ℝ) < n := by rw [s.base.size]; positivity
        rw [pow_one] at me
        field_simp
        linarith only [(div_lt_iff₀ ap).mp me]
  · refine le_trans ?_ s.base.radius
    rw [s.base.size]
    calc
      _ ≤ x^240*(|a| *(1/(x^55)^2)^2/32) := by gcongr
      _ ≤ _ := by field_simp; linarith only [de]

variable {ε u B A : ℝ}
theorem window_cut (c : ℕ) (he : 0 < ε) (hu : 0 < u) (ha : 0 ≤ A) (hb : 0 < B) :
    ∃ (r : ℕ) (τ ρ : ℝ), 0 < τ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      2*r*((2*(c:ℝ)+1)*(2*ρ)) ≤ u ∧
      ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x^55 ≤ y → ∀ n N : ℕ, 1/y^2 ≤ width N → 1+log n ≤ τ*(x^40*y) →
      B*(1+log n) + 2*(2*(c:ℝ)+1)*(A*√(x^80)*(3*√((2:ℝ)^(N+1-r)))) ≤ u*(x^40*y)*ε := by
  let F := 2*(2*(c:ℝ)+1)*A*3
  let b := u*ε/(2*(F+1))
  have fp : 0 ≤ F := by unfold F; positivity
  have bp : 0 < b := by unfold b; positivity
  have bnd : F*b ≤ u*ε/2 := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_pos hu he]
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2/b^2) (by norm_num : (1:ℝ)<2)
  let τ := u*ε/(2*B)
  let d := 2*(r:ℝ)*(2*c+1)*2
  have dp : 0 ≤ d := by unfold d; positivity
  refine ⟨r,τ,min 1 (u/(d+1)),by unfold τ; positivity,by positivity,min_le_left _ _,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < d+1)).mp (min_le_right 1 (u/(d+1)))
    have pos : 0 < min 1 (u/(d+1)) := by positivity
    unfold d at h pos
    linarith
  filter_upwards [grow ((2:ℝ)^r) (by decide : 0 < 110),eventually_gt_atTop 0]
    with x big xp y yl n N w l
  have yp := (show 0 < x^55 by positivity).trans_le yl
  have big : (2:ℝ)^r < y^2 := big.trans_le (by rw [show x^110 = (x^55)^2 by ring]; gcongr)
  have z := width_mul N
  push_cast at z
  have m : (2:ℝ)^N ≤ y^2 := by
    have h := (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (2:ℝ)^N)).trans_eq z
    field_simp at h
    exact h
  have a1 : (2:ℝ)^(N+1-r)*2^r ≤ 2*y^2 := by
    rcases le_total r (N+1) with h|h
    · rw [← pow_add,Nat.sub_add_cancel h,pow_succ]
      linarith
    rw [Nat.sub_eq_zero_of_le h,pow_zero,one_mul]
    linarith [show 0 < y^2 by positivity]
  have sq : √((2:ℝ)^(N+1-r)) ≤ b*y := by
    rw [sqrt_le_left (by positivity),mul_pow]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^r by positivity)
    exact a1.trans (by linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity : 0 < b^2)).mp hr).le (show 0 ≤ y^2 by positivity)])
  have rt : √(x^80) = x^40 := by rw [show x^80 = (x^40)^2 by ring,sqrt_sq (by positivity)]
  rw [rt]
  have h1 : B*τ = u*ε/2 := by unfold τ; field_simp
  have h2 := mul_le_mul_of_nonneg_left l hb.le
  rw [← mul_assoc,h1] at h2
  calc
    _ ≤ u*ε/2*(x^40*y) + 2*(2*(c:ℝ)+1)*(A*x^40*(3*(b*y))) := by gcongr
    _ = u*ε/2*(x^40*y) + F*b*(x^40*y) := by unfold F; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right bnd (by positivity : 0 ≤ (x^40*y))]

end OracleCount.GridH1
