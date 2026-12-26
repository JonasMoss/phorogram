module

public import GridH1.SpotLevels

/-! A window large enough for the profitable split interval to contain
integer counts without any assumption on the arithmetic of the bin rate. -/
open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

structure WideScale (n G Q : ℕ) (u R a D b : ℝ) : Prop where
  qpos : 0 < Q
  width : D ≤ b
  mesh : D*((n:ℝ)/G) ≤ b
  top : b ≤ (n:ℝ)^(1/3:ℝ)
  low : 2 ≤ |a|/4*((n:ℝ)/G^2*(Q:ℝ)^2)
  long : √((n:ℝ)/G) ≤ 2*√(Q:ℝ)
  height : 4*b ≤ √((n:ℝ)/G)*√(Q:ℝ)
  edge : b*G/n ≤ Q
  gain : (Q:ℝ)*u^5/(32*R) ≤ b*G/(n:ℝ)^(1/3:ℝ)

theorem root_powers (n : ℕ) :
    let u := (n:ℝ)^(1/12:ℝ)
    (n:ℝ) = u^12 ∧ (n:ℝ)^(1/3:ℝ) = u^4 ∧ (n:ℝ)^(5/12:ℝ) = u^5 := by
  dsimp
  rw [← rpow_mul_natCast (by positivity),← rpow_mul_natCast (by positivity),
    ← rpow_mul_natCast (by positivity)]
  norm_num

theorem wide_grid {n G : ℕ} {u : ℝ} (_hu : 1 ≤ u) (hn : (n:ℝ) = u^12) (lo : n^3 ≤ G^4) :
    u^9 ≤ (G:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.cast_nonneg _)
  rw [← pow_mul,show 9*4 = 12*3 by decide,pow_mul,← hn]
  exact_mod_cast lo

set_option maxHeartbeats 600000 in
theorem wide_scale {n G : ℕ} {u R a D : ℝ} (hd : 1 ≤ D) (hr : D ≤ R)
    (ha : 8 ≤ |a| * R) (hu : R ≤ u) (hn : (n:ℝ) = u^12) (ht : (n:ℝ)^(1/3:ℝ) = u^4)
    (lo : n^3 ≤ G^4) : ∃ Q : ℕ, WideScale n G Q u R a D (R*u^3) := by
  have hr1 := hd.trans hr
  have hr0 : 0 < R := by linarith
  have hu1 := hr1.trans hu
  have hu0 : 0 < u := by linarith
  have hg := wide_grid hu1 hn lo
  have hg0 : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hν : (n:ℝ)/G ≤ u^3 := by
    rw [div_le_iff₀ hg0,hn]
    calc _ = u^3*u^9 := by ring
      _ ≤ _ := by gcongr
  let x := 16*R^2*G/u^6
  let Q := ⌈x⌉₊
  have hr2 : 1 ≤ 16*R^2 := by nlinarith
  have hx : u^3 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    calc u^3*u^6 = 1*u^9 := by ring
      _ ≤ _ := by gcongr
  have hx1 := (one_le_pow₀ hu1 (n := 3)).trans hx
  have hq : x ≤ Q := Nat.le_ceil _
  have hq' : (Q:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have hq0 : 0 < Q := Nat.ceil_pos.mpr (by linarith : 0 < x)
  have hR : R ≤ 16*R^2 := by nlinarith
  refine ⟨Q,hq0,hr.trans (le_mul_of_one_le_right hr0.le (one_le_pow₀ hu1)),?_,?_,?_,?_,?_,?_,?_⟩
  · gcongr
  · rw [ht]; exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ u^3)).trans_eq (by ring)
  · have he : (n:ℝ)/G^2*x^2 = (16*R^2)^2 := by unfold x; rw [hn]; field_simp
    have h1 : R ≤ (16*R^2)^2 := hR.trans (le_self_pow₀ hr2 (by decide))
    calc 2 ≤ |a|/4*R := by linarith
      _ ≤ |a|/4*((n:ℝ)/G^2*x^2) := by rw [he]; gcongr
      _ ≤ _ := by have : 0 ≤ x := by linarith
                  gcongr
  · exact (sqrt_le_sqrt (hν.trans (hx.trans hq))).trans
      (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num))
  · rw [← sqrt_mul (by positivity),le_sqrt (by positivity) (by positivity)]
    calc (4*(R*u^3))^2 = (n:ℝ)/G*x := by unfold x; rw [hn]; field_simp; ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ hq
    rw [hn]
    calc R*u^3*G/u^12 = R*G/u^9 := by field_simp
      _ ≤ 16*R^2*G/u^6 := by gcongr; norm_num
  · rw [ht]
    calc _ ≤ 2*x*u^5/(32*R) := by gcongr
      _ = _ := by unfold x; field_simp; ring

theorem wide_levels {n G : ℕ} (hn : 0 < n) (hg : 0 < G) (up : G ≤ n^2) :
    ∃ K : ℕ, 32*((G:ℝ)*(n+1)) ≤ 16^K ∧ (K:ℝ) ≤ 20*(1+log n) := by
  obtain ⟨K,hk,hk'⟩ := scales_exist (by positivity : 0 < n^2) hg up
  refine ⟨K,le_trans ?_ hk,?_⟩
  · have : (n:ℝ) ≤ ↑(n^2:ℕ) := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    gcongr
  · rw [Nat.cast_pow,log_pow] at hk'
    push_cast at hk'
    linarith

end OracleCount.GridH1
