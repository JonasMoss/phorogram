module

public import GridH1.ArithmeticPath

/-! A critical-width choice for both the arithmetic walk and the slope test. -/
open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem arithmetic_scale {D a T : ℝ} (hd : 1 ≤ D) (ha : a ≠ 0) (ht : 1 ≤ T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n G : ℕ}, 0 < n → 0 < G → B^5 ≤ n →
      D^4 ≤ (n:ℝ)^(1/3:ℝ) → n^3 ≤ G^4 → G ≤ n^2 →
      let q := criticalSize n G
      let ν := (n:ℝ)/G
      let Q := ⌈B*q⌉₊
      let h := √(ν/Q)
      let S := √ν*√(Q:ℝ)
      0 < Q ∧ Q ≤ G ∧ (Q:ℝ) ≤ (B+1)*q ∧
      0 < h ∧ h ≤ 1/4 ∧ 32 ≤ h*Q ∧ 1 ≤ h*√((Q:ℝ)/ν) ∧ T ≤ S ∧
      4*(D*√(ν*q)) ≤ S ∧ h ≤ |a|/4*(n/(G:ℝ)^2*(Q:ℝ)^2) := by
  let B := max 1024 (max (T^2) (max ((4*D)^2) (4/|a|)))
  have hB : 1024 ≤ B := le_max_left _ _
  have hb : T^2 ≤ B ∧ (4*D)^2 ≤ B ∧ 4/|a| ≤ B := by
    simp only [← max_le_iff]; exact le_max_right _ _
  refine ⟨B,by linarith,?_⟩
  intro n G hn hg hnB large lo up q ν Q h S
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg' : (1:ℝ) ≤ G := by exact_mod_cast hg
  have hv : 0 < ν := by unfold ν; positivity
  have hq : 0 < q := criticalSize_pos hn hg
  have pq : q^5 = (G:ℝ)^3/n := criticalSize_pow
  have hb0 : 0 < B := by linarith
  have hQ : B*q ≤ Q := Nat.le_ceil _
  have hQ0 : 0 < (Q:ℝ) := lt_of_lt_of_le (by positivity) hQ
  have hqQ : q ≤ (Q:ℝ) := by nlinarith
  have hG : Q ≤ G := by
    apply Nat.ceil_le.mpr
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [mul_pow,pq]
    calc
      _ ≤ (n:ℝ)*(G^3/n) := by gcongr
      _ = (G:ℝ)^3 := by field_simp
      _ ≤ (G:ℝ)^5 := pow_le_pow_right₀ hg' (by decide)
  have h1 : 1 ≤ √(ν*q) := (strip_scale hd hn hg large lo up).1
  have h2 : ν ≤ √(ν*q) := (strip_scale hd hn hg large lo up).2.1
  have h3 := sq_sqrt (show 0 ≤ ν*q by positivity)
  have hvq : ν ≤ q := by nlinarith only [h2,h3,hv]
  have hq1 : 1 ≤ q := by nlinarith only [h1,h3,hvq,hq]
  have hS : S^2 = ν*Q := by
    unfold S
    rw [mul_pow,sq_sqrt hv.le,sq_sqrt hQ0.le]
  have hs : B*(ν*q) ≤ S^2 := by rw [hS,mul_left_comm]; gcongr
  have hs' : B ≤ S^2 := (le_mul_of_one_le_right hb0.le (by nlinarith only [h1,h3])).trans hs
  have hs0 : 0 < S := by unfold S; positivity
  have hh : h*Q = S := by
    unfold h S
    rw [sqrt_div hv.le,div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc, mul_self_sqrt hQ0.le]
  refine ⟨by exact_mod_cast hQ0,hG,(Nat.ceil_lt_add_one (by positivity : 0 ≤ B*q)).le.trans
    (by linarith only [hq1]),by unfold h; positivity,?_,by rw [hh]; nlinarith only [hB,hs',hs0],?_,by nlinarith only [hb.1,hs',hs0],?_,?_⟩
  · unfold h
    rw [sqrt_le_iff,div_le_iff₀ hQ0]
    constructor <;> nlinarith only [hQ,hB,hq,hvq]
  · unfold h
    rw [← sqrt_mul (by positivity),show ν/Q*((Q:ℝ)/ν) = 1 by field_simp,sqrt_one]
  · have he := mul_le_mul_of_nonneg_right hb.2.1 (by positivity : 0 ≤ ν*q)
    rw [← mul_assoc]
    apply le_of_sq_le_sq _ hs0.le
    rw [mul_pow,sq_sqrt (by positivity)]
    exact he.trans hs
  · have he : √(ν/q) = n/(G:ℝ)^2*q^2 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [sq_sqrt (by positivity)]
      unfold ν
      field_simp
      nlinarith [show q^5*n = (G:ℝ)^3 from (div_eq_iff hn'.ne').mp pq.symm |>.symm]
    have ha0 := abs_pos.mpr ha
    have haQ : q ≤ |a|/4*Q := by
      have hx := (div_le_iff₀ ha0).mp hb.2.2
      nlinarith [mul_le_mul_of_nonneg_right hx hq.le,mul_le_mul_of_nonneg_left hQ ha0.le]
    calc
      h ≤ √(ν/q) := by unfold h; gcongr
      _ = _ := he
      _ = (n/(G:ℝ)^2)*q*q := by ring
      _ ≤ (n/(G:ℝ)^2)*(|a|/4*Q)*Q := by gcongr
      _ = _ := by ring

end OracleCount.GridH1
