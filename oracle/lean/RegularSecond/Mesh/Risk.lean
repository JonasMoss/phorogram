module
public import RegularSecond.Mesh.Round

/-! # Uniform risk loss from discretizing the continuous family -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Mesh
open LineFormula
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {B : Set (ℝ × ℝ)}
def menu (B : Set (ℝ × ℝ)) (n : ℕ) := fine B ((n:ℝ)^(1/6:ℝ))

private theorem estimate {K A R C : ℝ} (hK : 0 < K) (hA : 0 < A)
    (hR : 1 ≤ R) (hn : 1 ≤ (n:ℝ)) (hb : 1 ≤ b)
    (hh : 0 < h) (hx : h ≤ 2/b) (he : b^3 = A*n/6) (hc : √b = C * R) :
    1/R/n + (1+1/(n:ℝ)) * (32*((K+2)/R*h)*h*A) ≤
      (1+1536*(K+2)*C) * (√b/n) := by
  have hr : 0 < R := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hb' : 0 < b := by linarith
  have he' : A = 6*b^3/n := by rw [eq_div_iff hn'.ne'];linarith
  have hc' : b/R = C*√b := by rw [div_eq_iff hr.ne',mul_right_comm,← hc, mul_self_sqrt hb'.le]
  have hk : 1+1/(n:ℝ) ≤ 2 := by linarith [one_div_le_one_div_of_le one_pos hn]
  calc
    _ ≤ √b/n + 2 * (32*((K+2)/R*(2/b))*(2/b)*A) := by
      have h : 1/R ≤ √b := (one_div_le_one_div_of_le one_pos hR).trans
        (by simpa using one_le_sqrt.mpr hb)
      gcongr
    _ = √b/n + 1536*(K+2)*(b/R)/n := by rw [he']; field_simp; ring
    _ = _ := by rw [hc'];ring

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : continuousFamily Ω B)
include hΩ hf H

theorem cover (hs : HasCompactSupport f) :
    ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      Covers f v B (menu B n) n (D * (√(lineCount v n)/n)) := by
  obtain ⟨L,hL⟩ := hs.isCompact.isBounded.subset_closedBall 0
  let K := |L|+1
  have hK : 0 < K := by unfold K; positivity
  have hsup (x : ℝ) (hx : f x ≠ 0) : |x| ≤ K := by
    have h : |x| ≤ L := by simpa using hL (subset_tsupport f hx)
    unfold K; linarith [le_abs_self L]
  let A := ∫ x, v x ^ 2
  have hA : 0 < A := hf.slope_pos hΩ
  let C := (A/6) ^ (1/6 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1+1536*(K+2)*C,by positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hf.level_window hΩ H.mem (by norm_num : (0:ℝ)<1/2) 2 (by norm_num),
    hf.scale_facts hΩ 4, ht.eventually_gt_atTop (2*(K+2))]
    with n hw ⟨hn,hb,hb',_,_⟩ hr
  let R := (n:ℝ) ^ (1/6:ℝ)
  change 2*(K+2) < R at hr
  let b := lineCount v n
  have hc : √b = C*R := by
    rw [sqrt_eq_rpow,show b = (A*n/6)^(1/3:ℝ) from rfl, ← Real.rpow_mul (by positivity),
      show (1/3:ℝ)*(1/2) = 1/6 by norm_num,show A*n/6 = (A/6)*n by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  rintro m ⟨h,a⟩ hG hl hu hg
  have hh : 0 < h := (fits_of_mem H.mem hG).1
  have ht' : b/2 ≤ 1/h := by
    have ht' := (abs_le.mp (hw h a (fits_of_mem H.mem hG) hg)).1
    unfold b; linarith
  have hx : h ≤ 2/b := by
    rw [le_div_iff₀ hh] at ht'
    rw [le_div_iff₀ (show 0 < b by unfold b; linarith)]
    linarith
  have hm : 1 ≤ m := by
    change 1/h < m+1 at hu
    unfold b at ht'
    exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  obtain ⟨F,hF,u,w,r⟩ := round_bias hΩ hf H hK hsup hr hm hG hl hu hn
  refine ⟨F,hF,u,w,r.trans ?_⟩
  rw [add_assoc]
  exact add_le_add le_rfl (estimate hK hA (by linarith : 1 ≤ R)
    (by exact_mod_cast hn) hb.le hh hx (hf.count_cube hΩ n) hc)

end OracleCount.RegularSecond.Mesh
