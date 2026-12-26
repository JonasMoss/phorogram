module
public import GridH1.WindowScale

/-! Refine by a factor of order x^26. Even the widest window then has
failed volume O(x^-56). The extra tree costs O((H/x^26) x^-55) using log x ≤ x. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {x y K P C C' u δ lam : ℝ}

theorem refinement_depth (hx : 1 < x) (yl : x^55 ≤ y) (yh : y ≤ x^80)
    {N : ℕ} (lo : 1/y^2 ≤ width N) (hi : width N ≤ 2*(1/y^2)) (big : 2 ≤ x^26) :
    ∃ M ≥ N, width M ≤ 2*(1/x^136) ∧ (2:ℝ)^(M-N) ≤ 2*x^26 ∧
      (M:ℝ)+1 ≤ (186/log 2+1)*x := by
  have xp : 0 < x := by linarith
  have yp := (show 0 < x^55 by positivity).trans_le yl
  have yo := (one_le_pow₀ hx.le).trans yl
  obtain ⟨M,ml,mu⟩ := band_depth (by positivity : 0 < 1/(y^2*x^26))
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ yo) (by linarith)))
  have mn : N ≤ M := by
    by_contra! h
    have z : 2*(1/(y^2*x^26)) ≤ 1/y^2 := by field_simp; exact big
    exact (width_anti h).not_ge (mu.trans (z.trans lo))
  have wm := width_mul M
  have wn := width_mul N
  push_cast at wm wn
  refine ⟨M,mn,mu.trans ?_,?_,?_⟩
  · rw [show x^136 = (x^55)^2*x^26 by ring]
    gcongr
  · have eq : (2:ℝ)^(M-N)*width M = width N := by
      apply mul_left_cancel₀ (show (2:ℝ)^N ≠ 0 by positivity)
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le mn,wm,wn]
    apply le_of_mul_le_mul_right _ (width_pos M)
    rw [eq]
    exact hi.trans (le_trans (by field_simp; exact le_rfl :
      2*(1/y^2) ≤ 2*x^26*(1/(y^2*x^26))) (by gcongr))
  have a : (2:ℝ)^M ≤ x^186 := by
    have z := (mul_le_mul_of_nonneg_left ml (by positivity : 0 ≤ (2:ℝ)^M)).trans_eq wm
    field_simp at z
    exact z.trans (by rw [show x^186 = (x^80)^2*x^26 by ring]; gcongr)
  have b := log_le_log (by positivity) a
  rw [log_pow,log_pow] at b
  norm_num at b
  have d : (M:ℝ) ≤ 186/log 2*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    linarith [log_le_self xp.le]
  linarith

private theorem scale_bound {n N : ℕ} {H : ℝ} (xp : 0 < x) (yp : 0 < y)
    (sz : (n:ℝ) = x^240) (hp : 0 < H) (high : H ≤ K*x^32)
    (w : width N ≤ 2*(1/y^2)) : tubeScale n (3*H) (width N) ≤ 6*K/(x^88*y) := by
  have sw : √(width N) ≤ 2/y := by
    rw [sqrt_le_left (by positivity)]
    refine w.trans ?_
    field_simp; norm_num
  unfold tubeScale
  rw [sz,show x^240 = (x^120)^2 by ring,sqrt_sq (by positivity)]
  calc
    _ ≤ 3*(K*x^32)/x^120*(2/y) := by gcongr; exact div_nonneg (mul_nonneg (by norm_num) (hp.le.trans high)) (by positivity)
    _ = _ := by field_simp; ring

def refineFactor (K P C' : ℝ) := 2*P+(1+4*(186/log 2+1)*P)*C'*(6*K)

private theorem extra_cost {M N n : ℕ} {D H Z : ℝ} (hx : 1 < x) (kp : 0 < K)
    (pp : 0 < P) (cp : 0 < C') (sz : (n:ℝ) = x^240) (hp : 0 < H) (high : H ≤ K*x^26)
    (w : width M ≤ 2*(1/x^136)) (ratio : (2:ℝ)^(M-N) ≤ 2*x^26)
    (depth : (M:ℝ)+1 ≤ (186/log 2+1)*x) (d : D ≤ P*x^80) (z : Z ≤ x^2) :
    D*width M + (Z + 2*((M:ℝ)+1)*(2:ℝ)^(M-N)*D)*(C'*tubeScale n (3*H) (width M)) ≤
      refineFactor K P C'/x^55 := by
  have xp : 0 < x := by linarith
  have := log_pos (by norm_num : (1:ℝ)<2)
  have a := scale_bound xp (by positivity : 0 < x^68) sz hp
    (high.trans_eq (show K*x^26 = K/x^6*x^32 by field_simp))
    (N := M) (by rw [show (x^68)^2 = x^136 by ring]; exact w)
  have t : Z + 2*((M:ℝ)+1)*(2:ℝ)^(M-N)*D ≤ (1+4*(186/log 2+1)*P)*x^107 := by
    calc
      _ ≤ x^107 + 2*((186/log 2+1)*x)*(2*x^26)*(P*x^80) := by
        have z' := z.trans (pow_le_pow_right₀ hx.le (by decide : 2 ≤ 107))
        exact add_le_add z' ((mul_le_mul_of_nonneg_left d (by positivity)).trans (by gcongr))
      _ = _ := by ring
  unfold refineFactor
  rw [add_div]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right d (width_pos M).le).trans ?_
    calc
      _ ≤ P*x^80*(2*(1/x^136)) := by gcongr
      _ = 2*P/x^56 := by field_simp
      _ ≤ _ := by gcongr <;> first | exact hx.le | norm_num
  · refine (mul_le_mul_of_nonneg_right t (by unfold tubeScale; positivity)).trans ?_
    calc
      _ ≤ (1+4*(186/log 2+1)*P)*x^107*(C'*(6*(K/x^6)/(x^88*x^68))) := by gcongr
      _ = _ := by field_simp

set_option maxHeartbeats 1200000 in
theorem window_cost (cp : 0 < C') (hd : 0 < δ) (hl : 0 < lam) (hp : 0 < P)
    (hc : 0 < C) (hu : 0 < u) (budget : 2*u*C*6 ≤ δ*lam/2) :
    ∀ᶠ x : ℝ in atTop, ∀ (n G Q : ℕ) (H : ℝ), WindowBase n G Q x H →
    ∀ y : ℝ, x^55 ≤ y → y ≤ x^80 →
    ∀ (N M r c : ℕ) (ρ : ℝ), width N ≤ 2*(1/y^2) →
    width M ≤ 2*(1/x^136) → (2:ℝ)^(M-N) ≤ 2*x^26 → (M:ℝ)+1 ≤ (186/log 2+1)*x → ρ ≤ 1 →
    2*r*((2*(c:ℝ)+1)*(2*ρ)) ≤ u →
    ∀ (Z Z' D m k S : ℝ), Z' ≤ x^2 → 0 ≤ D → 0 ≤ m → 0 ≤ k → Z ≤ u*(x^40*y) → D ≤ P*x^80 →
    m ≤ ρ*(x^40*y) → k ≤ x^2 →
    S*(lam/G) ≤ (Z + 2*r*((2*(c:ℝ)+1)*(2*m))) * (C*tubeScale n (3*H) (width N)) +
      (D*width M + (Z' + 2*((M:ℝ)+1)*(2:ℝ)^(M-N)*D)*(C'*tubeScale n (3*H) (width M))) + (D+n/H)*(lam/G) + 2*Q*(m*k+D)*(lam/G) → S ≤ δ*H*G/x^80 := by
  let E := refineFactor 1 P C'+(P+1)*lam+2*(1+P)*lam
  filter_upwards [eventually_gt_atTop 1,grow (E/(δ*lam/2)) (by decide : 0 < 1)]
    with x hx slack n G Q H s y yl yh N M r c ρ w wm ratio depth small cut Z Z' D m k S z' dp mp kp z d count trials sites
  have xp : 0 < x := by linarith
  have gp := (show 0 < x^319 by positivity).trans_le s.grid
  have hh := (show 0 < x^26 by positivity).trans_le s.radius
  have yp := (show 0 < x^55 by positivity).trans_le yl
  have t := scale_bound xp yp s.size hh (le_of_eq (show H = H/x^32*x^32 by field_simp)) w
  have a : Z + 2*r*((2*(c:ℝ)+1)*(2*m)) ≤ 2*u*(x^40*y) := by
    linarith only [z,mul_le_mul_of_nonneg_right cut (by positivity : 0 ≤ (x^40*y)),
      mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 2*(r:ℝ)*(2*c+1)*2)]
  have A1 : (Z+2*r*((2*(c:ℝ)+1)*(2*m))) * (C*tubeScale n (3*H) (width N)) ≤
      δ*lam/2*H/x^80 := by
    have nonneg : 0 ≤ tubeScale n (3*H) (width N) := by unfold tubeScale; positivity
    calc
      _ ≤ 2*u*(x^40*y)*(C*(6*(H/x^32)/(x^88*y))) := by gcongr
      _ = 2*u*C*6*H/x^80 := by field_simp
      _ ≤ _ := by gcongr
  have g : lam/G ≤ lam/x^319 := by gcongr; exact s.grid
  have D1 : D ≤ P*x^214 := d.trans (by gcongr <;> first | exact hx.le | norm_num)
  have D2 : D ≤ P*x^122 := d.trans (by gcongr <;> first | exact hx.le | norm_num)
  let kH := H/x^26
  have kh : 1 ≤ kH := (one_le_div (by positivity)).mpr s.radius
  have khp : 0 < kH := by linarith
  have hh' : H ≤ kH*x^26 := by unfold kH; field_simp; exact le_rfl
  have A2 := extra_cost hx khp hp cp s.size hh hh' wm ratio depth d z'
  have A2' : refineFactor kH P C'/x^55 ≤ refineFactor 1 P C'*kH/x^55 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold refineFactor
    linarith only [mul_le_mul_of_nonneg_left kh hp.le]
  have A3 : (D+n/H)*(lam/G) ≤ (P+1)*lam/x^55 := by
    have b : (n:ℝ)/H ≤ x^214 := by
      rw [s.size,div_le_iff₀ hh]
      exact le_trans (by ring_nf; exact le_rfl : x^240 ≤ x^214*x^26) (by gcongr; exact s.radius)
    calc
      _ ≤ (P*x^214+x^214)*(lam/x^319) := by gcongr
      _ = (P+1)*lam/x^105 := by field_simp
      _ ≤ _ := by gcongr <;> first | exact hx.le | norm_num
  have A4 : 2*Q*(m*k+D)*(lam/G) ≤ 2*(1+P)*lam*kH/x^55 := by
    have m' := count.trans (mul_le_of_le_one_left (by positivity) small)
    have m' : m ≤ x^120 := m'.trans (by rw [show x^120 = x^40*x^80 by ring]; gcongr)
    have mk : m*k ≤ x^122 := (mul_le_mul m' trials kp (by positivity)).trans_eq (by ring)
    have eq : (Q:ℝ)/G = H^2/x^240 := by rw [s.eq,s.size]; field_simp
    calc
      _ = 2*((Q:ℝ)/G)*(m*k+D)*lam := by ring
      _ ≤ 2*(H^2/x^240)*(x^122+P*x^122)*lam := by rw [eq]; gcongr
      _ = 2*(1+P)*lam*kH*H/x^92 := by unfold kH; field_simp
      _ ≤ 2*(1+P)*lam*kH*(x*x^32)/x^92 := by gcongr; exact s.height
      _ = 2*(1+P)*lam*kH/x^59 := by field_simp
      _ ≤ _ := by gcongr <;> first | exact hx.le | norm_num
  have low : δ*lam*H/x^80 ≤ δ*H*G/x^80*(lam/G) := by field_simp; exact le_rfl
  have tail : E*kH/x^55 ≤ δ*lam/2*H/x^80 := by
    rw [pow_one] at slack
    have h := (div_lt_iff₀ (by positivity : 0 < δ*lam/2)).mp slack
    unfold kH
    field_simp
    linarith only [h]
  have step (a : ℝ) (ha : 0 ≤ a) : a/x^55 ≤ a*kH/x^55 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right ha kh) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < lam/G)
  refine sites.trans (le_trans ?_ low)
  unfold E at tail
  rw [add_mul,add_mul,add_div,add_div] at tail
  refine (add_le_add (add_le_add (add_le_add A1 (A2.trans A2')) (A3.trans (step _ (by positivity)))) A4).trans ?_
  rw [add_assoc,add_assoc,← add_assoc (refineFactor 1 P C'*kH/x^55)]
  exact (add_le_add le_rfl tail).trans_eq (by ring)

end OracleCount.GridH1
