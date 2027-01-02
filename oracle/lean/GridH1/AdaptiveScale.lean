module
public import GridH1.WindowTriple
public import GridH1.MovingScale

/-! Grid-dependent denominator cutoffs for x^319 ≤ G ≤ x^347 with a separate cap on Q. -/
open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {n G Q : ℕ} {x B C H : ℝ}

set_option maxHeartbeats 1600000 in
theorem adaptive_scale {κ L : ℝ} (hk : 1 ≤ κ) (hl : 1 ≤ L) (deep : (64*κ)^10 ≤ x^6) (hn : 0 < n) (hg : 0 < G) (up : G ≤ n^2)
    (sz : (n:ℝ) = x^240) (xo : 1 ≤ x) (gl : x^319 ≤ G) (gu : (G:ℝ) ≤ x^347)
    (cap : (16*κ*L*B)^5*(G:ℝ)^3 ≤ x^1040)
    (bp : 1 ≤ B) (bx : B ≤ x) (cp : 0 < C) (cx : (256*C^2)^10 ≤ x^2)
    (ql : criticalSize n G ≤ Q) (qu : (Q:ℝ) ≤ B*criticalSize n G)
    (hh : 0 < H) (sq : H^2 = (n:ℝ)/G*Q) :
    WindowBase n G Q x H ∧ 64*κ*x^26 ≤ H ∧ 16*κ*L*(Q:ℝ) ≤ x^160 ∧ 256*C^2*x^111 ≤ H/((n:ℝ)/G) ∧ x^119 ≤ gridOrder n G := by
  have xp : 0 < x := by linarith
  have b0 : 0 < B := by linarith
  have kp : 0 < κ := by linarith
  have qp := criticalSize_pos hn hg
  have pos := qp.trans_le ql
  have qpow := criticalSize_pow (n := n) (G := G)
  have lp : 0 < L := by linarith
  have capQ : 16*κ*L*(B*criticalSize n G) ≤ x^160 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [← mul_assoc,mul_pow,qpow,sz,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right cap (by positivity)).trans_eq (by field_simp)
  have qt : criticalSize n G ≤ x^160 :=
    (le_mul_of_one_le_left qp.le (show 1 ≤ 16*κ*L*B from
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hl) bp)).trans
        (by rw [mul_assoc]; exact capQ)
  have qt' := (mul_le_mul_of_nonneg_left qu (by positivity : 0 ≤ 16*κ*L)).trans capQ
  have ratio : (Q:ℝ) ≤ G*(1/x^174) := by
    refine qu.trans ?_
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [mul_pow,qpow,sz]
    calc
      _ ≤ x^5*((G:ℝ)^3/x^240) := by gcongr
      _ = (G:ℝ)^3*x^635/x^870 := by field_simp
      _ ≤ (G:ℝ)^3*x^638/x^870 := by gcongr; norm_num
      _ = (G:ℝ)^3*(x^319)^2/x^870 := by ring
      _ ≤ (G:ℝ)^3*(G:ℝ)^2/x^870 := by gcongr
      _ = _ := by field_simp
  have qb : (256*C^2)^2*x^143 ≤ criticalSize n G := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) qp.le
    rw [qpow,sz]
    calc
      _ = (256*C^2)^10*x^715 := by ring
      _ ≤ x^2*x^715 := by gcongr
      _ = (x^319)^3/x^240 := by field_simp
      _ ≤ _ := by gcongr
  have identity : ((n:ℝ)/G*criticalSize n G)^5 = (n:ℝ)^4/(G:ℝ)^2 := by
    rw [mul_pow,qpow]; field_simp
  have depth : 64*κ*x^26 ≤ H := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hh.le
    calc
      _ = (64*κ)^10*x^260 := by ring
      _ ≤ x^6*x^260 := by gcongr
      _ = (x^240)^4/(x^347)^2 := by field_simp
      _ ≤ (n:ℝ)^4/(G:ℝ)^2 := by rw [sz]; gcongr
      _ = _ := identity.symm
      _ ≤ (H^2)^5 := by rw [sq]; gcongr
      _ = _ := by ring
  have hu : H ≤ x*x^32 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    calc
      _ = (H^2)^5 := by ring
      _ ≤ ((n:ℝ)/G*(B*criticalSize n G))^5 := by rw [sq]; gcongr
      _ = B^5*((n:ℝ)^4/(G:ℝ)^2) := by rw [← identity,← mul_pow]; ring
      _ ≤ x^5*((x^240)^4/(x^319)^2) := by rw [sz]; gcongr
      _ = x^327 := by field_simp
      _ ≤ x^330 := pow_le_pow_right₀ xo (by decide)
      _ = _ := by ring
  have rad := (le_mul_of_one_le_left (by positivity : 0 ≤ x^26)
    (show 1 ≤ 64*κ by linarith)).trans depth
  refine ⟨⟨sz,gl,up,by exact_mod_cast pos,ratio,rad,hu,sq⟩,depth,qt',?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq,show (n:ℝ)/G*Q/((n:ℝ)/G)^2 = Q/((n:ℝ)/G) by field_simp,sz]
    calc
      _ = ((256*C^2)^2*x^143)/(x^240/x^319) := by field_simp
      _ ≤ _ := by gcongr; exact qb.trans ql
  · apply le_of_sq_le_sq _ gridOrder_nonneg
    apply le_of_mul_le_mul_right _ qp
    rw [gridOrder_sq hn hg (by positivity : 0 < x^80) (sz.trans (by ring))]
    calc
      _ ≤ (x^119)^2*x^160 := by gcongr
      _ = x^398 := by ring
      _ ≤ x^399 := pow_le_pow_right₀ xo (by decide)
      _ = x^80*x^319 := by ring
      _ ≤ _ := by gcongr

theorem adaptive_supply {D c Z L : ℝ} (base : WindowBase n G Q x H)
    (hd : 1 ≤ D) (hc : 0 < c) (big : 4*D ≤ x) (wc : 96/c ≤ L)
    (zp : 0 < Z) (zu : Z ≤ x^160) (cost : Z*L ≤ x^160) :
    let T := (n:ℝ)^(1/3:ℝ)
    let w : ℝ := 1/Z
    D ≤ H/4 ∧ D*((n:ℝ)/G) ≤ H/4 ∧ H/4 ≤ T ∧ 4 ≤ w*G ∧ 96 ≤ w*(c*T^2) ∧ D*T ≤ G := by
  have xo : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have pow (m : ℕ) (hm : 1 ≤ m) : x ≤ x^m := by simpa using pow_le_pow_right₀ xo hm
  have tm : (n:ℝ)^(1/3:ℝ) = x^80 := by
    rw [base.size,← Real.rpow_natCast_mul xp.le]
    norm_num
  have gl := base.grid
  have gp := (show 0 < x^319 by positivity).trans_le gl
  have ge : (n:ℝ) ≤ G := by rw [base.size]; exact (pow_le_pow_right₀ xo (by decide)).trans gl
  have bh : D ≤ H/4 := by linarith [base.radius,pow 26 (by decide)]
  dsimp only
  rw [tm]
  refine ⟨bh,(mul_le_of_le_one_right (by linarith) ((div_le_one gp).mpr ge)).trans bh,?_,?_,?_,?_⟩
  · refine (div_le_div_of_nonneg_right base.height (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    field_simp
    linarith [pow 47 (by decide)]
  · calc
      _ ≤ 1/x^160*x^319 := by field_simp; linarith [pow 159 (by decide)]
      _ ≤ _ := by gcongr
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp wc) zp.le,
      mul_le_mul_of_nonneg_right cost hc.le]
  · refine le_trans ?_ gl
    field_simp
    linarith [pow 239 (by decide)]

theorem adaptive_spacing {ν h κ : ℝ} (hk : 1 ≤ κ) (kx : κ ≤ x) (np : 0 < ν) (big : 64 ≤ x)
    (sq : h^2 = ν/Q) (qp : 0 < Q) (qu : 16*κ*(Q:ℝ) ≤ x^150) :
    ν*(x^52/√ν)^2 ≤ (x^55)^2/κ ∧ ν*(x^62/√ν)^2 ≤ (x^65)^2/κ ∧
    ν*(4/h)^2 ≤ (x^75)^2/κ := by
  have xo : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have kp : 0 < κ := by linarith
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) kp kx)
    rw [div_pow,sq_sqrt np.le]; field_simp; exact one_le_pow₀ xo
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) kp kx)
    rw [div_pow,sq_sqrt np.le]; field_simp; exact one_le_pow₀ xo
  · calc
      _ = 16*(Q:ℝ) := by rw [div_pow,sq]; field_simp; ring
      _ ≤ x^150/κ := (le_div_iff₀ kp).mpr (by linarith only [qu])
      _ = _ := by field_simp

theorem adaptive_cap {p : ℝ} (hp : p < 13/9) (B κ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (G:ℝ) ≤ (n:ℝ)^p →
      (G:ℝ) ≤ bandRoot n ^ 347 ∧ (16*κ*B)^5*(G:ℝ)^3 ≤ bandRoot n ^ 1040 := by
  have ep : 0 < 1040/240-p*3 := by linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop ep |>.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((16*κ*B)^5))] with n hn big G gu
  have np : (0:ℝ) < n := by positivity
  have no : (1:ℝ) ≤ n := by exact_mod_cast hn
  have bound : (16*κ*B)^5 ≤ (n:ℝ)^(1040/240-p*3:ℝ) := big
  unfold bandRoot
  rw [← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le]
  constructor
  · exact gu.trans (Real.rpow_le_rpow_of_exponent_le no (by norm_num; linarith))
  calc
    _ ≤ (n:ℝ)^(1040/240-p*3:ℝ)*((n:ℝ)^p)^3 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
      congr 1
      push_cast
      ring

/-- Z is the reciprocal of the shortest witness distance. Its lower bound
enforces separation while its upper bound pays the strip transfer cost. -/
theorem witness_mesh {κ L : ℝ} (base : WindowBase n G Q x H)
    (big : 64 ≤ x) (hk : 1 ≤ κ) (kx : κ ≤ x) (hl : 1 ≤ L) (lx : L ≤ x)
    (cap : 16*κ*L*(Q:ℝ) ≤ x^160) :
    let Z := max (x^150) (16*κ*(Q:ℝ))
    x^135 ≤ Z ∧ Z ≤ x^160 ∧ Z*L ≤ x^160 ∧ x*Z^2 ≤ G := by
  intro Z
  have xo : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have kp : 0 < κ := by linarith
  have lp : 0 < L := by linarith
  have zl : x^135 ≤ Z := (pow_le_pow_right₀ xo (by decide : 135 ≤ 150)).trans (le_max_left _ _)
  have zp := (show 0 < x^135 by positivity).trans_le zl
  have cost : Z*L ≤ x^160 := by
    unfold Z
    rw [max_mul_of_nonneg _ _ lp.le]
    refine max_le ?_ (by linarith only [cap])
    calc
      _ ≤ x^150*x := by gcongr
      _ ≤ x^160 := by rw [← pow_succ]; exact pow_le_pow_right₀ xo (by decide)
  have zu := (le_mul_of_one_le_right zp.le hl).trans cost
  refine ⟨zl,zu,cost,?_⟩
  have slim : Z ≤ G*(1/x^161) := by
    refine max_le ?_ ?_
    · calc
        _ ≤ x^158 := pow_le_pow_right₀ xo (by decide)
        _ = x^319*(1/x^161) := by field_simp
        _ ≤ _ := by gcongr; exact base.grid
    calc
      _ ≤ x*x*(G*(1/x^174)) := by gcongr; linarith; exact base.trials
      _ = G*(1/x^172) := by field_simp
      _ ≤ _ := by gcongr; norm_num
  calc
    _ = x*(Z*Z) := by ring
    _ ≤ x*(G*(1/x^161)*x^160) := by gcongr
    _ = _ := by field_simp

theorem witness_spacing {ν h κ Z : ℝ} (xp : 0 < x) (hk : 1 ≤ κ)
    (np : 0 < ν) (qp : 0 < Q) (sq : h^2 = ν/Q)
    (depth : 64*κ*x^26 ≤ h*Q) (zl : 16*κ*(Q:ℝ) ≤ Z) (zu : Z ≤ x^160) :
    let R₁ := √(x^110/κ/ν)
    let R₂ := √(x^135/κ/ν)
    ν*R₁^2 ≤ x^110/κ ∧ ν*R₂^2 ≤ x^135/κ ∧ ν*(4/h)^2 ≤ Z/κ ∧
    64 ≤ 1/(x*x^135)*(ν*R₁^2*(h*Q)) ∧ 64 ≤ 1/(x*Z)*(ν*R₂^2*(h*Q)) := by
  have kp : 0 < κ := by linarith
  have zp := (show 0 < 16*κ*(Q:ℝ) by positivity).trans_le zl
  dsimp only
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  refine ⟨le_of_eq (by field_simp),le_of_eq (by field_simp),?_,?_,?_⟩
  · rw [div_pow,sq,le_div_iff₀ kp]
    field_simp
    linarith only [zl]
  · field_simp
    linarith only [depth]
  · calc
      _ = 1/(x*x^160)*(ν*(x^135/κ/ν)*(64*κ*x^26)) := by field_simp
      _ ≤ _ := by gcongr

/-- A small fixed fraction of the endpoint absorbs any fixed cost factor. -/
theorem endpoint_cap (M : ℝ) (hm : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (G:ℝ) ≤ (1/M)*(n:ℝ)^(13/9:ℝ) →
      (G:ℝ) ≤ bandRoot n ^ 347 ∧ M*(G:ℝ)^3 ≤ bandRoot n ^ 1040 := by
  filter_upwards [eventually_gt_atTop 0] with n hn G gu
  have np : (0:ℝ) < n := by positivity
  have no : (1:ℝ) ≤ n := by exact_mod_cast hn
  have mp : 0 < M := by linarith
  have g := gu.trans (mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) hm |>.trans (by norm_num)))
  have mg : M*G ≤ (n:ℝ)^(13/9:ℝ) := by
    refine (mul_le_mul_of_nonneg_left gu mp.le).trans_eq ?_
    field_simp
  unfold bandRoot
  rw [← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le]
  constructor
  · exact g.trans (Real.rpow_le_rpow_of_exponent_le no (by norm_num))
  calc
    _ = M*G*(G:ℝ)^2 := by ring
    _ ≤ (n:ℝ)^(13/9:ℝ)*((n:ℝ)^(13/9:ℝ))^2 := by gcongr
    _ = _ := by
      rw [← pow_succ',← Real.rpow_mul_natCast np.le]
      norm_num

theorem sub_endpoint {p a : ℝ} (hp : p < 13/9) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^p ≤ a*(n:ℝ)^(13/9:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/a))] with n hn big
  have np : (0:ℝ) < n := by positivity
  have h : 1/a ≤ (n:ℝ)^(13/9-p:ℝ) := big
  rw [Real.rpow_sub np] at h
  linarith only [(div_le_div_iff₀ ha (by positivity : 0 < (n:ℝ)^p)).mp h]

end OracleCount.GridH1
