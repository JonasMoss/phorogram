module

public import GridH1.FineAssembly
public import GridH1.SupplyDepth
public import GridH1.WidthChoice
public import GridH1.WidthScale
public import GridH1.WidthBand
public import GridH1.AllScale
public import GridH1.ArithmeticScale
public import GridH1.MovingScale

/-! Least occupied counts of exact empirical minimizers on every deterministic grid. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle GridFine GridGeneral GeneralPilot

variable {f g : ℝ → ℝ} {lam : ℝ}

set_option maxHeartbeats 4000000 in
theorem fine_grid_lower_dens (hf : PosDens f g lam) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    FineGridLower f := by
  have := hf.prob
  obtain ⟨M,whole⟩ := hf.spot
  have mp := (hf.fpos 0).trans_le (whole.upper 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨a,lo,hi,A,B,O,c,D,calm,ha,hA,hB,spot,hc,hd,supply⟩ :=
    dyadic_supply_dens hf hne whole.upper
  let F := max 1 (4*(M+1))
  have fo : 1 ≤ F := le_max_left _ _
  have fm : 4*(M+1) ≤ F := le_max_right _ _
  obtain ⟨J,hj,arith⟩ := arithmetic_scale fo ha (T := 1) le_rfl
  have jp : 0 < J+1 := by linarith
  intro ε he
  have ep : 0 < ε/6 := by positivity
  obtain ⟨L,hl,sup⟩ := supply _ ep
  obtain ⟨C,Z,cp,zp,nonres⟩ := strict_nonresonant_probability (A := A) hf hB.le ha
    (by positivity : 0 < c/(32*(J+1))) ep
  obtain ⟨k,b,ko,bp,band⟩ := width_band hf whole spot hA hB calm ha
    (by positivity : 0 < c/32) ep
  let e := |a|/4096
  have pe : 0 < e := by unfold e; positivity
  obtain ⟨H₀,_,choice⟩ := width_choice pe mp.le ko bp
  let Y := 64/(e*b)
  have yp : 0 < Y := by unfold Y; positivity
  obtain ⟨W,_,capped⟩ := capped_sites_probability hf whole.upper calm ha hA hB yp.le bp.le
    (by positivity : 0 < c/32) ep
  let z := 256*(M+1)^2/e
  have zpos : 0 < z := by unfold z; positivity
  obtain ⟨K,k1,k2,k3,k4,k5,k6,k7,k8,k9⟩ :
      ∃ K : ℝ, 64 ≤ K ∧ k ≤ K ∧ 8/lam ≤ K ∧ H₀ ≤ K ∧ W ≤ K ∧
        L ≤ K ∧ 4*D ≤ K ∧ Z ≤ K ∧ 32*(J+1)*C/c ≤ K := by
    exact ⟨max 64 (max k (max (8/lam) (max H₀ (max W (max L (max (4*D) (max Z (32*(J+1)*C/c)))))))),
      by simp only [← max_le_iff]; exact le_rfl⟩
  obtain ⟨D₀,hD₀,scale⟩ := width_scale (show 1 ≤ J+1 by linarith)
    (show 1 ≤ K by linarith) bp zpos
  refine ⟨c/(16*(J+1)*(6+2*C)),D₀,by positivity,hD₀,?_⟩
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [scale,band,sup,nonres,capped,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (J^5),grow.eventually_ge_atTop 2,
    grow.eventually_ge_atTop D,grow.eventually_ge_atTop (F^4),grow.eventually_ge_atTop b]
    with n sc bd supplyN nr cap hn large ht dt ft bt G gl gu
  let T := (n:ℝ)^(1/3:ℝ)
  have cube : (n:ℝ) = T^3 := (cube_scale n).2.1
  obtain ⟨gp,low,dg⟩ := fine_grid_size hn rfl gl dt
  have up : G ≤ n^2 := by
    exact_mod_cast gu.trans (div_le_self (sq_nonneg (n:ℝ)) hD₀)
  let ν := (n:ℝ)/G
  let Q := ⌈J*criticalSize n G⌉₊
  let H := √ν*√(Q:ℝ)
  let h := √(ν/Q)
  obtain ⟨qp,_,qu,hp,hs,deep,step,_,boost,slope⟩ := arith hn gp large ft low up
  have qp' : 0 < Q := qp
  have ql : criticalSize n G ≤ Q := (le_mul_of_one_le_left
    (criticalSize_pos hn gp).le hj).trans (Nat.le_ceil _)
  have nv : 0 < ν := by unfold ν; positivity
  have hh : 0 < H := by unfold H; positivity
  have sq : H^2 = ν*Q := by
    unfold H
    rw [mul_pow,sq_sqrt nv.le,sq_sqrt (by positivity)]
  have eq : H = h*Q := by
    symm
    unfold h H
    rw [sqrt_div nv.le]
    field_simp
    rw [sq_sqrt (by positivity)]
  obtain ⟨tp,tg,kh,hu,h5,order,_,mesh,rad,logH⟩ :=
    sc G Q T H cube gl gu ql qu hh sq
  have cmp := (moving_comparison hn gp qp' (show 1 ≤ J+1 by linarith)
    (show 1 ≤ H by linarith only [k1,kh]) tp cube sq qu).2
  have walk := (strip_scale fo hn gp ft low up).2.1
  have v := mul_le_mul fm walk nv.le (show 0 ≤ F by linarith only [fo])
  change 4*(M+1)*ν ≤ F*√(ν*criticalSize n G) at v
  change 4*(F*√(ν*criticalSize n G)) ≤ H at boost
  have rate : 16*M*ν ≤ H := by linarith only [v,boost,nv]
  have bk : (M+1)*ν ≤ H/4 := by linarith only [v,boost,mul_pos (show 0 < M+1 by positivity) nv]
  obtain ⟨w₁,w₂,w₃,R₁,R₂,R₃,v₁,v₂,v₃,r₁,r₂,r₃,w3,w31,w32,b₁,b₂,b₃,s₁,s₂,s₃,cut,mid,last,first⟩ :=
    choice ν H Q T h nv hh (by positivity) tp hp (k4.trans kh) sq eq
  have kp : 0 < k := zero_lt_one.trans_le ko
  have small : min (1/(16*K)/(Q:ℝ)) (b/T) ≤ w₃ := by rw [w3]; gcongr
  have wk : K ≤ G*w₃^2 := mesh.trans (by gcongr)
  have kw : K*H^2 ≤ n*w₃ := rad.trans (by gcongr)
  have wg : 8 ≤ w₃*G := by
    have ub : w₃ ≤ 1 := by rw [w3]; exact (min_le_right _ _).trans ((div_le_one tp).mpr bt)
    rw [mul_comm]
    exact le_trans (by linarith only [k1] : 8 ≤ K)
      (wk.trans (mul_le_mul_of_nonneg_left (show w₃^2 ≤ w₃ by nlinarith only [v₃,ub]) (Nat.cast_nonneg G)))
  obtain ⟨N,nl,bn,depth⟩ := supply_depth hf.pos ht cube
    (by linarith only [k1,kh] : 1 ≤ H) hu (k6.trans kh) k3 kw
  have oneBand (w r : ℝ) (lw : w₃ ≤ w) (bw : T*w ≤ b) (pr : 0 < r)
      (sep : k*ν*r^2*w ≤ 1) :=
    bd G T H w r ht cube tg gl up (k2.trans kh) h5 rate (v₃.trans_le lw) bw
      ((k2.trans wk).trans (by gcongr)) ((mul_le_mul_of_nonneg_right k2 (sq_nonneg H)).trans
        (kw.trans (by gcongr))) pr sep
  have ordinary := nr G Q gl up qp' h H hp hs deep step (k8.trans kh) rfl slope
  have bq : H ≤ Q*ν := by rw [mul_comm,← sq]; nlinarith only [k1.trans kh]
  refine le_trans ?_ (show 6*(ε/6) ≤ ε by linarith)
  refine fine_count_probability hf whole.upper hn gp qp' (show (n:ℝ)^(1/3:ℝ) = T from rfl)
    jp cp hc (k9.trans order) cmp (by linarith only [k7,kh]) bk (by linarith only [hu,hh])
    bn bq wg depth eq (k1.trans kh) pe r₁ r₂ v₁ v₂ v₃ w31 w32 cut mid last ?_
    (supplyN G N dg nl) ordinary (oneBand _ _ w31 b₁ r₁ s₁) (oneBand _ _ w32 b₂ r₂ s₂)
    (oneBand _ _ le_rfl b₃ r₃ s₃)
  rcases first with free|⟨w1,cond⟩
  · refine le_trans (measureReal_mono ?_ (measure_ne_top _ ∅)) (by simpa using ep.le)
    exact fun _ hx => hx (Or.inl free)
  have logBound := (mul_le_mul_of_nonneg_right k5
    (add_nonneg zero_le_one (log_natCast_nonneg n))).trans (logH cond)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (cap G T H cube gl up logBound hu h5 rate)
  intro X fail good
  apply fail
  refine Or.inr ⟨b,Y,(le_div_iff₀' tp).mpr b₃,?_,good⟩
  rw [w1]
  unfold Y
  field_simp
  linarith

theorem fine_grid_lower (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : FineGridLower f := by
  obtain ⟨lam,hf⟩ := h.posDens h0
  obtain ⟨x,hx,ne⟩ := hne
  intro ε he
  obtain ⟨c,D,hc,hd,low⟩ := fine_grid_lower_dens hf ⟨x,hx,by rwa [ext_eq hx]⟩ ε he
  refine ⟨c,D,hc,hd,?_⟩
  filter_upwards [low] with n est G gl gu
  rw [← h.law_ext,← (ext_counts f n G).1]
  exact est G gl gu

/-- Sharp mean order, uniformly over all positive deterministic grids. -/
theorem grid_count_full (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    c*countScale n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*countScale n G :=
  grid_min_order_all h h0 hne (fine_grid_lower h h0 hne)

/-- Both tails with constants fixed before the sample size and grid. -/
theorem grid_count_full_probability (h : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G ∨
      C*countScale n G ≤ gridMinOf f G X} ≤ δ :=
  grid_min_order_probability_all h h0 hne (fine_grid_lower h h0 hne) hδ

end OracleCount.GridH1
