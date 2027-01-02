module
public import GridH1.AdaptiveScale
public import GridH1.StrictPhaseSites
public import GridH1.CriticalTransfer
public import GridH1.ArithmeticScale

/-! Sharp order of the least occupied count on a power interval around n^(4/3). -/
open Set MeasureTheory Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle GridGeneral

private theorem absorb_moving {B C c m Q S N V : ℝ}
    (bp : 0 < B) (cp : 0 < C) (hc : 0 < c) (qp : 0 < Q)
    (vp : 0 ≤ V) (ms : m ≤ 2*N+1)
    (big : 32*B*C/c ≤ S) (cmp : Q*S ≤ B*V)
    (bound : c/4*V ≤ 6*Q*N + (Q*(C*m+c/(32*B)*S) +
      (c/32*V+c/32*V+c/32*V))) :
    c/(16*B*(6+2*C))*S ≤ N := by
  have h : C ≤ c/(32*B)*S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hc).mp big]
  have cost : Q*(C*m+c/(32*B)*S) ≤ 2*Q*C*N+c/16*V := by
    calc
      _ ≤ Q*(2*C*N+2*(c/(32*B))*S) := by
        apply mul_le_mul_of_nonneg_left _ qp.le
        linarith only [h,mul_le_mul_of_nonneg_left ms cp.le]
      _ = 2*Q*C*N + c/(16*B)*(Q*S) := by ring
      _ ≤ 2*Q*C*N + c/(16*B)*(B*V) := by gcongr
      _ = _ := by field_simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ qp
  linarith only [mul_le_mul_of_nonneg_left cmp hc.le,
    mul_le_mul_of_nonneg_left bound bp.le,mul_le_mul_of_nonneg_left cost bp.le,
    show 0 ≤ B*c*V by positivity]

def MovingFloor (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(4/3:ℝ)/drift n ≤ G → (G:ℝ) ≤ drift n*(n:ℝ)^(4/3:ℝ) →
    (iidLaw (densLaw f) n).real {X | ¬ CountFloor f X G (c*gridOrder n G)} ≤ ε

variable {f g : ℝ → ℝ} {lam K : ℝ}

def AdaptiveFloor (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^p →
    (iidLaw (densLaw f) n).real {X | ¬ CountFloor f X G (c*gridOrder n G)} ≤ ε

set_option maxHeartbeats 2000000 in
/-- A fraction of the endpoint scale suffices for each prescribed tail budget. -/
theorem endpoint_floor (hf : PosDens f g lam) (hne : ∃ t ∈ Icc (0:ℝ) 1, f t ≠ 1) :
    ∀ ε > 0, ∃ a > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ a*(n:ℝ)^(13/9:ℝ) →
      (iidLaw (densLaw f) n).real {X | ¬ CountFloor f X G (c*gridOrder n G)} ≤ ε := by
  have := hf.prob
  obtain ⟨a,lo,hi,A,B,O,M,c,D,calm,ha,hA,hB,spot,hm,ceiling,hc,hd,supply⟩ :=
    certified_supply_dens hf.toDens hne
  obtain ⟨J,hj,arith⟩ := arithmetic_scale (D := 1) le_rfl ha (T := 1) le_rfl
  have jp : 0 < J+1 := by linarith
  intro ε he
  have ep : 0 < ε/3 := by positivity
  obtain ⟨C,T,cp,tp,nonres⟩ := strict_nonresonant_probability (A := A) hf hB.le ha
    (by positivity : 0 < c/(32*(J+1))) ep
  obtain ⟨κ,hκ,bands⟩ := witness_probability hf spot hA hB calm ha (show 0 ≤ M+1 by linarith)
    (by positivity : 0 < c/32) ep
  let L := max 1 (96/c)
  have hl : 1 ≤ L := le_max_left _ _
  have kp : 0 < κ := by linarith
  let F := (16*(κ*L)*(J+1))^5
  have f1 : 1 ≤ F := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hκ hl))
    (by linarith))
  have fp : 0 < F := by linarith
  refine ⟨1/F,by positivity,c/(16*(J+1)*(6+2*C)),by positivity,?_⟩
  filter_upwards [endpoint_cap F f1,
    bandRoot_atTop.eventually (eventually_ge_atTop κ),supply _ ep,nonres,bands,
    bandRoot_atTop.eventually (eventually_ge_atTop 64),
    bandRoot_atTop.eventually (grow ((64*κ)^10) (by decide : 0 < 6)),
    bandRoot_atTop.eventually (eventually_ge_atTop (4*D)),
    bandRoot_atTop.eventually (eventually_ge_atTop (J+1)),
    bandRoot_atTop.eventually (grow ((256*(M+1)^2)^10) (by decide : 0 < 2)),
    eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (J^5)),
    bandRoot_atTop.eventually (eventually_ge_atTop L),
    bandRoot_atTop.eventually (grow T (by decide : 0 < 26)),
    bandRoot_atTop.eventually (grow (32*(J+1)*C/c) (by decide : 0 < 119))]
    with n cap kx sup nr band big dh db jb cb hn hjn width high large G gl gu
  let x := bandRoot n
  have xo : 1 ≤ x := le_trans (by norm_num : (1:ℝ) ≤ 64) big
  have xp : 0 < x := by linarith
  have sz : (n:ℝ) = x^240 := by
    unfold x bandRoot
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let Q := ⌈J*criticalSize n G⌉₊
  let ν := (n:ℝ)/G
  let H := √ν*√(Q:ℝ)
  let h := √(ν/Q)
  have g1 : x^319 ≤ G := by
    unfold x bandRoot
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact gl
  obtain ⟨g2,capG⟩ := cap G gu
  have gp : 0 < G := by exact_mod_cast (show 0 < x^319 by positivity).trans_le g1
  have low : n^3 ≤ G^4 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_pow,sz,← pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) g1 4)
    rw [← pow_mul]
    exact pow_le_pow_right₀ xo (by decide)
  have up : G ≤ n^2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,sz,← pow_mul]
    exact g2.trans (pow_le_pow_right₀ xo (by decide))
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨qp,_,qu,hp,hs,deep,step,_,_,slope⟩ := arith hn gp hjn
    (by rw [one_pow]; exact one_le_rpow n1 (by norm_num)) low up
  have qp' : 0 < Q := qp
  have eq : h*Q = H := by
    unfold h H
    have np : 0 ≤ ν := by unfold ν; positivity
    rw [sqrt_div np]
    field_simp
    rw [sq_sqrt (by positivity)]
  have sq : H^2 = ν*Q := by
    unfold H
    rw [mul_pow,sq_sqrt (by unfold ν; positivity),sq_sqrt (by positivity)]
  have bound : (n:ℝ)^(3/4:ℝ) ≤ G := by
    rw [sz,show x^240 = (x^60)^4 by ring,← Real.rpow_natCast_mul (by positivity)]
    norm_num
    have small : (x^60)^3 ≤ G := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      have z : (n:ℝ)^3 ≤ (G:ℝ)^4 := by exact_mod_cast low
      rw [sz] at z
      convert z using 1; ring
    simpa using small
  have np : 0 < ν := by unfold ν; positivity
  have hh : 0 < H := by unfold H; positivity
  have ql : criticalSize n G ≤ Q :=
    (le_mul_of_one_le_left (criticalSize_pos hn gp).le hj).trans (Nat.le_ceil _)
  have mp : 0 < M+1 := by linarith
  unfold F at capG
  rw [← mul_assoc (16:ℝ) κ L] at capG
  obtain ⟨base,depth,capQ,first,s1⟩ := adaptive_scale hκ hl dh.le hn gp up sz xo g1 g2 capG
    (by linarith : 1 ≤ J+1) jb mp cb.le ql qu hh sq
  have th : T ≤ H := high.le.trans base.radius
  let Z := max (x^150) (16*κ*(Q:ℝ))
  obtain ⟨zl,zu,cost,mesh⟩ := witness_mesh base big hκ kx hl width capQ
  have zp : 0 < Z := (show 0 < x^135 by positivity).trans_le zl
  obtain ⟨bd,bν,bt,wg,wc,grid⟩ := adaptive_supply base hd hc db
    (show 96/c ≤ L from le_max_right _ _) zp zu cost
  have hsq : h^2 = ν/Q := sq_sqrt (by positivity)
  have dep : 64*κ*x^26 ≤ h*Q := eq.symm ▸ depth
  obtain ⟨r₁,r₂,r₃,mid,last⟩ := witness_spacing xp hκ np qp hsq dep
    (show 16*κ*(Q:ℝ) ≤ Z from le_max_right _ _) zu
  let R₁ := √(x^110/κ/ν)
  let R₂ := √(x^135/κ/ν)
  have rp : 0 < R₁ := by unfold R₁; positivity
  have rp' : 0 < R₂ := by unfold R₂; positivity
  have order := pow_le_pow_right₀ xo (by decide : 110 ≤ 135)
  have b₁ := sup G grid
  have b₂ := nr G Q bound up qp h H hp hs deep step th rfl slope
  have b₃ := band G Q H (x^135) Z R₁ R₂ (4/h) base order zl zu mesh
    rp rp' (by positivity) r₁ r₂ r₃
  have bad := (measureReal_union_le _ _).trans (add_le_add b₁
    ((measureReal_union_le _ _).trans (add_le_add b₂ b₃)))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (bad.trans_eq (by ring))
  intro X fail
  by_contra out
  obtain ⟨o₁,o⟩ := not_or.mp out
  obtain ⟨o₂,o₃⟩ := not_or.mp o
  have supplyX := not_not.mp o₁
  have nonX := not_not.mp o₂
  obtain ⟨u,v,z⟩ := not_not.mp o₃
  have deep64 : 64 ≤ h*Q := le_trans (by
    linarith only [one_le_mul_of_one_le_of_one_le hκ (one_le_pow₀ (n := 26) xo)]
    : 64 ≤ 64*κ*x^26) dep
  rw [show x*x^110 = x^111 by ring] at u
  have cover := fun u => witness_cover (u := u) xp np mp deep64
    (show 256*(M+1)^2*x^111 ≤ h*Q/ν by rw [eq]; exact first)
    rp rp' (by positivity : 0 < 1/(x*x^135)) (by positivity : 0 < 1/(x*Z)) mid last
  apply fail
  intro P fit strict
  obtain ⟨m,s,seq⟩ := fit.1.gridSeq gp
  have total := supplyX.apply_width fit seq bd bν bt Q wg wc
  rw [show 4*(H/4) = H by ring] at total
  have split := certified_split_of_cover (g := g) (a := a) hn gp fit seq hf.cont ceiling
    (one_div_le_one_div_of_le (by positivity : 0 < x^110) (order.trans zl))
    (one_div_le_one_div_of_le (by positivity : 0 < x^135) zl) cover u v z
  have ordinary := nonX P fit strict m s seq
  have count := unmergeable_seq_le_twice hf.cont fit strict seq
  have cube : (n:ℝ) = (x^80)^3 := sz.trans (by ring)
  have tm : (n:ℝ)^(1/3:ℝ) = x^80 := by
    rw [cube,← Real.rpow_natCast_mul (by positivity)]
    norm_num
  obtain ⟨trim,cmp⟩ := moving_comparison hn gp qp (by linarith : 1 ≤ J+1)
    (xo.trans ((show x ≤ x^26 by simpa using pow_le_pow_right₀ xo (by decide : 1 ≤ 26)).trans base.radius)) (by positivity) cube sq qu
  have bigS : 32*(J+1)*C/c ≤ gridOrder n G :=
    large.le.trans s1
  refine absorb_moving (m := m) jp cp hc (by positivity : 0 < (Q:ℝ))
    (by positivity) (by exact_mod_cast count) bigS cmp ?_
  rw [tm] at total
  refine le_trans (by exact le_of_eq (show c/4*(H*G/x^80) = c*(H/4)*G/x^80 by ring)) ?_
  have e : c/32*(H*G/x^80) = c/32*H*G/x^80 := by ring
  rw [e]
  exact total.trans (add_le_add (mul_le_mul_of_nonneg_right trim (Nat.cast_nonneg _))
    (split.trans (add_le_add ordinary le_rfl)))

theorem adaptive_floor {p : ℝ} (hpwr : p < 13/9) (hf : PosDens f g lam) (hne : ∃ t ∈ Icc (0:ℝ) 1, f t ≠ 1) :
    AdaptiveFloor f p := by
  intro ε he
  obtain ⟨a,ha,c,hc,low⟩ := endpoint_floor hf hne ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [low,sub_endpoint hpwr ha] with n h le G gl gu
  exact h G gl (gu.trans le)

theorem moving_floor (hf : PosDens f g lam) (hne : ∃ t ∈ Icc (0:ℝ) 1, f t ≠ 1) :
    MovingFloor f := by
  intro ε he
  obtain ⟨c,hc,p⟩ := adaptive_floor (by norm_num : (4/3+1/3120:ℝ) < 13/9) hf hne ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n prob hn G gl gu
  have np : (0:ℝ) < n := by positivity
  have no : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold drift at gl gu
  rw [← Real.rpow_sub np] at gl
  rw [← Real.rpow_add np] at gu
  exact prob G ((Real.rpow_le_rpow_of_exponent_le no (by norm_num : (319/240:ℝ) ≤ 4/3-1/3120)).trans gl)
    (gu.trans (Real.rpow_le_rpow_of_exponent_le no (by norm_num)))

theorem critical_floor (hf : PosDens f g lam) (hne : ∃ t ∈ Icc (0:ℝ) 1, f t ≠ 1)
    (hk : 0 < K) : CriticalFloor f K := by
  have := hf.prob
  intro ε he
  obtain ⟨c,hc,p⟩ := moving_floor hf hne ε he
  obtain ⟨F,hf1,powers⟩ := critical_powers hk (B := 1) le_rfl
  have fp : 0 < F := by linarith
  refine ⟨c/F,by positivity,?_⟩
  filter_upwards [p,powers,drift_atTop.eventually (eventually_ge_atTop K)]
    with n prob pow le G gl gu
  obtain ⟨_,_,_,_,_,_,lo,_⟩ := pow G gl gu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (prob G (le_trans (by gcongr) gl) (gu.trans (by gcongr)))
  intro X fail good
  apply fail
  intro P fit strict
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left lo hc.le).trans (good P fit strict)

private theorem critical_ext (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hk : 0 < K) : CriticalFloor (ext f) K := by
  obtain ⟨lam,hf⟩ := h.posDens h0
  obtain ⟨x,hx,ne⟩ := hne
  exact critical_floor hf ⟨x,hx,by rwa [ext_eq hx]⟩ hk

/-- Lower tail for the least occupied count, uniform in deterministic grids
within any fixed factor of n^(4/3). -/
theorem grid_critical_probability (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hk : 0 < K) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*(n:ℝ)^(8/15:ℝ)} ≤ ε :=
  critical_lower_probability_of_floor h hk (critical_ext h h0 hne hk)

/-- Matching mean bounds without a logarithmic factor. -/
theorem grid_critical_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hk : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      c*(n:ℝ)^(8/15:ℝ) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(8/15:ℝ) :=
  critical_order_of_floor h h0 hk (critical_ext h h0 hne hk)

/-- The lower tail holds uniformly for deterministic grids in a power interval. -/
theorem grid_moving_probability (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3-1/3120:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(4/3+1/3120:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ ε := by
  obtain ⟨lam,hf⟩ := h.posDens h0
  obtain ⟨x,hx,ne⟩ := hne
  have := hf.prob
  intro ε he
  obtain ⟨c,hc,low⟩ := moving_floor hf ⟨x,hx,by rwa [ext_eq hx]⟩ ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [low,eventually_gt_atTop 0] with n p hn G gl gu
  have np : (0:ℝ) < n := by positivity
  have gp : 0 < G := by exact_mod_cast (show (0:ℝ) < G from lt_of_lt_of_le (by positivity) gl)
  rw [Real.rpow_sub np] at gl
  rw [Real.rpow_add np,mul_comm] at gu
  rw [← h.law_ext,← (ext_counts f n G).1]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (p G gl gu)
  intro X bad good
  exact (not_lt.mpr (good.le_min hf.cont gp)) bad

/-- Matching mean bounds on a power interval around n^(4/3). -/
theorem grid_moving_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3-1/3120:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(4/3+1/3120:ℝ) →
      c*gridOrder n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*gridOrder n G := by
  obtain ⟨c,hc,low⟩ := grid_moving_probability h h0 hne (1/2) (by norm_num)
  obtain ⟨C,hC,up⟩ := grid_min_upper_all h h0
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [low] with n hn G gl gu
  constructor
  · rw [div_mul_eq_mul_div]
    exact mean_half h (mul_nonneg hc.le gridOrder_nonneg) (hn G gl gu)
  exact (up n G).trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) hC.le)

/-- Both constants may depend on the tail probability. -/
theorem grid_endpoint_probability
    (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∀ ε > 0, ∃ a > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ a*(n:ℝ)^(13/9:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ ε := by
  obtain ⟨lam,hf⟩ := h.posDens h0
  obtain ⟨x,hx,ne⟩ := hne
  have := hf.prob
  intro ε he
  obtain ⟨a,ha,c,hc,low⟩ := endpoint_floor hf ⟨x,hx,by rwa [ext_eq hx]⟩ ε he
  refine ⟨a,ha,c,hc,?_⟩
  filter_upwards [low,eventually_gt_atTop 0] with n prob hn G gl gu
  have np : (0:ℝ) < n := by positivity
  have gp : 0 < G := by exact_mod_cast (show (0:ℝ) < G from lt_of_lt_of_le (by positivity) gl)
  rw [← h.law_ext,← (ext_counts f n G).1]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (prob G gl gu)
  intro X bad good
  exact (not_lt.mpr (good.le_min hf.cont gp)) bad

/-- Mean bounds up to a fixed positive fraction of n^(13/9). -/
theorem grid_endpoint_order
    (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a > 0, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ a*(n:ℝ)^(13/9:ℝ) →
      c*gridOrder n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*gridOrder n G := by
  obtain ⟨a,ha,c,hc,low⟩ := grid_endpoint_probability h h0 hne (1/2) (by norm_num)
  obtain ⟨C,hC,up⟩ := grid_min_upper_all h h0
  refine ⟨a,ha,c/2,C,by positivity,hC,?_⟩
  filter_upwards [low] with n hn G gl gu
  constructor
  · rw [div_mul_eq_mul_div]
    exact mean_half h (mul_nonneg hc.le gridOrder_nonneg) (hn G gl gu)
  exact (up n G).trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) hC.le)

/-- Uniform lower tail on n^(319/240) ≤ G ≤ n^p for each fixed p < 13/9. -/
theorem grid_adaptive_probability {p : ℝ} (hpwr : p < 13/9)
    (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^p →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ ε := by
  intro ε he
  obtain ⟨a,ha,c,hc,low⟩ := grid_endpoint_probability h h0 hne ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [low,sub_endpoint hpwr ha] with n h le G gl gu
  exact h G gl (gu.trans le)

/-- Matching mean bounds with adaptive denominator bands. -/
theorem grid_adaptive_order {p : ℝ} (hpwr : p < 13/9)
    (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(319/240:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^p →
      c*gridOrder n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*gridOrder n G := by
  obtain ⟨a,ha,c,C,hc,hC,bounds⟩ := grid_endpoint_order h h0 hne
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [bounds,sub_endpoint hpwr ha] with n b le G gl gu
  exact b G gl (gu.trans le)

/-- The sequence may approach the endpoint more slowly than any power. -/
theorem grid_subendpoint_probability (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {G : ℕ → ℕ}
    (gl : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(319/240:ℝ) ≤ G n)
    (gu : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(13/9:ℝ)) atTop (nhds 0)) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real {X | gridMinOf f (G n) X < c*gridOrder n (G n)} ≤ ε := by
  intro ε he
  obtain ⟨a,ha,c,hc,low⟩ := grid_endpoint_probability h h0 hne ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [low,gl,gu.eventually (gt_mem_nhds ha),eventually_gt_atTop 0]
    with n b l u hn
  exact b _ l ((div_le_iff₀ (by positivity : 0 < (n:ℝ)^(13/9:ℝ))).mp (le_of_lt u))

end OracleCount.GridH1
