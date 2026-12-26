module
public import GridH1.WindowCost
public import GridH1.RefinedRuns

/-! Occupation bound for each window in the three-band reduction. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {A B lo hi lam a C : ℝ} {O : Set ℝ}
private theorem tail_budget {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (vi : Integrable V (iidLaw (densLaw f) n)) (vp : ∀ X, 0 ≤ V X)
    {b ε : ℝ} (hb : 0 < b) (mean : (∫ X, V X ∂iidLaw (densLaw f) n) ≤ b*ε) :
    (iidLaw (densLaw f) n).real {X | b ≤ V X} ≤ ε := by
  apply le_of_mul_le_mul_left _ hb
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ vp) vi b).trans mean

set_option maxHeartbeats 1500000 in
theorem window_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (R v H y : ℝ), WindowScale n G Q (bandRoot n) R v H y κ →
      (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G C R v (1/y^2) H
        (δ*H*G/(bandRoot n)^80)} ≤ ε := by
  have lp := hf.pos
  have := hf.prob
  let α := ε/5
  have ap : 0 < α := by unfold α; positivity
  obtain ⟨q,T₀,hq,_,ht₀,interior⟩ := run_interiors_probability hf.toDens spot hA hB
  obtain ⟨F,J,Y,D₀,M,F₁,J₁,hF,hJ,hY,hD,hM,hf₁,hj₁,tree⟩ := grid_tube_runs_refined hf
  have fp : 0 < F := by linarith
  let u := δ*lam/2/(2*F*6)
  have up : 0 < u := by unfold u; positivity
  have budget : 2*u*F*6 ≤ δ*lam/2 := by unfold u; apply le_of_eq; field_simp
  obtain ⟨c,cc⟩ := exists_nat_gt (2*M+1)
  obtain ⟨r,τ,ρ,tp,rp,rs,cut,coarse⟩ := window_cut c ap up hY hJ
  obtain ⟨L,Z,σ,hl,hz,sp,runs⟩ := few_band_runs hf spot hA hB calm
    (show 0 < |a|/4096 by have := abs_pos.mpr ha; positivity) ap rp
  let P := D₀/α
  have pp : 0 < P := by unfold P; positivity
  have ready := window_ready (by decide : 160 ≤ 160) (Z := max 2 (max T₀ Z)) hq
    (lt_min tp sp) lp
  have cost := window_cost (by linarith : 0 < F₁) hd lp pp fp up budget
  obtain ⟨κ,hκ,geom⟩ := WindowScale.geometry ha hc hl
  refine ⟨κ,hκ,?_⟩
  filter_upwards [runs,interior α ap,bandRoot_atTop.eventually ready,
    bandRoot_atTop.eventually cost,bandRoot_atTop.eventually geom,bandRoot_atTop.eventually coarse,
    bandRoot_atTop.eventually (grow 2 (by decide : 0 < 26)),
    bandRoot_atTop.eventually (grow (1/σ) (by decide : 0 < 110)),
    bandRoot_atTop.eventually (grow (241/min τ σ) (by decide : 0 < 94)),
    bandRoot_atTop.eventually (eventually_gt_atTop (J₁*241/α))]
    with n run int rd pay bg co big tiny logs zlog G Q R v H y win
  let x := bandRoot n
  have s := win.base
  have b := rd n G Q H s.size s.grid s.up s.trials s.radius
  have hx : 1 < x := b.big
  have xp : 0 < x := by linarith
  have gp : 0 < G := by exact_mod_cast (show 0 < (G:ℝ) from
    (show 0 < x^319 by positivity).trans_le s.grid)
  have yl : x^55 ≤ y := win.low
  have yh : y ≤ x^80 := win.high
  have yp := (show 0 < x^55 by positivity).trans_le yl
  have yo := (one_le_pow₀ hx.le).trans yl
  let w := 1/y^2
  have lower : 1/x^160 ≤ w := by unfold w; rw [show x^160 = (x^80)^2 by ring]; gcongr
  have upper : w < σ := by
    unfold w
    rw [div_lt_iff₀ (by positivity)]
    have h : x^110 ≤ y^2 := by rw [show x^110 = (x^55)^2 by ring]; gcongr
    exact lt_of_lt_of_le (by linarith only [(div_lt_iff₀ sp).mp tiny] : 1 < σ*x^110)
      (mul_le_mul_of_nonneg_left h sp.le)
  have logn : 1+log n ≤ 241*x := by
    rw [s.size,log_pow]; norm_num; linarith [log_le_self xp.le]
  have logb : 1+log n ≤ min τ σ*(x^40*y) := by
    refine logn.trans ?_
    calc
      _ ≤ min τ σ*(x^40*x^55) := by
        field_simp
        linarith only [(div_lt_iff₀ (lt_min tp sp)).mp logs]
      _ ≤ _ := by gcongr
  have wp : 0 < w := by unfold w; positivity
  have cube : (n:ℝ) = (x^80)^3 := s.size.trans (by ring)
  have root : ((x^40*y))^2*w = x^80 := by unfold w; field_simp
  obtain ⟨h1,h2⟩ := max_le_iff.mp (b.deep.trans (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n)))
  obtain ⟨h3,h4⟩ := max_le_iff.mp b.high
  obtain ⟨h5,h6⟩ := max_le_iff.mp h4
  have log₁ := logb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have log₂ := logb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have badR := run (x^80) ((x^40*y)) G Q b.t cube b.grid b.up s.qpos C R v w H wp
    upper (by positivity) root log₂ ((max_le_iff.mp h2).2) (b.span.trans lower) h6 s.eq
    (bg n G Q R v H y win)
  have badI := int G Q gp b.up s.qpos w H wp (b.span.trans lower) h5 s.eq O
  obtain ⟨N,nl,nu⟩ := band_depth wp (by unfold w; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ yo))
  have depth := h1.trans (mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg n))
  have scale : M*(2*w)+lam/G ≤ c*width N := by
    have cell : lam/G ≤ w := b.cell.trans lower
    linarith only [mul_le_mul_of_nonneg_right cc.le wp.le,cell,
      mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg c)]
  obtain ⟨M₁,nm,wm,ratio,lev⟩ := refinement_depth hx yl yh nl nu big.le
  obtain ⟨D,U,V₁,id,pd,md,iu,pu,mu,iv,pv,mv,all⟩ := tree n (x^80) b.t cube G
    (by linarith [b.grid,b.t]) N M₁ r c H nm depth (by linarith) b.mesh
  have badD := tail_budget id pd (by positivity : 0 < P*x^80)
    (ε := α) (md.trans_eq (by unfold P; field_simp))
  have badU := tail_budget iu pu (by positivity : 0 < u*(x^40*y))
    (mu.trans (co y yl n N nl log₁))
  have badV := tail_budget iv pv (by positivity : 0 < x^2) (ε := α)
    (mv.trans ((mul_le_mul_of_nonneg_left logn hj₁.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ap).mp zlog).le xp.le])))
  have bad := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add badR badI))
    ((measureReal_union_le _ _).trans (add_le_add badD ((measureReal_union_le _ _).trans (add_le_add badU badV)))))
  refine le_trans ?_ (bad.trans_eq (by unfold α; ring))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all] with X treeX fail
  by_contra h
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  obtain ⟨runX,intX⟩ := not_or.mp h₁
  obtain ⟨dx,rest⟩ := not_or.mp h₂
  obtain ⟨ux,vx⟩ := not_or.mp rest
  apply fail
  intro P' fit m s' seq S sites
  obtain ⟨I,V,cov,sel,num⟩ := (not_not.mp runX) P' fit m s' seq S sites
  have bound := treeX A B w O Q (trialBudget q n) hA hB scale (not_not.mp intX) P' fit I V sel
  rw [cov]
  exact pay n G Q H s y yl yh N M₁ r c ρ nu wm ratio lev rs cut _ _ _ _ _ _ (not_le.mp vx).le (pd X) (by positivity)
    (by positivity) (not_le.mp ux).le (not_le.mp dx).le num b.trials bound
end OracleCount.GridH1
