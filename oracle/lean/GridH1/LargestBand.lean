module
public import GridH1.LargestCosts

/-! The largest denominator band, for arbitrary fixed Calm exceptional sets. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {A B lo hi lam a C K : ℝ} {O : Set ℝ}

def BandBound {n : ℕ} (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G : ℕ) (C R v w H cap : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ m s, GridSeq P G m s → ∀ S : Finset ℕ,
    (∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) → (S.card:ℝ) ≤ cap

def bandRoot (n : ℕ) := (n:ℝ)^(1/240:ℝ)

theorem bandRoot_atTop : Tendsto bandRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/240)).comp tendsto_natCast_atTop_atTop

private theorem tail_budget {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (vi : Integrable V (iidLaw (densLaw f) n)) (vp : ∀ X, 0 ≤ V X)
    {b ε : ℝ} (hb : 0 < b) (mean : (∫ X, V X ∂iidLaw (densLaw f) n) ≤ b*ε) :
    (iidLaw (densLaw f) n).real {X | b ≤ V X} ≤ ε := by
  apply le_of_mul_le_mul_left _ hb
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ vp) vi b).trans mean

set_option maxHeartbeats 1500000 in
theorem largest_scale_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) (hk : 0 < K) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (R v H : ℝ), LargestScale n G Q (bandRoot n) K R v H →
      (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G C R v (1/(bandRoot n)^150) H
        (δ*(bandRoot n)^272)} ≤ ε := by
  have lp := hf.pos
  have := hf.prob
  let α := ε/4
  have ap : 0 < α := by unfold α; positivity
  obtain ⟨q,T₀,hq,_,ht₀,interior⟩ := run_interiors_probability hf.toDens spot hA hB
  obtain ⟨F,J,Y,D₀,M,hF,hJ,hY,hD,hM,tree⟩ := grid_tube_runs hf
  have fp : 0 < F := by linarith
  let u := δ*lam/K/2/(2*F*(6*K))
  have up : 0 < u := by unfold u; positivity
  have budget : 2*u*F*(6*K) ≤ δ*lam/K/2 := by unfold u; apply le_of_eq; field_simp
  obtain ⟨c,cc⟩ := exists_nat_gt (2*M+1)
  obtain ⟨r,τ,ρ,tp,rp,rs,cut,coarse⟩ := tree_cut c ap up hY hJ
  obtain ⟨L,Z,σ,hl,hz,sp,runs⟩ := few_band_runs hf spot hA hB calm
    (show 0 < |a|/4096 by have := abs_pos.mpr ha; positivity) ap rp
  let P := D₀/α
  have pp : 0 < P := by unfold P; positivity
  have ready := LargestScale.ready (K := K) (Z := max 2 (max T₀ Z)) hq
    (lt_min tp sp) lp
  have cost := site_cost hd lp hk pp fp up budget
  have geom := LargestScale.geometry ha hc hl
  filter_upwards [runs,interior α ap,bandRoot_atTop.eventually ready,
    bandRoot_atTop.eventually cost,bandRoot_atTop.eventually geom,bandRoot_atTop.eventually coarse]
    with n run int rd pay bg co G Q R v H s
  let x := bandRoot n
  have b := rd n G Q R v H s
  have hx : 1 < x := b.big
  have xp : 0 < x := by linarith
  have gp : 0 < G := by exact_mod_cast (show 0 < (G:ℝ) from
    (show 0 < x^319 by positivity).trans_le s.grid)
  let w := 1/x^150
  have wp : 0 < w := by unfold w; positivity
  have cube : (n:ℝ) = (x^80)^3 := s.size.trans (by ring)
  have root : (x^115)^2*w = x^80 := by unfold w; field_simp
  obtain ⟨h1,h2⟩ := max_le_iff.mp b.deep
  obtain ⟨h3,h4⟩ := max_le_iff.mp b.high
  obtain ⟨h5,h6⟩ := max_le_iff.mp h4
  have log₁ := b.log.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have log₂ := b.log.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have badR := run (x^80) (x^115) G Q b.t cube b.grid b.up s.qpos C R v w H wp
    (lt_min_iff.mp b.small).2 (by positivity) root log₂ ((max_le_iff.mp h2).2) b.span h6 s.eq
    (bg n G Q K R v H s)
  have badI := int G Q gp b.up s.qpos w H wp b.span h5 s.eq O
  obtain ⟨N,nl,nu⟩ := band_depth wp (by unfold w; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hx.le))
  have depth := h1.trans (mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg n))
  have scale : M*(2*w)+lam/G ≤ c*width N := by
    have cell : lam/G ≤ w := b.cell
    linarith only [mul_le_mul_of_nonneg_right cc.le wp.le,cell,
      mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg c)]
  obtain ⟨D,U,id,pd,md,iu,pu,mu,all⟩ := tree n (x^80) b.t cube G
    (by linarith [b.grid,b.t]) N r c H depth (by linarith) b.mesh
  have badD := tail_budget id pd (by positivity : 0 < P*x^80)
    (ε := α) (md.trans_eq (by unfold P; field_simp))
  have badU := tail_budget iu pu (by positivity : 0 < u*x^115)
    (mu.trans (co n N nl log₁))
  have bad := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add badR badI))
    ((measureReal_union_le _ _).trans (add_le_add badD badU)))
  refine le_trans ?_ (bad.trans_eq (by unfold α; ring))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all] with X treeX fail
  by_contra h
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  obtain ⟨runX,intX⟩ := not_or.mp h₁
  obtain ⟨dx,ux⟩ := not_or.mp h₂
  apply fail
  intro P' fit m s' seq S sites
  obtain ⟨I,V,cov,sel,num⟩ := (not_not.mp runX) P' fit m s' seq S sites
  have bound := treeX A B w O Q (trialBudget q n) hA hB scale (not_not.mp intX) P' fit I V sel
  rw [cov]
  exact pay n G Q R v H s N r c ρ nu rs cut _ _ _ _ _ (pd X) (by positivity)
    (by positivity) (not_le.mp ux).le (not_le.mp dx).le num b.trials bound

private theorem root_pow (n m : ℕ) :
    bandRoot n ^ m = (n:ℝ)^((1/240:ℝ)*m) :=
  (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

/-- Largest-band comparison. For each deterministic choice of the parameters,
outside an event of probability at most ε, every exact grid minimizer and every
certified set of sites satisfy the δ bound. The fixed exceptional set O has
no measurability, component count or rate hypothesis. -/
theorem largest_band_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) (hk : 0 < K) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (R v H : ℝ),
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      (n:ℝ)^(3/5:ℝ)/K ≤ Q → (Q:ℝ) ≤ K*(n:ℝ)^(3/5:ℝ) →
      0 < R → R ≤ K*(n:ℝ)^(7/15:ℝ) →
      0 ≤ v → v ≤ K/(n:ℝ)^(11/15:ℝ) → 0 ≤ H → H^2 = (n:ℝ)/G*Q →
      (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G C R v
        (1/(n:ℝ)^(5/8:ℝ)) H (δ*(n:ℝ)^(17/15:ℝ))} ≤ ε := by
  intro δ hd ε he
  filter_upwards [largest_scale_probability hf spot hA hB calm ha hc hk hd he,
    bandRoot_atTop.eventually (eventually_gt_atTop K)]
    with n prob large G Q R v H gl gu ql qu rp ru vp vu hp eq
  let x := bandRoot n
  have xp : 0 < x := hk.trans large
  have size : (n:ℝ) = x^240 := by unfold x; rw [root_pow]; norm_num
  have eg : (n:ℝ)^(4/3:ℝ) = x^320 := by unfold x; rw [root_pow]; norm_num
  have eq' : (n:ℝ)^(3/5:ℝ) = x^144 := by unfold x; rw [root_pow]; norm_num
  have er : (n:ℝ)^(7/15:ℝ) = x^112 := by unfold x; rw [root_pow]; norm_num
  have ev : (n:ℝ)^(11/15:ℝ) = x^176 := by unfold x; rw [root_pow]; norm_num
  have ew : (n:ℝ)^(5/8:ℝ) = x^150 := by unfold x; rw [root_pow]; norm_num
  have es : (n:ℝ)^(17/15:ℝ) = x^272 := by unfold x; rw [root_pow]; norm_num
  rw [eg] at gl gu
  rw [eq'] at ql qu
  rw [er] at ru
  rw [ev] at vu
  rw [ew,es]
  have gp := (show 0 < x^320/K by positivity).trans_le gl
  have qp := (show 0 < x^144/K by positivity).trans_le ql
  change K < x at large
  apply prob G Q R v H
  change LargestScale n G Q x K R v H
  refine ⟨size,?_,gu,by exact_mod_cast qp,?_,?_,?_,eq,rp,?_,vp,?_⟩
  · refine le_trans ?_ gl
    field_simp; exact large.le
  · refine qu.trans ?_
    field_simp; exact large.le
  · apply le_of_sq_le_sq _ hp
    rw [eq,size]
    calc
      _ ≤ (x^32/K)^2 := by gcongr; field_simp; exact large.le
      _ = x^240/(K*x^320)*(x^144/K) := by field_simp
      _ ≤ _ := by gcongr
  · apply le_of_sq_le_sq _ (by positivity)
    rw [eq,size]
    calc
      _ ≤ x^240/(x^320/K)*(K*x^144) := by gcongr
      _ = _ := by field_simp
  · refine ru.trans ?_
    field_simp; exact large.le
  · refine vu.trans ?_
    field_simp; exact large.le

end OracleCount.GridH1
