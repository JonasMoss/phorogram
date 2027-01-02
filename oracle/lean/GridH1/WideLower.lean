module

public import GridH1.WidePath
public import GridH1.SpotOrder

/-! A lower bound on occupied counts for nonuniform Sobolev densities,
uniform in the deterministic grid from n^(3/4) through n². -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {f g : ℝ → ℝ}

def wideOrder (n : ℕ) : ℝ := (n:ℝ)^(5/12:ℝ)/(1+log n)

private theorem paid_lower {u R c C J K m y z x : ℝ}
    (hr : 0 < R) (hc : 0 < c) (hC : 0 < C) (hj : 1 ≤ J)
    (hk : K ≤ 20*J) (hm : 0 ≤ m) (hm' : m ≤ 2*x+1)
    (h : c*(u^5/(32*R)) ≤ 2*z + 2*y + (24+2*C*(1+K))*m)
    (hs : 2*z + 2*y + (24+42*C)*J < c/(64*R)*u^5) :
    c/(128*R*(24+42*C))*(u^5/J) ≤ x := by
  have hj0 : 0 < J := by linarith
  have hp : 24+2*C*(1+K) ≤ (24+42*C)*J := by nlinarith
  have hp' := (mul_le_mul_of_nonneg_right hp hm).trans
    (mul_le_mul_of_nonneg_left hm' (by positivity))
  have he : c*(u^5/(32*R)) = 2*(c/(64*R)*u^5) := by field_simp; ring
  have ht : c/(64*R)*u^5 ≤ 2*(24+42*C)*J*x := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(24+42*C)*J)
  convert ht using 1
  field_simp; ring

private theorem cost_mean {n Q : ℕ} {Z Y : (Fin n → ℝ) → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {u C V : ℝ}
    (hu : 1 ≤ u) (hn : (n:ℝ) = u^12) (hq : 0 < Q) (hC : 0 < C)
    (iz : Integrable Z μ) (iy : Integrable Y μ)
    (hz : ∫ X, Z X ∂μ ≤ C*Q*(1+log n)) (hy : ∫ X, Y X ∂μ ≤ V*u^4) :
    (∫ X, 2*(Z X/Q) + 2*Y X + (24+42*C)*(1+log n) ∂μ) ≤
      (13*(24+44*C)+2*V)*u^4 := by
  have i1 := (iz.div_const (Q:ℝ)).const_mul (2:ℝ)
  have i2 := iy.const_mul (2:ℝ)
  have i3 : Integrable (fun X => 2*(Z X/Q)+2*Y X) μ := i1.add i2
  rw [integral_add i3 (integrable_const _),integral_add i1 i2,
    integral_const_mul,integral_div,integral_const_mul,integral_const,probReal_univ,one_smul]
  have h1 : (∫ X, Z X ∂μ)/Q ≤ C*(1+log n) :=
    (div_le_iff₀ (by positivity : (0:ℝ) < Q)).mpr (hz.trans_eq (by ring))
  have h2 : 1+log n ≤ 13*u^4 := by
    rw [hn,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by linarith : 0 < u),le_self_pow₀ hu (by decide : 4 ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left h2 hC.le]

set_option maxHeartbeats 1600000 in
theorem wide_lower_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < k*wideOrder n} ≤ δ := by
  have := hf.prob
  obtain ⟨A,B,a,c,D,ha,hA,hab,hB,hpos,hc,hd,supply⟩ := joint_supply_dens hf hne
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf.cont.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf.cont.continuousOn
  have sp : Spot f (f x) (f y) A B :=
    ⟨hA.le,hab,hB.le,hpos x hx,fun _ h => hmin h,fun _ h => hmax h⟩
  obtain ⟨lam,hi,hlam,hlx,hyh,clock⟩ := spotClock_good hf sp hA hB
  have hlhi := hlx.trans ((sp.upper x hx).trans hyh)
  obtain ⟨cr,S,hcr,hS,good⟩ := reward_mean lam hi 1 hlam hlhi le_rfl
  obtain ⟨C,hC,charged⟩ := spot_rewarded_sq cr lam hi hcr hlam hlhi
  let R := max D (max S (8/|a|))
  have hr := le_max_left D (max S (8/|a|))
  have hR1 : 1 ≤ R := hd.trans hr
  have hR : 0 < R := by linarith
  have hRS : S ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRa : 8 ≤ |a| * R := by
    have hh : 8/|a| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ (abs_pos.mpr ha),mul_comm] at hh
  let V := 4*(∫ x in (0:ℝ)..1, g x^2) + 4
  let W := 13*(24+44*C)+2*V
  refine ⟨c/(128*R*(24+42*C)),by positivity,?_⟩
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp tendsto_natCast_atTop_atTop
  filter_upwards [supply (δ/2) (by positivity),ht.eventually_ge_atTop R,
    ht.eventually_ge_atTop (W/(δ/2*(c/(64*R)))),eventually_ge_atTop 1] with n hs hu hw hn G lo up
  let u := (n:ℝ)^(1/12:ℝ)
  have hu1 : 1 ≤ u := hR1.trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hn',ht',ho⟩ := root_powers n
  have hg := wide_grid hu1 hn' lo
  have hgd : D*(n:ℝ)^(1/3:ℝ) ≤ G := by
    rw [ht']
    calc D*u^4 ≤ u*u^4 := mul_le_mul_of_nonneg_right (hr.trans hu) (by positivity)
      _ = u^5 := by ring
      _ ≤ u^9 := pow_le_pow_right₀ hu1 (by decide)
      _ ≤ _ := hg
  have hg0 : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  have hG : 0 < G := by exact_mod_cast hg0
  obtain ⟨Q,w⟩ := wide_scale hd hr hRa hu hn' ht' lo
  let b := R*u^3
  let d : Walker := ⟨spotClock f A B G,n,G,Q,√((n:ℝ)/G)*√(Q:ℝ),2,
    if 0 < a then 1 else -1,ENNReal.ofReal cr⟩
  have hd' : d.Good lam hi := by
    have hb : 1 ≤ b := hd.trans w.width
    have hsb : S ≤ b := hRS.trans (le_mul_of_one_le_right hR.le (one_le_pow₀ hu1))
    have h4 : 4*b ≤ √((n:ℝ)/G)*√(Q:ℝ) := w.height
    refine good d (clock n G hn hG) w.qpos ?_ ?_ ?_ w.long ?_ le_rfl rfl
    · change (if 0 < a then (1:ℝ) else -1) = 1 ∨ (if 0 < a then (1:ℝ) else -1) = -1
      split <;> simp
    · exact le_rfl
    · change 2 ≤ 1*(√((n:ℝ)/G)*√(Q:ℝ))
      linarith
    · exact le_trans (by linarith : S ≤ 4*b) h4
  let l := ⌈A*G⌉₊
  let r := ⌊B*G⌋₊
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hr0 : 0 ≤ B*G := mul_nonneg (by linarith) hg0.le
  have hrG : r < G := (Nat.floor_lt hr0).mpr (by nlinarith)
  have hl' : A ≤ (l:ℝ)/G := (le_div_iff₀ hg0).mpr (Nat.le_ceil _)
  have hr' : (r:ℝ)/G ≤ B := (div_le_iff₀ hg0).mpr (Nat.floor_le hr0)
  have hτ : Agrees f d.G d.τ l r := fun i h1 h2 =>
    spotClock_eq hA ⟨hl'.trans (grid_le G h1),(grid_le G h2).trans hr'⟩
  have hloc (i j) (h : wideEligible g A B a G i j) : l ≤ i ∧ j ≤ r :=
    ⟨Nat.ceil_le.mpr ((le_div_iff₀ hg0).mp h.1),Nat.le_floor ((div_le_iff₀ hg0).mp h.2.1)⟩
  obtain ⟨K,hK,hK'⟩ := wide_levels hn hG up
  obtain ⟨Z,iz,z0,zm,za⟩ := charged hf d hd' l r hrG hl hτ up K hK rfl (wideEligible g A B a G)
  have ht1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := by rw [ht']; exact one_le_pow₀ hu1
  obtain ⟨Y,_,y0,iy,ym,ya⟩ := grid_cheap_all hf ht1 (cube_scale n).2.1
    ((le_mul_of_one_le_left (by positivity) hd).trans hgd)
  let μ := iidLaw (densLaw f) n
  let Φ (X : Fin n → ℝ) := 2*(Z X/Q) + 2*Y X + (24+42*C)*(1+log n)
  have iΦ : Integrable Φ μ := (((iz.div_const (Q:ℝ)).const_mul 2).add (iy.const_mul 2)).add
    (integrable_const _)
  have hJ := log_natCast_nonneg n
  have hΦ (X) : 0 ≤ Φ X := by
    have hz := z0 X
    have hy := y0 X
    unfold Φ; positivity
  have hmean : ∫ X, Φ X ∂μ ≤ δ/2*(c/(64*R)*u^5) := by
    rw [ht'] at ym
    have he : ∫ X, Φ X ∂μ ≤ W*u^4 := cost_mean hu1 hn' w.qpos hC iz iy zm ym
    rw [div_le_iff₀ (by positivity)] at hw
    exact he.trans ((mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ u^4)).trans_eq
      (by change u*(δ/2*(c/(64*R)))*u^4 = _; ring))
  refine dens_markov (E := {X | SiteSupply X f G A B c D ∧ SlopeSupply X f g G A B a c D})
    hf (hs G hgd) iΦ hΦ (by positivity) hmean ?_
  filter_upwards [hf.reg n, offTimes_ae hf n G, za] with X hx hoff hz hpair hsmall
  obtain ⟨P,hp,he,strict⟩ := min_no_empty hf.cont X hG
  obtain ⟨m,t,s⟩ := hp.1.gridSeq hG
  obtain ⟨P',hp',hy⟩ := ya X
  have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hp hp')
    (Nat.cast_nonneg n)).trans hy
  have path := wide_path hf ha hd' w rfl rfl rfl hτ hl hl' hr' hloc hx.mem (hoff.counted hf)
    s hp hpair.2 hc (z0 X) hC.le hz
  change c*(u^5/(32*R)) ≤ 2*(Z X/Q) + 2*(n*lossOf f X P) + (24+2*C*(1+K))*m at path
  have hm : (m:ℝ) ≤ 2*gridMinOf f G X + 1 := by rw [he]; exact_mod_cast seq_le_twice s hG X strict
  unfold wideOrder
  rw [ho]
  apply paid_lower hR hc hC (by linarith) hK' (Nat.cast_nonneg _) hm path
  exact lt_of_le_of_lt (by unfold Φ; gcongr : 2*(Z X/Q) + 2*(n*lossOf f X P) +
    (24+42*C)*(1+log n) ≤ Φ X) hsmall

/-- Every deterministic fine grid has the same lower constant, fixed
before δ. The event is evaluated separately on each grid. -/
theorem grid_wide_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < k*wideOrder n} ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := hne
  have h1 := wide_lower_dens h.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  simpa only [(ext_counts f _ _).1,h.law_ext] using h1

/-- Mean lower bound on the least occupied count, allowing arbitrary zeros. -/
theorem grid_wide_mean (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      c*wideOrder n ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  have hp := h.prob
  obtain ⟨c,hc,h1⟩ := grid_wide_probability h hne
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [h1 (1/2) (by norm_num)] with n h1 G hG hGn
  have hi := (counts_integrable h.dens n G).1
  have hm := (GridH1.counts_measurable h.dens.cont n G).1
  rw [(ext_counts f n G).1, h.law_ext] at hi
  rw [(ext_counts f n G).1] at hm
  set J := wideOrder n
  have hJ : 0 ≤ J := by have := log_natCast_nonneg n; unfold J wideOrder; positivity
  have h3 := h1 G hG hGn
  have h4 : {X : Fin n → ℝ | gridMinOf f G X < c*J} = {X | c*J ≤ gridMinOf f G X}ᶜ := by
    ext X; simp
  rw [h4, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)] at h3
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (Eventually.of_forall fun X => (counts_range f G X).1) hi (c*J)
  refine le_trans ?_ h5
  have h6 : 0 ≤ c*J := by positivity
  change _ ≤ _ * (iidLaw (densLaw f) n).real _
  nlinarith

end OracleCount.GridH1
