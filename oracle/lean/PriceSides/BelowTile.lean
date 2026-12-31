module
public import PriceSides.BelowSelect
import Mathlib.Tactic

/-! The selection inequality for the fitted histogram on one tile, at the level L + (5/3) log L + x with x → -∞ and
x ≥ -(5/3) log L. The library versions take x ≥ 0, but use it only to keep the price above L. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast

section Joint
open ScanSampleRate GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanPooled ScanWinShift ScanBlocks
open OuterTile OuterTable OuterCompare OuterJoint
variable {f : ℝ → ℝ} {τ α r R η b U : ℝ}
variable {N : ℕ → ℕ} {V Y W Z : ℕ → ℝ} {s T M β : ℝ}

theorem below_prices (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => Z i / V i) atTop (𝓝 0))
    (hz' : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ Z i) :
    Tendsto (fun i => (ScanBlocks.threshold (V i) (Z i) 0 - V i) / V i) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ScanBlocks.threshold (V i) (Z i) 0 ∈ Icc (V i) (2*V i) := by
  have ht := ScanBlocks.threshold_ratio reg.level hz 0
  constructor
  · have h := ht.sub_const 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_div,div_self hi.ne']
  filter_upwards [reg.level.eventually (eventually_ge_atTop 1),hz',
    ShapeSpacing.price reg.level ht] with i hi hx hh
  exact ⟨by unfold ScanBlocks.threshold; linarith only [hx],hh.2⟩

theorem below_joint (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => Z i / V i) atTop (𝓝 0)) (hz' : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ Z i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hr : 0 < r) :
    ∃ κ c J : ℝ, 0 ≤ κ ∧ 0 < c ∧ 1 ≤ J ∧ ∃ err : ℕ → ℝ,
    Tendsto err atTop (𝓝 0) ∧ (∀ i, 0 ≤ err i) ∧
    ∃ B, 1 ≤ B ∧ ∃ H > (0:ℝ), ∀ K : ℝ, 0 ≤ K →
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ Q : ℝ,
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → r ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(H+η)*Y i → y+τ*Y i+(H+η)*Y i ≤ q →
      ∃ (s₀ : ScanPooled.Setup f F y (Y i) τ σ κ c (V i) (N i))
        (E : Set (Fin (N i) → ℝ)), MeasurableSet E ∧
        (data f (N i)).real E ≤ (C+J)/(V i)^6 ∧
        Joined s₀ (W i) ρ α (Z i) r (3*R) (err i) η δ B p q b U Q H C E := by
  obtain ⟨hprice,hwin⟩ := below_prices reg hz hz'
  obtain ⟨B,hB,H,hH,hgeo⟩ := OuterUniform.uniform reg hprice ha hb hu hs
    hf.dens hfu hT hM hβ hR hη
  obtain ⟨κ,c,J,hκ,hc,hJ,e,he,hscan⟩ := OuterEmpty.uniform reg hβ hz ht hb hM
    (show 0 ≤ 3*R by positivity) ha hr U
  have herr : Tendsto (fun i => |e i|) atTop (𝓝 0) := by simpa using he.abs
  refine ⟨κ,c,J,hκ,hc,hJ,_,herr,fun i => abs_nonneg _,B,hB,H,hH,fun K hK => ?_⟩
  obtain ⟨δ,hδ,C,hC,Q,hsite⟩ := hgeo K hK
  refine ⟨δ,hδ,C,hC,Q,?_⟩
  filter_upwards [hsite,hscan,hwin,reg.pos_w,herr.eventually (gt_mem_nhds zero_lt_one),
    ShapeSpacing.widths reg 0 zero_lt_one,reg.h_zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hsite' hscan' hprice' hw he' hwidth hy p q y σ ρ F hp hq hk hst sm hcoup
      hρ hρ' heq ht' hr' hl₁ hr₁ hl₂ hr₂
  obtain ⟨s₀,E,hE,hμ,happrox⟩ := hscan' hf hcoup
  obtain ⟨G,hG,hν,hgood⟩ := hsite' p q hp (sm.base.1.trans sm.base.2) hq hk hst sm.lip
  rw [hf.law_ext] at hν
  have := hf.prob
  refine ⟨s₀,G ∪ E,hG.union hE,(measureReal_union_le G E).trans ?_,?_⟩
  · rw [add_div]
    exact add_le_add hν hμ
  have hwidth' : W i ≤ Y i := by simpa using hwidth.1
  refine join (R := 3*R) hw (hwidth'.trans hy.le) ha hb hu sm.pos (by linarith only [hρ,hη]) hr'
    (by linarith only [hρ']) he'.le ?_ ?_
  · intro X hX D hfit
    exact hgood X (fun h => hX (.inl h)) hprice' le_rfl hfit sm hρ hρ' heq ht.le ht'
      hl₁ hr₁ hl₂ hr₂
  intro A P k
  filter_upwards [happrox k] with ω hω hX hm
  exact hω (fun h => hX (.inr h)) hm

end Joint

section Tile
open ScanSampleRate GeneralPilot HaarRisk EventApply EventMeas ScanPooled ScanBlocks EventTile
variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f : ℝ → ℝ} {α b U s T M β R η τ d : ℝ}

/-- From the lower comparison to the form used by the library. -/
theorem bounds_pair {n : ℕ} {ι : Type} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {fit : (Fin n → ℝ) → Bins}
    {w y h L x δ a D : ℝ} {o : ι → ℝ} (hx : x ≤ 0) (hb : 0 ≤ ScanMargin.margin L) (hD : 0 ≤ D/L^6) (hsub : interior L o ⊆ Ioo 0 τ)
    (hlow : a*EventApply.shift L*(μ.real (cuts fit (h/L^6) y h (interior L o)) - D/L^6) -
      μ.real (failure fit (h/L^6) y h (Ioo 0 τ) w δ α (ScanBlocks.threshold L x 0)) - D/L^6 ≤
      μ.real (marks fit (h/L^6) y h (Ioo 0 τ))) :
    Bounds μ fit w y h τ L x α δ (-x) a 1 D o ∧ Bounds μ fit w y h τ L x α δ x 0 1 D o := by
  have hs : 0 < EventApply.shift L := exp_pos _
  have hs1 : EventApply.shift L ≤ 1 := by
    unfold EventApply.shift ScanTile.penalty
    rw [exp_le_one_iff]
    have hm : 0 ≤ EventRamp.bound L := by unfold EventRamp.bound; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by have := abs_nonneg (-(ScanMargin.delta L)); nlinarith [sq_nonneg (-(ScanMargin.delta L)),mul_nonneg this hm]) hb
  have hM : μ.real (marks fit (h/L^6) y h (interior L o)) ≤ μ.real (cuts fit (h/L^6) y h (Ioo 0 τ)) := by
    refine measureReal_mono ?_
    rintro X ⟨t,ht,l,u,r,hc,_⟩
    exact ⟨t,hsub ht,l,u,r,hc⟩
  have hF : 0 ≤ μ.real (failure fit (h/L^6) y h (Ioo 0 τ) w δ α (ScanBlocks.threshold L x 0)) := measureReal_nonneg
  have hN : 0 ≤ μ.real (cuts fit (h/L^6) y h (Ioo 0 τ)) := measureReal_nonneg
  have up {q : ℝ} (hq : 1 ≤ q) : μ.real (marks fit (h/L^6) y h (interior L o)) ≤
      1*q/EventApply.shift L*(μ.real (cuts fit (h/L^6) y h (Ioo 0 τ))+D/L^6)+
        μ.real (failure fit (h/L^6) y h (Ioo 0 τ) w δ α (ScanBlocks.threshold L x 0)) + D/L^6 := by
    have : 1 ≤ 1*q/EventApply.shift L := by rw [one_mul,le_div_iff₀ hs]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (add_nonneg hN hD)]
  constructor
  · refine ⟨up (one_le_exp (by linarith)),?_⟩
    rw [show rare (x+-x) = 1 by simp [rare],mul_one]
    exact hlow
  · refine ⟨up (by simp [rare]),?_⟩
    rw [zero_mul,zero_mul,zero_mul]
    linarith [measureReal_nonneg (μ := μ) (s := marks fit (h/L^6) y h (Ioo 0 τ))]

theorem tile_lower (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atBot) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hfl : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ x i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hd : 0 < d) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ D > (0:ℝ),
    ∀ a : ℝ, 0 ≤ a → a < 1 →
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → d ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(P+η)*Y i → y+τ*Y i+(P+η)*Y i ≤ q →
      p ≤ y-(3*R)*Y i → y+(3*R)*Y i ≤ q →
      ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (1*b^α) (-(x i)) a 1 D o ∧
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (1*b^α) (x i) 0 1 D o := by
  obtain ⟨κ,c,J,hκ,_,hJ,err,he,he',B,hB,P,hP,hjoint⟩ :=
    below_joint reg hz hfl ha hb hu hs hf hfu hT hM hβ hR hη ht hd
  refine ⟨B,hB,P,hP,fun K hK => ?_⟩
  obtain ⟨δ,_,C,hC,Q,hj⟩ := hjoint K hK
  let a₀ := √(6/R^3)
  let hi := √(6/(2*d)^3)
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have hhi : 0 < hi := by unfold hi; positivity
  let up := hi*(2*R+3*η)
  obtain ⟨J',H,K',_,_,_,_,hrd⟩ := EventBounds.prepare reg he (Eventually.of_forall he')
    ha hb hu hC hK hM hβ hd ha₀ τ T R hi
  refine ⟨constant κ τ C J,by unfold constant; positivity,?_⟩
  intro a h₁ h₁'
  filter_upwards [hj,hrd,EventBounds.allowance_small (tol := 1) (η := 2) reg.level he (by norm_num) hi K' d,reg.pos_w,
    apply_lower (C := fun _ => up) reg.level hx hz tendsto_const_nhds h₁ h₁' H 2,
    hx.eventually (eventually_le_atBot 0)]
    with i hj' rd hsmall hw hLower hx0 p q y σ ρ F hp hq hk hst sm st
      hη' hρ heq ht' hd' hl₁ hr₁ hl₂ hr₂ hl₃ hr₃ fit obs hfit ι hι o pack
  obtain ⟨s₀,E,hE,hprob,joined⟩ := hj' hp hq hk hst sm st hη' hρ heq ht' hd'
    hl₁ hr₁ hl₂ hr₂
  have := hf.prob
  obtain ⟨hlow,hhigh⟩ := EventBounds.slope_bounds (hb.trans_le sm.pos) hd hd' hρ heq
  have hlo : (0:ℝ) ≤ |F y|/√(ext f y)*(2*ρ-3*η) :=
    mul_nonneg (by positivity) (by linarith only [hη',hη])
  have hup : |F y|/√(ext f y)*(2*ρ+3*η) ≤ up :=
    mul_le_mul hhigh (by linarith only [hρ]) (by linarith only [hη',hη]) hhi.le
  have cv := EventJoint.cover joined rd hfit sm st.orient hk hl₃ hr₃ hρ hd' hlow hhigh zero_le_one hlo hup
  have hrdy := rd.quartic
  have hl' := hLower cv hw hrdy.margin hrdy.room.le hsmall.le obs hE pack
  have hbad := charge_le (κ := κ) ht hrdy.level.le hprob
  have hpos : 0 ≤ 2/(V i)^6 := by positivity
  have hbad' := (le_add_of_nonneg_right hpos).trans hbad
  have hnon' : 0 ≤ a * EventApply.shift (V i) := by
    unfold EventApply.shift ScanTile.penalty
    positivity
  have hcon : 0 ≤ constant κ τ C J := by unfold constant; positivity
  refine bounds_pair hx0 hrdy.margin.le (by positivity) ?_ ?_
  · intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    have h1 := pack.left j
    have h2 := pack.right j
    have h3 := OuterGain.size (V i)
    have h4 := hrdy.margin
    unfold EventPoint.retained EventPoint.start at hj
    exact ⟨by linarith only [hj.1,h1,h4],by linarith only [hj.2,h2,h3,h4]⟩
  · dsimp only at hl'
    linarith only [hl',hbad',mul_le_mul_of_nonneg_left hbad hnon']

end Tile

end OracleCount.PriceSides
