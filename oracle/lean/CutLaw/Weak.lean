module
public import CutLaw.Shadow
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! The scaled cuts and the scaled training gain converge jointly in law to the highest point of
the limit process and its height. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised
variable {k : ℕ} {w η c d : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ} {E : Paths k → ℝ}

/-- The scaled cuts and the scaled training gain. -/
def place (P : Problem k) (gain : Curve k) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ) (n : ℕ)
    (X : Fin n → ℝ) : (Fin (k+1) → ℝ) × ℝ :=
  (widthScale n • (T n X - P.s),widthScale n^2 * gain n X (T n X))

theorem place_meas {gain : Curve k} {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hTm : ∀ n, Measurable (T n)) {n : ℕ}
    (hg : AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n)) :
    AEMeasurable (place P gain T n) (sampleLaw P.f n) := by
  have h : Measurable fun X => widthScale n • (T n X - P.s) := 
    ((hTm n).sub_const P.s).const_smul (widthScale n)
  exact h.aemeasurable.prodMk (hg.const_mul _)

theorem place_le (hP : Setting P w η c d E) {risk gain : Curve k} (hS : Scores P w risk gain)
    {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : ∀ n X, T n X ∈ Cuts k w) {o : ℕ → ℝ}
    (ho : Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0)) {A : ℝ}
    (hr : ∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
      widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n ≤ A)
    (hgm : ∀ n, AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n))
    (hb : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n)
    {F : Set ((Fin (k+1) → ℝ) × ℝ)} (hF : IsClosed F) {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hτ : 0 < τ) : ∀ᶠ n in atTop, sampleLaw P.f n (place P gain T n ⁻¹' F) ≤
      paths k ((pathField P.f P.s η (widthScale n) 1) ⁻¹'
        Hits P hP.pos hP.room (Metric.cthickening ε F) (widthScale n) δ) + ENNReal.ofReal τ := by
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP
  have := hf.prob
  obtain ⟨A',hA',hev⟩ := excess_bounded hf hc hS hT hr (half_pos hτ)
  let e := min (min (δ/2) 1) (min (δ/(8*A')) (ε/(8*A')))
  have he : 0 < e := by unfold e; positivity
  have e1 : e ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e*A' ≤ δ/8 := by
    have : e ≤ δ/(8*A') := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have e4 : e*A' ≤ ε/8 := by
    have : e ≤ ε/(8*A') := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let κ := min (δ/40) (ε/14)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ1 : κ ≤ δ/40 := min_le_left _ _
  have hκ2 : κ ≤ ε/14 := min_le_right _ _
  have hκe : e*κ ≤ κ := mul_le_of_le_one_left hκ.le e2
  obtain ⟨K,hK,hsc⟩ := hS e he
  obtain ⟨K₂,hK₂,hn⟩ := noise_near hf hw hs hη hc he
  obtain ⟨C,c₀,hC,hc₀,hk⟩ := exists_uniformKMT
  let S := ∑ j, |P.coef j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let θ := fun n => √(|kmtRate C c₀ n| + 1/widthScale n)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa [θ] using (((kmtRate_tendsto C c₀).abs.add (scale_top.const_div_atTop 1)).sqrt)
  let B := fun n : ℕ => (K*(2*((1+Real.log n)/widthScale n)) + 4*S*θ n + K₂/widthScale n)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((slack_bound.const_mul K).add (hθ.const_mul (4*S))).add
      (scale_top.const_div_atTop K₂)
  have hbig : Tendsto (fun n : ℕ => c*(widthScale n*η)^2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (scale_top.atTop_mul_const hη.pos)).const_mul_atTop hc.1
  filter_upwards [hev,hsc,hb,eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1),
    hB.eventually_lt_const (show 0 < κ*(τ/2) by positivity),hbig.eventually_gt_atTop A',
    ho.eventually_lt_const (show 0 < δ/4 by positivity)] with n h1 h2 h3 hn0 hm1 h4 h5 h6
  have := NeZero.mk hn0.ne'
  let m := widthScale n
  have hm : 0 < m := by have : 1 ≤ m := hm1; linarith
  obtain ⟨Bad,hBad,hgood⟩ := h1
  obtain ⟨Ω,_,μ,_,X,Y,D,Z,h⟩ := hk.compare hC hc₀ hf.h1 hn0
  have hsX : MeasurePreserving X μ (sampleLaw P.f n) := h.sample
  have hθn : 0 < θ n := by unfold θ; positivity
  have hrate : kmtRate C c₀ n ≤ θ n^2 := by
    have : θ n^2 = |kmtRate C c₀ n| + 1/widthScale n := Real.sq_sqrt (by positivity)
    rw [this]; exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  let ks := fun ω => √(slack n (discrepancy (densLaw P.f) (X ω)))
  let R := fun ω => rest K K₂ S (θ n) m (ks ω) (m*m/n*D ω) (Z ω)
  obtain ⟨iR,hR⟩ := rest_mean (K₂ := K₂) hf h hK hS0 hθn hrate
  have hR0 (ω) : 0 ≤ R ω := by unfold R rest; positivity
  have hRb : μ {ω | κ ≤ R ω} ≤ ENNReal.ofReal (τ/2) := by
    have a := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hR0) iR κ
    have b : μ.real {ω | κ ≤ R ω} ≤ τ/2 := le_of_mul_le_mul_left (a.trans (hR.trans h4.le)) hκ
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal b
  have hXb : μ (X ⁻¹' Bad) ≤ ENNReal.ofReal (τ/2) := by
    refine (Measure.le_map_apply hsX.measurable.aemeasurable Bad).trans ?_
    rw [hsX.map_eq,← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hBad
  let V := fun ω => sampleField P.s η m (Y ω)
  let H := Hits P hw hη (Metric.cthickening ε F) m δ
  have hV : MeasurePreserving V μ ((paths k).map (pathField P.f P.s η m 1)) :=
    noise_law hf hw hs hη h hm1 one_pos
  have hH : MeasurableSet H := hits_meas hw hη Metric.isClosed_cthickening m δ
  have e5 : μ (V ⁻¹' H) = paths k (pathField P.f P.s η m 1 ⁻¹' H) := by
    rw [hV.measure_preimage hH.nullMeasurableSet,Measure.map_apply (pathField_meas _ _) hH]
  have e6 := hsX.measure_preimage ((place_meas hTm (hgm n)).nullMeasurableSet_preimage
    hF.measurableSet)
  have hsub : X ⁻¹' (place P gain T n ⁻¹' F) ≤ᵐ[μ] (V ⁻¹' H ∪ (X ⁻¹' Bad ∪ {ω | κ ≤ R ω}) : Set Ω) := by
    filter_upwards [coupled hf h,hsX.quasiMeasurePreserving.ae (sample_in hf n),
      hsX.quasiMeasurePreserving.ae h3] with ω a1 a2 a3 a4
    by_contra hno
    have hno' : ω ∉ (V ⁻¹' H ∪ (X ⁻¹' Bad ∪ {ω | κ ≤ R ω}) : Set Ω) := hno
    simp only [mem_union,not_or] at hno'
    obtain ⟨b1,b2,b3⟩ := hno'
    have b3' : R ω < κ := not_le.mp b3
    apply b1
    have hsq : ks ω^2 = slack n (discrepancy (densLaw P.f) (X ω)) :=
      Real.sq_sqrt ((sq_nonneg _).trans (slack_ge hn0 _))
    obtain ⟨h',c1,c2,c3⟩ := shadow hf hw hs hD hη hc (g := gain n (X ω)) (A := A')
      (δ := δ) (ε := ε) (κ := κ) (o := o n) (e := e) hm1 hθn hK hK₂ hS0 he
      (by linarith) hκ hA' h5 (hn n (X ω) (Y ω) m _ _ _ _ hm hθn a1) b3'.le
      (fun t ht => by
        have := h2 (X ω) _ 0 (by norm_num) a2 (fun x hx => G_le hf (X ω) hx) t ht
        rw [zero_mul,sub_zero,add_zero,one_mul] at this
        exact this.trans_eq (by rw [hsq]))
      (hT n (X ω)) a3 (hgood _ b2) (by linarith) (by linarith) (by linarith)
    refine ⟨h',Metric.mem_cthickening_of_dist_le _ _ _ _ (show place P gain T n (X ω) ∈ F from a4) ?_,c3⟩
    rw [dist_comm,Prod.dist_eq]
    exact max_le (by rw [dist_eq_norm]; exact c1) (by rw [Real.dist_eq]; exact c2)
  calc _ = μ (X ⁻¹' (place P gain T n ⁻¹' F)) := e6.symm
    _ ≤ μ (V ⁻¹' H ∪ (X ⁻¹' Bad ∪ {ω | κ ≤ R ω})) := measure_mono_ae hsub
    _ ≤ μ (V ⁻¹' H) + (ENNReal.ofReal (τ/2) + ENNReal.ofReal (τ/2)) :=
      (measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add hXb hRb)) _)
    _ = _ := by rw [e5,← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- Joint convergence in law of the scaled cuts and the scaled gain. -/
theorem place_law (hP : Setting P w η c d E) (hQ : Approx P Q) (hQc : Continuous Q)
    {risk gain : Curve k} (hS : Scores P w risk gain)
    {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : ∀ n X, T n X ∈ Cuts k w) {o : ℕ → ℝ}
    (ho : Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0)) {A : ℝ}
    (hr : ∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
      widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n ≤ A)
    (hgm : ∀ n, AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n))
    (hb' : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n)
    {U : Paths k → Fin (k+1) → ℝ}
    (hU : ∀ᵐ p ∂paths k, IsPeak (limitValue P Q p) (U p))
    (hZ : AEMeasurable (fun p => (U p,limitValue P Q p (U p))) (paths k)) :
    haveI := hP.dens.prob
    TendstoInDistribution (place P gain T) atTop (fun p => (U p,limitValue P Q p (U p)))
      (fun n => sampleLaw P.f n) (paths k) := by
  have := hP.dens.prob
  refine ⟨fun n => place_meas hTm (hgm n),hZ,?_⟩
  let ζ := fun p => (U p,limitValue P Q p (U p))
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  change limsup (fun n => (sampleLaw P.f n).map (place P gain T n) F) atTop ≤ (paths k).map ζ F
  refine le_of_forall_gt fun b hb => ?_
  obtain ⟨b₁,hb1,hb2⟩ := exists_between hb
  have hth : Tendsto (fun r : ℝ => (paths k).map ζ (Metric.cthickening r F)) (𝓝 0)
      (𝓝 ((paths k).map ζ F)) :=
    tendsto_measure_cthickening_of_isClosed ⟨1,one_pos,measure_ne_top _ _⟩ hF
  obtain ⟨r,hr1,hr2⟩ := ((hth.eventually_lt_const hb1).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  have hr0 : (0:ℝ) < r := hr2
  have hmeas {G : Set ((Fin (k+1) → ℝ) × ℝ)} (hG : IsClosed G) :
      paths k {p | ζ p ∈ G} = (paths k).map ζ G := (Measure.map_apply_of_aemeasurable hZ
        hG.measurableSet).symm
  obtain ⟨δ,hδ,hlim⟩ := hits_limit hP.dens hP.pos hP.room hP.coer hQ hQc hP.dpos hP.tame hU
    (Metric.isClosed_cthickening (δ := r/2) (E := F)) (half_pos hr0) (b := b₁) (by
      change paths k {p | ζ p ∈ _} < _
      rw [hmeas Metric.isClosed_cthickening]
      refine (measure_mono ?_).trans_lt hr1
      refine (Metric.cthickening_cthickening_subset (by positivity) (by positivity) F).trans ?_
      rw [add_halves])
  obtain ⟨τ,hτ,hτb⟩ : ∃ τ : ℝ, 0 < τ ∧ b₁ + ENNReal.ofReal τ < b := by
    obtain ⟨x,hx,hxb⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hb2
    exact ⟨x,by exact_mod_cast hx,by simpa using hxb⟩
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hτb
  filter_upwards [hlim,place_le hP hS hTm hT ho hr hgm hb' hF (half_pos hr0) hδ hτ] with n h1 h2
  rw [Measure.map_apply_of_aemeasurable (place_meas hTm (hgm n)) hF.measurableSet]
  exact h2.trans (add_le_add_left h1.le _)

/-- Slutsky's lemma for changing sample spaces. -/
theorem slutsky {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {X Y : ∀ i, Ω i → S} {Z : Ω' → S} (h : TendstoInDistribution X l Z μ ν)
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hd : ∀ ε > 0, ∀ τ > 0, ∀ᶠ i in l, ∃ Bad : Set (Ω i), (μ i).real Bad ≤ τ ∧
      ∀ x ∉ Bad, dist (Y i x) (X i x) ≤ ε) : TendstoInDistribution Y l Z μ ν := by
  have hZ := h.aemeasurable_limit
  refine ⟨hY,hZ,?_⟩
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  change limsup (fun n => (μ n).map (Y n) F) l ≤ ν.map Z F
  refine le_of_forall_gt fun b hb => ?_
  obtain ⟨b₁,hb1,hb2⟩ := exists_between hb
  have hth : Tendsto (fun r : ℝ => ν.map Z (Metric.cthickening r F)) (𝓝 0) (𝓝 (ν.map Z F)) :=
    tendsto_measure_cthickening_of_isClosed ⟨1,one_pos,measure_ne_top _ _⟩ hF
  obtain ⟨r,hr1,hr2⟩ := ((hth.eventually_lt_const hb1).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  obtain ⟨τ,hτ,hτb⟩ : ∃ τ : ℝ, 0 < τ ∧ b₁ + ENNReal.ofReal τ < b := by
    obtain ⟨x,hx,hxb⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hb2
    exact ⟨x,by exact_mod_cast hx,by simpa using hxb⟩
  have hl : limsup (fun n => (μ n).map (X n) (Metric.cthickening r F)) l ≤
      ν.map Z (Metric.cthickening r F) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto Metric.isClosed_cthickening
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hτb
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hr1),hd r hr2 τ hτ] with n h1 ⟨Bad,h2,h3⟩
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)
    Metric.isClosed_cthickening.measurableSet] at h1
  rw [Measure.map_apply_of_aemeasurable (hY n) hF.measurableSet]
  refine (measure_mono (t := X n ⁻¹' Metric.cthickening r F ∪ Bad) fun x hx => ?_).trans
    ((measure_union_le _ _).trans (add_le_add h1.le ?_))
  · by_cases hxb : x ∈ Bad
    · exact Or.inr hxb
    · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hx (by rw [dist_comm]; exact h3 x hxb))
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2

end OracleCount.FactorFour.CutLaw
