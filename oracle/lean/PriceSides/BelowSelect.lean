module
public import PriceSides.BelowScan
import Mathlib.Tactic

/-! The selection inequality of `ScanSelected.lower` and its transfers, for levels far below the critical one. The factor
a·rare(x) is replaced by any a < 1. Everything else is as in the library. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real MeasureTheory ProbabilityTheory Set Filter Topology Function Penalised Penalised.Extreme Penalised.Extreme.Fast

section Cell
open ScanBlocks ScanRebuild ScanRescale ScanEnvelope ScanPin ScanTrim OracleCount.Penalised.Local

variable {L x C B V : ℕ → ℝ} {c a : ℝ}

theorem band_sure {z S T : ℕ → ℝ} {v : ℕ → Ends} (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atBot) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c))
    (hl : Tendsto (fun n => S n-B n) atTop atTop)
    (hr : Tendsto (fun n => T n-B n) atTop atTop) (ha : a < 1) :
    ∀ᶠ n in atTop, a < bandProbability (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) := by
  have hp := bridge_sure (z := fun n => z n-1/L n) hL hx hs (H := 1) (by
    filter_upwards [i.room,i.left.eventually (eventually_ge_atTop 1),
      hL.eventually (eventually_gt_atTop 0)] with n hn hn' hp
    exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))) one_pos hC i.left i.right i.slope_left i.slope_right
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop 1),hp.eventually (lt_mem_nhds ha)] with n hl' hr' hn
  exact lt_of_lt_of_le hn (measureReal_mono (central_sub hl' hr') (measure_ne_top law2 _))

private theorem sub {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧ ∀ n, P (ns n) :=
  subseq_forall_of_frequently (p := P) tendsto_id h

variable {L x C B V : ℕ → ℝ} {c a : ℝ}

private theorem norm_small (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0))
    {v : ℕ → ScanPin.Ends} (he : ∀ n, ‖v n‖ ≤ V n) :
    Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (norm_nonneg _) hn
  filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
  exact div_le_div_of_nonneg_right (he n) hn

theorem envelope_lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) 
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 1) :
    ∀ᶠ n in atTop, ∀ T o : ℝ, 0 ≤ o → ∀ p : Mark, inside T (L n) (B n) (V n) p →
      a ≤ (ScanCell.mass T (L n) (x n) o (C n) 0 p).toReal := by
  by_contra h
  have hf := not_eventually.mp h
  push Not at hf
  obtain ⟨ns,hns,hn⟩ := sub hf
  choose T o ho hbad using hn
  choose p hp hfail using hbad
  let z := fun n => o n + (p n).2.2
  let S := fun n => L (ns n) * (p n).2.2
  let D := fun n => L (ns n) * (T n - (p n).2.2)
  let v := fun n => scaledEnds (L (ns n)) 0 (p n).1 (p n).2.1
  have hz : ∀ᶠ n in atTop, S n ≤ L (ns n) * z n := by
    filter_upwards [(hL.comp hns).eventually (eventually_ge_atTop 0)] with n hL'
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ho n)) hL'
  have he := norm_small (V := V ∘ ns) (v := v) (hb.comp hns) (hv.comp hns)
    (fun n => (hp n).1.2)
  have hi := ScanCore.interior_of_half (L := L ∘ ns) (z := z) (S := S) (T := D)
    (v := v) (hb.comp hns) he hz (by
      filter_upwards [(hb.comp hns).eventually (eventually_ge_atTop 0)] with n hb'
      have hn : (B ∘ ns) n / 2 ≤ (B ∘ ns) n := by linarith
      exact ⟨hn.trans (hp n).2.1,hn.trans (hp n).2.2⟩)
  have hl := band_sure (B := fun _ => 0) hi (hL.comp hns) (hx.comp hns)
    (hs.comp hns) (hC.comp hns) (by simpa using hi.left)
    (by simpa using hi.right) hconstant
  obtain ⟨n,hl',hL',hb'⟩ := (hl.and (((hL.comp hns).eventually (eventually_gt_atTop 0)).and
    ((hb.comp hns).eventually (eventually_ge_atTop 0)))).exists
  have h := hfail n
  simp only [Function.comp_apply] at hL' hb' hl'
  rw [ScanCell.mass_eq hL' le_rfl (hp n).1.1, ScanCore.inside (hb'.trans (hp n).2.1)
    (hb'.trans (hp n).2.2)] at h
  exact (not_lt.mpr hl'.le) h

end Cell

section External
open ScanMinimum ScanExtend ScanArgmin ScanOutside ScanCell ScanBlocks ScanReveal ScanEnvelope OracleCount.Penalised.Local
variable {L x C B V : ℕ → ℝ} {c a T : ℝ}

theorem reveal_lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 1) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set View, MeasurableSet E →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2) →
      a * wiener.real (seen ht o ⁻¹' E) ≤
        (wiener.prod wiener).real (wins ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [envelope_lower hL hx hs hC hb hv hconstant] with n hn T o ht ho E he hg
  rw [joint_real ho ht _ _ _ _ he,mul_comm a,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) (bounded ..) ?_
  filter_upwards [ae_restrict_mem ((seen_meas ht o) he)] with W hw
  exact hn _ _ ho _ (hg _ hw)

open ScanExternal
variable {Ω : Type*} [MeasurableSpace Ω] {E : Set (Ω × View)} {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem prod_real {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {D : Set (Ω × Y)} (hd : MeasurableSet D) :
    (μ.prod ν).real D = ∫ d, ν.real (Prod.mk d ⁻¹' D) ∂μ := by
  rw [measureReal_def,Measure.prod_apply hd]
  exact (integral_toReal (measurable_measure_prodMk_left hd).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

theorem external_lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 1) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View), MeasurableSet E →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (ScanExternal.hits ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [reveal_lower hL hx hs hC hb hv hconstant] with n hn Ω inst μ hμ T o ht ho E he hg
  have hh := hits_meas ht (L n) (x n) o (C n) 0 he
  have he' := base_meas ht o he
  rw [prod_real hh,prod_real he',← integral_const_mul]
  refine integral_mono ((Measure.integrable_measure_prodMk_left he' (measure_ne_top _ _)).const_mul _)
    (Measure.integrable_measure_prodMk_left hh (measure_ne_top _ _)) ?_
  exact fun d => hn _ _ ht ho _ (measurable_prodMk_left (x := d) he)
    (fun y hy => hg (d,y) hy)

private theorem replace_event (ht : 0 < T) (L x o c B : ℝ)
    (he : NullMeasurableSet E (μ.prod (wiener.map (seen ht o)))) :
    ∃ F : Set (Ω × View), MeasurableSet F ∧ F ⊆ E ∧
      base ht o F =ᵐ[μ.prod wiener] base ht o E ∧
      ScanExternal.hits ht L x o c B F =ᵐ[μ.prod (wiener.prod wiener)] ScanExternal.hits ht L x o c B E := by
  let ν := μ.prod (wiener.map (seen ht o))
  let F := (toMeasurable ν Eᶜ)ᶜ
  have hs : F ⊆ E := fun y hy => by
    by_contra h
    exact hy (subset_toMeasurable ν Eᶜ h)
  have hmap : MeasurePreserving (seen ht o) wiener (wiener.map (seen ht o)) :=
    ⟨seen_meas ht o,rfl⟩
  have ha := (MeasurePreserving.id μ).prod hmap
  have hb : base ht o F =ᵐ[μ.prod wiener] base ht o E :=
    ha.quasiMeasurePreserving.preimage_ae_eq he.compl_toMeasurable_compl_ae_eq
  refine ⟨F,(measurableSet_toMeasurable ..).compl,hs,hb,?_⟩
  have hfst : MeasurePreserving Prod.fst (wiener.prod wiener) wiener :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hp := ((MeasurePreserving.id μ).prod hfst).quasiMeasurePreserving.preimage_ae_eq hb
  filter_upwards [hp] with q hq
  have hi : (q.1,seen ht o q.2.1) ∈ F ↔ (q.1,seen ht o q.2.1) ∈ E := hq
  exact and_congr_left' hi

theorem external_null (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 1) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View),
      NullMeasurableSet E (μ.prod (wiener.map (seen ht o))) →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (ScanExternal.hits ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [external_lower hL hx hs hC hb hv hconstant]
    with n hn Ω inst μ hμ T o ht ho E he hg
  obtain ⟨F,hf,hsub,hb',hh⟩ := replace_event ht (L n) (x n) o (C n) 0 he
  rw [← measureReal_congr hb',← measureReal_congr hh]
  exact hn μ T o ht ho F hf fun y hy => hg y (hsub hy)

end External

section Select
open ScanBlocks ScanReveal ScanTile ScanEnvelope ScanExternal
open OracleCount.Penalised.Local hiding value
variable {L x C B V : ℕ → ℝ} {c a : ℝ}

theorem selected_lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (ha : 0 ≤ a) (hd : a < 1) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A : ℝ} (ht : 0 < T), 0 < d → ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    ∀ (E : ι → Set (Ξ × View)) (Y : ι → Set (Ξ × Path)),
    (∀ i, NullMeasurableSet (E i) (ν.prod (wiener.map (seen ht (o i))))) →
    (∀ i, NullMeasurableSet (Y i) (ν.prod wiener)) →
    (∀ i, ∀ y ∈ E i, inside T (L n) (B n) (V n) y.2.2) →
    (∀ i, ScanTile.Moves d δ A (Y i) (base ht (o i) (E i))) →
    Pairwise (Disjoint on fun i => base ht (o i) (E i)) →
    ∀ {M N F G : Set Ω},
    N ⊆ (⋃ i, partialData f ⁻¹' Y i) ∪ G →
    (⋃ i, f ⁻¹' ScanExternal.hits ht (L n) (x n) (o i) (C n) 0 (E i)) ⊆ M ∪ F →
    a * (penalty d δ A * (μ.real N - μ.real G)) - μ.real F ≤ μ.real M := by
  filter_upwards [external_null hL hx hs hC hb hv hd]
    with n hn Ω Ξ mΩ mΞ ι hi μ hm ν hν f hf T d δ A ht hd' o ho E Y he hy hg hmove hdis M N F G hcov hforce
  refine ScanTile.lower hf hd' ha
    (fun i => base_nullMeas ht (o i) (he i))
    (fun i => hits_nullMeas ht _ _ _ _ _ (he i)) hy ?_ ?_ hmove hdis hcov hforce
  · exact fun i => hn ν T (o i) ht (ho i) (E i) (he i) (hg i)
  exact fun i q hq => hq.1

open ScanWinShift ScanMove ScanTest ScanLowerShift ScanSource ScanSqueeze

theorem squeeze_lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0))
    (ha : 0 ≤ a) (hconst : a < 1) (η : ℝ) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A ε e σ : ℝ} (ht : 0 < T), 0 < d → 4*d ≤ T → 0 ≤ ε → σ+3*e ≤ η →
    ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    Pairwise (Disjoint on fun i => Ioo (o i) (o i+T)) →
    ∀ (D : Ξ → Table) {P : Type*} [MeasurableSpace P] [StandardBorelSpace P],
    ScanWinMeas.Params D P →
    let E := fun i => decisive D (o i) T (L n) (B n) (V n) ε
    ∀ {M N F G : Set Ω},
    (∀ ω ∈ N, ω ∉ G → ∃ i, partialData f ω ∈
      inverse ht D (o i) (L n) (B n) (V n) ε d δ A) →
    (∀ i ω, partialData f ω ∈ base ht (o i) (E i) →
      ω ∉ M → ω ∉ F → ∃ t k, ∃ S : Scores T,
      Approx S (L n) (x n) (o i) e (f ω).2.2 ∧
      Compared S.proxy (ScanOutside.core (o i) T (f ω).2.1) (L n) k e t ∧
      Near S (L n) σ (S.empty t) ∧ 0 ≤ k ∧ k ≤ C n) →
    a * (penalty d (-δ) A * (μ.real N - μ.real G)) - μ.real F ≤ μ.real M := by
  have hs' : Tendsto (fun n => (x n+η)/L n) atTop (𝓝 0) := by
    simp only [add_div]
    simpa only [add_zero] using hs.add ((tendsto_const_nhds (x := η)).div_atTop hL)
  filter_upwards [selected_lower hL (tendsto_atBot_add_const_right _ η hx)
    hs' hC hb hv ha hconst] with n hn Ω Ξ mΩ mΞ bΞ ι hi μ hμ ν hν f hf T d δ A ε e σ ht hd hw he hη
    o ho hdis D P mP sP param E M N F G hcov hforce
  have hE (i : ι) : NullMeasurableSet (E i) (ν.prod (wiener.map (seen ht (o i)))) :=
    ScanWinMeas.decisive_null param ..
  have hh (i : ι) : o i+d+d ≤ o i+T-2*d := by linarith
  let Y := fun i => inverse ht D (o i) (L n) (B n) (V n) ε d δ A
  refine hn hf ht hd o ho E Y hE
    (fun i => source_null (add_nonneg (ho i) hd.le) hd (hh i) (-δ) A
      (base_nullMeas ht _ (hE i)))
    (fun _ _ h => h.2.2.1)
    (fun i => source_moves (add_nonneg (ho i) hd.le) (hh i) ..)
    (ScanLowerShift.disjoint ht ho D _ _ _ he hdis) ?_ (force_mark ht hη hforce)
  intro ω hω
  by_cases h : ω ∈ G
  · exact .inr h
  exact .inl (mem_iUnion.mpr (hcov ω hω h))

end Select

section Pool
open ScanPooled ScanSlice ScanPhysical ScanHungarian ScanWinShift ScanTest ScanLowerShift ScanExternal ScanBlocks OuterPool
open OracleCount.Penalised.Local hiding value
variable {V x C B Z : ℕ → ℝ} {a c₀ : ℝ}

theorem pool_lower (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c₀)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun i => Z i / B i) atTop (𝓝 0))
    (ha : 0 ≤ a) (hconst : a < 1) (η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f D : ℝ → ℝ} {y h τ σ κ c : ℝ}
      (s : ScanPooled.Setup f D y h τ σ κ c (V i) n)
      {T d δ A ε e tol : ℝ} (ht : 0 < T), 0 < d → 4*d ≤ T → 0 ≤ ε → tol+3*e ≤ η →
    ∀ {ι : Type} [Fintype ι] (o : ι → ℝ), (∀ j, 0 ≤ o j) →
    Pairwise (Disjoint on fun j => Ioo (o j) (o j+T)) →
    ∀ {M N F G : Set (Fin n → ℝ)}, NullMeasurableSet M (data f n) →
      NullMeasurableSet N (data f n) → NullMeasurableSet F (data f n) →
      NullMeasurableSet G (data f n) →
    (∀ I P, Coupled s I P →
      ∃ tab : Outside I → Table, Nonempty (ScanWinMeas.Params tab OuterParams.Param) ∧
        OnSample s I P G (fun ω => readout f y h τ I ω ∈ N →
          ∃ j, (ω.1,(ScanTransfer.pair s.mesh τ ω.2).1) ∈
            ScanSqueeze.inverse ht tab (o j) (V i) (B i) (Z i) ε d δ A) ∧
        OnSample s I P F (fun ω => readout f y h τ I ω ∉ M →
          let W := ScanTransfer.pair s.mesh τ ω.2
          ∀ j, (ω.1,W.1) ∈ ScanExternal.base ht (o j)
            (decisive tab (o j) T (V i) (B i) (Z i) ε) →
            Empty W.1 W.2 T (o j) (V i) (x i) (C i) e tol)) →
    let μ := data f n
    let hbad := ScanPooled.cost κ τ (V i) + extra τ (V i)
    a * ScanTile.penalty d (-δ) A *
      (μ.real N - μ.real G - hbad - 2/(V i)^6) - μ.real F - hbad ≤ μ.real M := by
  filter_upwards [squeeze_lower hL hx hs hC hb hv ha hconst η,
    (ScanCellScale.trim_top hL).eventually (eventually_ge_atTop 1)] with i hi htrim
    n f D y h τ σ κ c s T d δ A ε e tol ht hd hw he ht' ι hι o ho hdis
    M N F G hM hN hF hG hdata
  let m := a * ScanTile.penalty d (-δ) A
  have hm : 0 ≤ m := by unfold m ScanTile.penalty; positivity
  have hext := extra_nonneg s
  have hp := lower_with s hM hN hF hG hm hext hext
  intro μ hbad
  unfold hbad
  simp only [← sub_sub]
  apply hp
  intro I P k
  have := s.dens.prob
  have := k.expmt.prob
  obtain ⟨tab,⟨param⟩,h₁,h₂⟩ := hdata I P k
  obtain ⟨g,hg,hg'⟩ := exceptional k htrim G _ h₁
  obtain ⟨f',hf,hf'⟩ := exceptional k htrim F _ h₂
  let X := readout f y h τ I
  have hl := hi k.motion ht hd hw he ht' o ho hdis tab param
    (M := X ⁻¹' M) (N := X ⁻¹' N) (F := f') (G := g) (δ := δ) (A := A)
    (fun ω hω hn => hg ω hn hω) (fun j ω hj hω hn => hf ω hn hω j hj)
  refine le_trans ?_ hl
  rw [← mul_assoc]
  have h₃ := mul_le_mul_of_nonneg_left hg' hm
  change m * _ - _ - _ - _ ≤ m * _ - _
  linarith only [h₃,hf']

end Pool

section Apply
open ScanCellScale ScanPooled EventJoint EventPoint EventMeas ScanBlocks EventApply
variable {V x C : ℕ → ℝ} {a c₀ : ℝ}

theorem apply_lower (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c₀)) (ha : 0 ≤ a) (hconst : a < 1) (H η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
      {s : ScanPooled.Setup f F y h τ σ κ c (V i) n}
      {w α Z d e tol δ lo : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
      {ht : 0 < OuterGain.core (V i)},
      Covered s fit E w α (x i) Z H d e tol δ lo (C i) ht →
      0 < w → 0 < ScanMargin.margin (V i) → 4*ScanMargin.margin (V i) ≤ OuterGain.core (V i) →
      tol+3*e ≤ η → Observable fit (data f n) → MeasurableSet E →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
    let μ := data f n
    let cut := h/(V i)^6
    let fail := failure fit cut y h (Ioo 0 τ) w δ α (ScanBlocks.threshold (V i) (x i) 0)
    let bad := μ.real E + charge κ τ (V i)
    a * EventApply.shift (V i) *
      (μ.real (cuts fit cut y h (interior (V i) o)) - bad - 2/(V i)^6) - μ.real fail - bad ≤
      μ.real (marks fit cut y h (Ioo 0 τ)) := by
  obtain ⟨htop,hsmall⟩ := scales hL H
  filter_upwards [pool_lower hL hx hs hC htop hsmall ha hconst η]
    with i hi n f F y h τ σ κ c s w α Z d e tol δ lo fit E ht cover hw hb hr he obs hE ι hι o pack
  have := s.dens.prob
  intro μ cut fail bad
  have hfail : NullMeasurableSet fail μ := failure_null obs cut y h measurableSet_Ioo hw δ α
    (ScanBlocks.threshold (V i) (x i) 0)
  have hprob := hi s ht hb hr (sq_nonneg (log (V i))) he (fun j => start (V i) (o j))
    (fun j => add_nonneg (pack.left j) hb.le) (pack.cores hb)
    (marks_null obs cut y h (measurableSet_Ioo (a := (0:ℝ)) (b := τ)))
    (cuts_null obs cut y h (measurable (V i) o))
    (hfail.union hE.nullMeasurableSet) hE.nullMeasurableSet
    (δ := ScanMargin.delta (V i)) (A := EventRamp.bound (V i))
  have h' := hprob (by
    intro I P k
    obtain ⟨tab,hpar,hok⟩ := cover I P k
    refine ⟨tab,hpar,?_,?_⟩
    · filter_upwards [hok] with ω hω hX hm hex hcut
      obtain ⟨t,hmem,hc⟩ := hcut
      obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
      exact ⟨j,(hω hX hm hex).inverse _ (pack.left j) (pack.right j) t hj hc⟩
    filter_upwards [hok] with ω hω hX hm hex hmark W j hdec
    refine ((hω (fun h => hX (.inr h)) hm hex).forced _ (pack.left j)
      (pack.right j) ?_ hdec).resolve_left hmark
    intro t ht l u r hc
    exact Classical.byContradiction fun hn => hX (.inl ⟨t,ht,l,u,r,hc,hn⟩))
  refine le_trans ?_ h'
  unfold bad charge EventApply.shift
  rw [← sub_sub (μ.real (cuts fit cut y h (interior (V i) o))) (μ.real E)]
  linarith only [measureReal_union_le (μ := μ) fail E]

end Apply

end OracleCount.PriceSides
