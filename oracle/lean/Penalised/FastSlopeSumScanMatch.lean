module
public import Penalised.FastSlopeSumScanSite
public import Penalised.FastSlopeSumScanCountPair
public import Penalised.FastSlopeSumScanPoolRate
public import Penalised.FastSlopeSumScanWitnessMatch
public import Penalised.FastSlopeSumScanPoolUpper
import Mathlib.Tactic

/-! Squeeze the two accurate fits with a single radius and shifted scan level. See oracle/notes/response-profile.md, Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanMatch
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumCapMean SlopeSumSelector
  GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled ScanWinShift
  SlopeSumOuterJoint SlopeSumScanPool PressureIntegral
  SlopeSumScanCover EventCoeff ScanBlocks SlopeSumScanWindow SlopeSumRunCore SlopeSumActive
open scoped Classical

variable {n k : ℕ} {f F : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J η ε H b r τ σ κ c₀ y x p h w L q z β m : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)} {E G : Set (Fin n → ℝ)}
  {fit : (Fin n → ℝ) → Bins} {a₀ hi C B d θ a e tol u Δ ε' x' : ℝ}
  {s : ScanPooled.Setup f F y h τ σ κ c₀ L n}

variable {D₀ : ℝ × ℝ} {s₀ U₀ T₀ M₀ t₀ B₀ C₀ ζ ρ : ℝ}

theorem geometry (hfit : Pick (ScanPooled.data f n) f α γ w h L K p v q x (1/L) fit)
    (hE : MeasurableSet E)
    (hgeom : ∀ X ∈ E, SlopeSumRunEvent.Geometry f X α γ w h L K x δ R M₀ c)
    (hsp : ∀ X ∈ E, Spaced f X α γ w h L K p x c (η/2))
    (hvar : ∀ z ∈ Icc x (x+tileWidth h L),
      |PressureIntegral.radius f z - PressureIntegral.radius f x| < η/2)
    (hL : 1 ≤ L) (hp : p ∈ Icc L (2*L)) (hv : |v| ≤ 1) (hq : q ∈ Icc 0 (c*log L)) :
    (∀ᵐ X ∂(ScanPooled.data f n).restrict E,
      SlopeSumRunScale.Separated f X (fit X) h L p δ R M₀) ∧
    ∀ᵐ X ∂(ScanPooled.data f n).restrict E,
      ∀ e ∈ fit X, h/L^6 < e.2-e.1 →
        |(e.2-e.1)/h - PressureIntegral.radius f x| < η := by
  have hΔ := one_div_le_one_div_of_le zero_lt_one hL
  rw [div_one] at hΔ
  have htrial := (SlopeSumSandwich.relax hfit hΔ).near
  constructor
  · filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae htrial] with X hX ht
    exact (hgeom X hX).2 _ hp _ hq _ hv _ ht
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae htrial] with X hX ht e he hl
  obtain ⟨h₁,h₂,h₃⟩ := ht.feasible.1.proper _ he
  have h₄ := hvar e.1 ⟨h₁,h₂.le.trans h₃⟩
  have h₅ := hsp X hX _ hq _ hv _ ht e he hl
  exact (abs_sub_le _ (PressureIntegral.radius f e.1) _).trans_lt (by linarith only [h₄,h₅])

theorem tiny (hL : Tendsto V atTop atTop) (hb : 0 < b) :
    ∀ᶠ i in atTop, OuterGain.core (V i)+1/(V i)^6 ≤ b := by
  have hsmall := (EventGrid.duration_zero hL).add
    (((tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp hL).inv_tendsto_atTop)
  rw [zero_add] at hsmall
  filter_upwards [hsmall.eventually (gt_mem_nhds hb),ScanMargin.margin_positive hL]
    with i hi hm
  rw [one_div]
  unfold OuterGain.core
  exact le_trans (by linarith only [hm] :
    ScanCellScale.duration (V i)-2*ScanMargin.margin (V i)+((V i)^6)⁻¹ ≤
      ScanCellScale.duration (V i)+((V i)^6)⁻¹) hi.le


set_option maxHeartbeats 3200000 in
theorem matching
    (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hk : 0 ≤ K) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (H₀ : Retained f S α γ U N A W V K I T c δ R M₀ J)
    (O : Observed f S l U N A W V I)
    (B₀ : SlopeSumScanWindow.Range f S d M a₀ hi) (hs : S.Nonempty)
    (hδ : 0 < δ) (hv : |v| ≤ 1)
    (hwin : Available f S α γ l U N A W V Z K c δ R d M I) :
    ∀ q > (0:ℝ), ∀ η > (0:ℝ), ∃ d ∈ Ioo 0 q, ∃ M ≥ (0:ℝ),
    ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → live α U (V i) (Z i) q c →
    ∃ F G, Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v (q-d) x (1/V i) F ∧
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) 0 (q+d) x (1/V i) G ∧
      V i*(inner f (I i x) x (W i) (V i) M F - inner f (I i x) x (W i) (V i) M G) ≤
        η*PressurePair.width γ f S Z V i := by
  intro q hq ε hε
  have := hf.prob
  have hd := B₀.small
  have hM := B₀.large
  have hl := P.pos
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hu := hl.trans_le hm.ordered
  have hA := MarkedRisk.positive hf P hs γ
  obtain ⟨η,hη,hκ,hmatch⟩ := SlopeSumScanWitnessMatch.uniform reg.level ho hA hd hM hε
  obtain ⟨ζ,hζ,hsharp⟩ := SlopeSumScanPoolRate.sharp reg.level M hη.1
  have hζ₀ := hζ.1
  let τ := min 1 (min δ (d/5))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hτ : τ ≤ 1 := min_le_left ..
  have htd : 10*τ ≤ 2*d := by
    linarith only [show τ ≤ d/5 from (min_le_right ..).trans (min_le_right ..)]
  let η' := min τ ζ
  have hη' : 0 < η' := lt_min ht hζ₀
  have hηd : 10*η' ≤ 2*d := by linarith only [htd,show η' ≤ τ from min_le_left ..]
  obtain ⟨r,hr,m,hₘ,tol,_,e,he,hsl,hfine⟩ := SlopeSumScanWitnessLevel.fine reg hf P ha
    (by positivity : 0 < c*U^α) hq hζ₀
  obtain ⟨C,hC,hwindows⟩ := hwin τ ⟨ht,hτ⟩ htd η' hη' hηd e he tol ζ hsl
  obtain ⟨D',hD',b',_,hobs⟩ := O
  obtain ⟨b,hb,_,hmoves⟩ := SlopeSumOuterTilt.interior reg hf P hg hδ hD'.le R hₘ
  have hbuf : R ≤ buffer R M := by unfold buffer; linarith
  have hbuf' := hR.trans_le hbuf
  have htrim := add_pos hbuf' ht
  have hscalar := hmatch τ ht δ hδ _ htrim.le T hT.le C hC.le
  have hvar := (eventually_all_finset S).mpr fun D₀ hd₀ =>
    SlopeSumOuterReady.vary reg P hd₀ (lt_min (half_pos hη.1) hζ₀)
  refine ⟨r,hr,_,htrim.le,?_⟩
  filter_upwards [hscalar,hvar,hfine,hobs,hmoves,hwindows,hsharp,H₀.full,H₀.shape,
      H₀.spacing Z hp ho _ (half_pos hη.1),SlopeSumKeep.sites reg hf P ha hg hp hv,
      SlopeSumKeep.prices reg.level hp ho,reg.level.eventually (eventually_ge_atTop 1),
      ScanMargin.margin_positive reg.level,tiny reg.level hb,
      ShapeAnchor.tiny reg.level reg.pos (half_pos hδ)]
    with i htest hvary hq' hobs' hmove hw hpair hfull hgeom hspace hsites hp' hL hmargin
      htiny hcut x hx _
  obtain ⟨k,site,site₀⟩ := hsites _ hx
  have hh := site.safe.small.1
  have hpos := zero_lt_one.trans_le hL
  have hxi : x ∈ Icc x (x+tileWidth (W i) (V i)) :=
    ⟨le_rfl,le_add_of_nonneg_right (by unfold tileWidth; positivity)⟩
  obtain ⟨D₀,hd₀,hx₁,hx₂⟩ := hx
  have hx : Interior S (W i) (V i) x := ⟨D₀,hd₀,hx₁,hx₂⟩
  have hbase := hq' x hx
  have hqr : q-r ≤ q+r := by linarith only [hr.1]
  have hr₁ := left_mem_Icc.mpr hqr
  have hr₂ := right_mem_Icc.mpr hqr
  have hgeom' := fun X (hX : X ∈ I i x) => (hgeom x hx X hX).1
  have hsp := hspace x hx
  have hdiff := hvary D₀ hd₀ x hx₁ hx₂ x hxi
  have hsmall := fun y hy => (lt_min_iff.mp (hdiff y hy)).1
  obtain ⟨hE,hE'⟩ := hfull _ hx
  obtain ⟨F,hF⟩ := SlopeSumSandwich.fine (μ := ScanPooled.data f (N i)) site hk (q-r)
  obtain ⟨G,hG⟩ := SlopeSumSandwich.fine (μ := ScanPooled.data f (N i)) site₀ hk (q+r)
  refine ⟨F,G,hF,hG,?_⟩
  obtain ⟨h₁,w₁⟩ := geometry hF hE hgeom' hsp hsmall hL hp' hv (hbase _ hxi _ hr₁).1
  obtain ⟨h₂,w₂⟩ := geometry hG hE hgeom' hsp hsmall hL hp' (by norm_num) (hbase _ hxi _ hr₂).1
  let z := LocateProbe.offset Z V i
  let u := z + q/(ext f x)^α
  have hxD : x ∈ Ioo D₀.1 D₀.2 := ⟨hx₁,hxi.2.trans_lt hx₂⟩
  have hρ := (B₀.bounds _ hd₀ x hxD).1
  have hρκ := hκ.trans (SlopeSumScanWitnessMatch.kappa_mono hρ.1)
  have hρη := hη.2.trans_le (by linarith only [hρ.1,hd] : d ≤ PressureIntegral.radius f x)
  have hmE : (ScanPooled.data f (N i)).real (I i x) ∈ Icc (1-T/(V i)^9) 1 := by
    rw [probReal_compl_eq_one_sub hE] at hE'
    exact ⟨by linarith only [hE'],measureReal_le_one⟩
  have hu' : z ≤ u := le_add_of_nonneg_right
    (div_nonneg hq.le (rpow_pos_of_pos (P.pos.trans_le
      (P.lower x ⟨site.left,hxi.2.trans site.right⟩)) α).le)
  have hcut' := hcut.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) hh)
  have hlocal := SlopeSumScanCountSharp.pair (z := u) (M := buffer R M+τ)
    site site₀ hF hG h₁ h₂ hcut' ht ht' hbuf'.le hbuf le_rfl hmargin hη.1 hρη hρκ w₁ w₂ hC.le
  refine (and_imp.mpr (htest _ hρ u hu' _ hmE _ _)) (hlocal ?_)
  intro y hy hy'
  have hxy := (le_add_of_nonneg_right (mul_pos hbuf' hh).le).trans hy
  have hyx : y ≤ x+tileWidth (W i) (V i) := by linarith only [hy',mul_pos hh ht,mul_pos hbuf' hh]
  have hyi : y ∈ Icc x (x+tileWidth (W i) (V i)) := ⟨hxy,hyx⟩
  have hrY := (B₀.bounds _ hd₀ y ⟨hx₁.trans_le hxy,hyx.trans_lt hx₂⟩).1
  have hΔ := one_div_le_one_div_of_le zero_lt_one hL
  rw [div_one] at hΔ
  have hw' := hw x hx y hy hy'
  have hchoice (θ) (hθ : |θ| ≤ 1) (q') (hq'' : q' ∈ Icc (q-r) (q+r))
      (fit) (hfit : Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) θ q' x (1/V i) fit) := by
    obtain ⟨hbound,hslack,hz⟩ := hbase y hyi q' hq''
    obtain ⟨hband,hle⟩ := hz z (e/2) le_rfl
    have hm' := hw' θ hθ q' hbound _ hΔ _ hfit
      (.inr ⟨b,m,htiny,hslack,fun X hX => hmove x hx X b' (hobs' x hx X hX)⟩)
      u hband (by unfold u; linarith only [hle])
    exact hpair (η := η') (γ := ζ) (ρ := PressureIntegral.radius f y) (z := u) (z₀ := u)
      ⟨hη'.le,min_le_right ..⟩ ⟨hζ₀.le,le_rfl⟩ ⟨hηd.trans hrY.1,hrY.2⟩
      (lt_min_iff.mp (hdiff y hyi)).2.le (by simpa using hζ₀.le) hρκ hC.le hm'
  exact ⟨(hchoice v hv _ hr₁ F hF).1,(hchoice 0 (by norm_num) _ hr₂ G hG).2⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanMatch
