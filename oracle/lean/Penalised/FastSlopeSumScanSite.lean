module
public import Penalised.FastSlopeSumScanWindow
import Mathlib.Tactic

/-! Apply both shifts at every smooth window with a fixed positive buffer. See oracle/notes/rare-exterior.md, Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanSite
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumCapMean SlopeSumSelector
  GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled ScanWinShift
  SlopeSumOuterJoint SlopeSumScanPool PressureIntegral
  SlopeSumScanCover EventCoeff ScanBlocks SlopeSumScanWindow
open scoped Classical

variable {n k : ℕ} {f F : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J η ε H b r τ σ κ c₀ y x p h w L q z β m : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)} {E G : Set (Fin n → ℝ)}
  {fit : (Fin n → ℝ) → Bins} {a₀ hi C B d θ a e tol u Δ ε' x' : ℝ}
  {s : ScanPooled.Setup f F y h τ σ κ c₀ L n}

variable {D₀ : ℝ × ℝ} {s₀ U₀ T₀ M₀ t₀ B₀ C₀ ζ ρ : ℝ}
theorem piece
    (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hk : 0 ≤ K) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (H₀ : Retained f S α γ U N A W V K I T c δ R M₀ J)
    (O : Observed f S l U N A W V I)
    (B₀ : Range f S d M a₀ hi) (ht : τ ∈ Ioc (0:ℝ) 1) (ht' : 10*τ ≤ 2*d)
    (hη : 0 < η) (hη' : 10*η ≤ 2*d) (he : 0 < e) (htol : tol+3*e < ζ)
    (hD : D₀ ∈ S) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, D₀.1 < x → x+tileWidth (W i) (V i) < D₀.2 →
      ∀ y, x+buffer R M*W i ≤ y → y+W i*τ+buffer R M*W i ≤ x+tileWidth (W i) (V i) →
        Window f (I i x) α γ (A i) (W i) (V i) K (Z i) x y l (c*U^α) δ R τ
          (LocateProbe.offset Z V i) η ζ e tol C := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨F,s₀,T₀,m,β,_,_,hm',hβ,Q⟩ := P.slope _ hD
  have hd := B₀.small
  have hM := B₀.large
  have ht₀ := ht.1
  have hM' : 0 < 3*M := by positivity
  obtain ⟨H,hH,hanch⟩ := SlopeSumScanWitnessAnchor.uniform reg hf P hD hM' hd O
  obtain ⟨B,hB,κ,c₀,J₀,hκ,hc₀,hJ,err,herr,_,hjoined⟩ := SlopeSumOuterJoint.uniform reg hf P
    ha hg hk hc hR hp ho H₀ O hβ hm' ht₀ hd hM'.le
  let H' := max H (OuterNoise.height τ l U 0 (3*M) 0 1)
  have hH' : 0 < H' := hH.trans_le (le_max_left ..)
  let C := max J (max (2*(3*M)) (4*(H'+1)))
  have hc' : 4*(H'+1) ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hC : 0 < C := (by positivity : 0 < 4*(H'+1)).trans_le hc'
  obtain ⟨k,hsafe⟩ := SlopeSumSample.safe reg hf P ha hg
  have hu := P.pos.trans_le hm.ordered
  have hat := SlopeSumScanPoolSharp.uniform reg.level ho (LocateProbe.shift reg.level hp)
    hη M H' ζ (c*U^α/l^α)
  have hr := OuterGain.eventually_ready reg.level B₀.lower hd hi C B (2*H')
  refine ⟨_,SlopeSumScanPoolKeep.constant_pos hκ ht₀ hT.le (zero_le_one.trans hJ),?_⟩
  filter_upwards [hjoined η hη,hanch,hat,hr,H₀.full,H₀.shape,
    herr.eventually (gt_mem_nhds (half_pos he)),reg.width_eq,
    (OuterGain.variation_zero reg.level hi C d).eventually (gt_mem_nhds he),
    hsafe,SlopeSumBounds.bounded reg P ha hg,SlopeSumCriterion.near reg.level hp,
    SlopeSumKeep.prices reg.level hp ho,ShapeSpacing.widths reg 1 hd]
      with i hjoint han hat' hrd hfull hgeom herr' hw hvar hsafe' hbnd hz hp' hd'
        x hx hx' y hy hy' θ hθ q hq Δ hΔ fit hfit hslack u hu' hoff
  have site := site_at hsafe'.1 hsafe'.2.1 hsafe'.2.2 P hbnd hD hx hx' hz hθ
  have hh := site.safe.small.1
  have hy₁ : x ≤ y-3*M*W i := by unfold buffer at hy;linarith only [hy,mul_pos hR hh]
  have hy₂ : y+W i*τ+3*M*W i ≤ x+tileWidth (W i) (V i) := by
    unfold buffer at hy';linarith only [hy',mul_pos hR hh]
  obtain ⟨_,_,σ,sm⟩ := Q.localize P.pos hβ hh ht₀ ht.2 hx hx' hy₁ hy₂ hM
  have hy₃ : x ≤ y-3*(R*W i) := by unfold buffer at hy;linarith only [hy,mul_pos hM hh]
  have hy₄ : y+W i*τ+3*(R*W i) ≤ x+tileWidth (W i) (V i) := by
    unfold buffer at hy';linarith only [hy',mul_pos hM hh]
  have hyD : y ∈ Ioo D₀.1 D₀.2 := by
    constructor <;> linarith only [hx,hx',hy₃,hy₄,mul_pos hR hh,mul_pos hh ht₀]
  have hxD : Interior S (W i) (V i) x := ⟨D₀,hD,hx,hx'⟩
  obtain ⟨hρ,ha',heq⟩ := B₀.bounds D₀ hD y hyD
  rw [(Q.deriv y hyD).deriv] at ha' heq
  have hd₁ : d ≤ PressureIntegral.radius f y/2 := by linarith only [hρ.1]
  have hR' := mul_le_mul_of_nonneg_left hρ.2 (by norm_num : (0:ℝ) ≤ 3)
  obtain ⟨s,G,hG,hG',hsel⟩ := hjoint x hxD y σ F sm hy₃ hy₄
    (hη'.trans hρ.1) (ht'.trans hρ.1) hd₁ hR'
  have rd := hrd.2
  have hv := (OuterGain.variation_pos rd.level hC hd hi).le
  have hwidth : A i ≤ d*W i := by
    have h := hd'.1
    norm_num at h
    linarith only [h,mul_pos hd hh]
  have hcut : W i/(V i)^6 < d*W i := by
    have h := hd'.2
    norm_num at h
    linarith only [h,mul_pos hd hh]
  have heq' : Z i = ScanBlocks.threshold (V i) (LocateProbe.offset Z V i) 0 := by
    unfold ScanBlocks.threshold LocateProbe.offset LossProbe.center
    ring
  have cov := SlopeSumScanCover.covered (x' := u) (hsel θ hθ q hq) heq' site hfit hΔ hk hp' hq
    (Q.lower _ (Ioo_subset_Icc_self hyD)) P.pos hm.slopes rfl B₀.lower ha'.1 ha'.2 hd hd₁ hR'
    hw hwidth hcut hH'.le (le_max_right ..) hc' ((le_max_left ..).trans (le_max_right ..))
    (le_max_left ..) rd ⟨hv,hvar.le⟩ (by linarith only [herr',hoff] :
      err i + |LocateProbe.offset Z V i+q/(ext f y)^α-u| ≤ e) hslack (hgeom x hxD)
    (by
      intro X hX
      have h := han x hx hx' y hy₁ (by linarith only [hy₂,mul_pos hh ht₀]) X hX σ sm.sign
      rw [(Q.deriv y hyD).deriv] at h
      exact fun t ht ht' => (h sm.orient t ht ht').trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (sqrt_nonneg _)))
  have hmin : 0 ≤ kappa (PressureIntegral.radius f y) - 6*cStar*η := by
    rw [kappa_eq]
    linarith only [mul_le_mul_of_nonneg_left (hη'.trans hρ.1) star_pos.le,mul_pos star_pos hη]
  have hmax : 0 ≤ kappa (PressureIntegral.radius f y) + 6*cStar*η := by
    linarith only [hmin,mul_pos star_pos hη]
  exact SlopeSumScanPoolKeep.kept (hat' u hu' _ ⟨hη'.trans hρ.1,hρ.2⟩ _ (B₀.lower.trans_le ha'.1) heq) hmin hmax ht₀ rd.level.le (hfull _ hxD).1
    (hfull _ hxD).2 hG hG' cov hd rd.margin rd.room.le (rd.win hv le_rfl) htol hfit.obs


theorem widen {μ : Measure (Fin n → ℝ)} (hL : 0 < L) (hC : C ≤ C₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : SlopeSumScanPoolSharp.Bounds μ fit y h τ L z ζ a b C (EventGrid.origin τ L)) :
    SlopeSumScanPoolSharp.Bounds μ fit y h τ L z ζ a b C₀ (EventGrid.origin τ L) := by
  have hs : 0 < EventApply.shift L := exp_pos _
  have hp : 0 < ScanBlocks.rare (z-ζ) := exp_pos _
  have hp' : 0 < ScanBlocks.rare (z+ζ) := exp_pos _
  dsimp only [SlopeSumScanPoolSharp.Bounds] at H ⊢
  constructor
  · refine H.1.trans ?_
    gcongr
  refine le_trans ?_ H.2
  gcongr

theorem uniform
    (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hk : 0 ≤ K) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (H₀ : Retained f S α γ U N A W V K I T c δ R M₀ J)
    (O : Observed f S l U N A W V I)
    (B₀ : Range f S d M a₀ hi) (hs : S.Nonempty) :
    Available f S α γ l U N A W V Z K c δ R d M I := by
  intro τ ht ht' η hη hη' e he tol ζ htol
  choose! C hC hpiece using fun D₀ hD => piece reg hf P ha hg hk hc hR hT hp ho
    H₀ O B₀ ht ht' hη hη' he htol (D₀ := D₀) hD
  obtain ⟨d₀,hd₀,hmax⟩ := S.exists_max_image C hs
  refine ⟨C d₀,hC d₀ hd₀,?_⟩
  filter_upwards [(eventually_all_finset S).mpr hpiece,reg.pos,
    reg.level.eventually (eventually_gt_atTop 0)]
    with i hi hh hL x hx y hy hy' θ hθ q hq Δ hΔ fit hfit hslack u hu hoff
  obtain ⟨D₀,hD,hx₁,hx₂⟩ := hx
  have hb : 0 < buffer R M := by have := B₀.large;unfold buffer;positivity
  have hyD : y ∈ Ioo D₀.1 D₀.2 := by
    constructor <;> linarith only [hx₁,hx₂,hy,hy',mul_pos hb hh,mul_pos hh ht.1]
  have hr := hη'.trans (B₀.bounds _ hD y hyD).1.1
  have hmin : 0 ≤ kappa (PressureIntegral.radius f y) - 6*cStar*η := by
    rw [kappa_eq]
    linarith only [mul_le_mul_of_nonneg_left hr star_pos.le,mul_pos star_pos hη]
  exact widen hL (hmax _ hD) hmin (by linarith only [hmin,mul_pos star_pos hη])
    (hi D₀ hD x hx₁ hx₂ y hy hy' θ hθ q hq Δ hΔ fit hfit hslack u hu hoff)

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanSite
