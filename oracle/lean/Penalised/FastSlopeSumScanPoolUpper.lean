module
public import Penalised.FastSlopeSumScanPoolCoarse
public import Penalised.FastSlopeSumScanWindow
public import Penalised.FastSlopeSumScanCount
import Mathlib.Tactic

/-! Upper count test for every one-unit fit at every live surcharge.
See oracle/notes/response-profile.md, Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolUpper
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumCapMean SlopeSumSelector SlopeSumActive SlopeSumRunCore
  SlopeSumScanWindow SlopeSumScanPoolCoarse

variable {f : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J M₀ d a₀ hi τ L p b q B : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}

private theorem simplify (hL : 1 ≤ L) (hτ : 0 < τ) (hB : 0 < B) :
    2/τ*(B*exp (-b*q)*p/L+B/L^6) ≤
      (2/τ*B)*exp (-b*q)*p/L+(2/τ*B)/L^3 := by
  have hp := zero_lt_one.trans_le hL
  have h₁ : B/L^6 ≤ B/L^3 :=
    div_le_div_of_nonneg_left hB.le (by positivity) (pow_le_pow_right₀ hL (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁)
    (by positivity : 0 ≤ 2/τ)).trans_eq ?_
  ring


/-- The level is shifted by q/f(y)^α in each scan window. The lower
density bound controls the cost of using the one-unit tolerance and the
upper density bound controls the exponential decay. -/
theorem upper (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hk : 0 ≤ K) (hR : 0 < R) (hδ : 0 < δ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1)
    (H₀ : Retained f S α γ U N A W V K I T c δ R M₀ J)
    (B₀ : SlopeSumScanWindow.Range f S d M a₀ hi)
    (hwin : Available f S α γ l U N A W V Z K c δ R d M I) :
    ∃ m ≥ (0:ℝ), ∃ B > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x, Interior S (W i) (V i) x → ∀ q ∈ Icc 0 (V i),
      live α U (V i) (Z i) q c → ∀ F,
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v q x 1 F →
      inner f (I i x) x (W i) (V i) m F ≤
        B*exp (-b*q)*PressurePair.width γ f S Z V i/V i + B/(V i)^3 := by
  have := hf.prob
  have hl := P.pos
  have hU := hl.trans_le ((P.lower 0 ⟨le_rfl,zero_le_one⟩).trans (P.upper 0 ⟨le_rfl,zero_le_one⟩))
  have hd := B₀.small
  have hM := B₀.large
  let τ := min 1 (min δ (d/5))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hτ : τ ≤ 1 := min_le_left ..
  have htd : 10*τ ≤ 2*d := by
    linarith only [show τ ≤ d/5 from (min_le_right ..).trans (min_le_right ..)]
  let tol := (1+4*K)/l^α
  let ζ := tol+4
  obtain ⟨C,hC,hsite⟩ := hwin τ ⟨ht,hτ⟩ htd τ ht htd 1 zero_lt_one tol ζ
    (by unfold ζ; linarith only)
  have hA := MarkedRisk.positive hf P hs γ
  let B := constant M C ζ (MarkedRisk.amplitude γ f S)
  have hB : 0 < B := constant_pos hM.le hC.le hA ζ
  have hbuf : R ≤ buffer R M := by unfold buffer; linarith only [hR,hM]
  have hbuf' := hR.trans_le hbuf
  refine ⟨buffer R M+τ,by positivity,2/τ*B,by positivity,1/(2*U^α),by positivity,?_⟩
  filter_upwards [hsite,H₀.full,H₀.shape,SlopeSumKeep.sites reg hf P ha hg hp hv,
    SlopeSumKeep.prices reg.level hp ho,reg.level.eventually (eventually_ge_atTop 1),
    SlopeSumScanCount.room reg.level ht,shift_half reg.level,
    ShapeAnchor.tiny reg.level reg.pos (half_pos hδ)] with
    i hsite' hfull hshape hsites hp' hL hroom hshift htiny x hx q hq hactive F hF
  obtain ⟨_,H,_⟩ := hsites x hx
  have hh := H.safe.small.1
  have hq' : q ∈ Icc 0 (c*U^α*log (V i)) :=
    ⟨hq.1,(SlopeSumActive.range hU hp'.1 hq.1 hactive).2.le⟩
  have hsep : ∀ᵐ Y ∂(ScanPooled.data f (N i)).restrict (I i x),
      SlopeSumRunScale.Separated f Y (F Y) (W i) (V i) (Z i) δ R M₀ := by
    filter_upwards [ae_restrict_mem (hfull x hx).1,ae_restrict_of_ae hF.near] with Y hY htrial
    exact (hshape x hx Y hY).1.2 _ hp' q hq' v hv _ htrial
  have hcut : W i/(V i)^6 < δ*W i :=
    htiny.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) hh)
  have hwidth := zero_lt_one.trans_le (SlopeSumTest.width hf P hs γ Z V i)
  have hpos := zero_lt_one.trans_le hL
  refine le_trans ?_ (simplify hL ht hB)
  refine SlopeSumScanCount.grid H hF hsep hcut ht ht' hbuf'.le hbuf hroom.1 hroom.2
    (by positivity) ?_

  intro y hy hy'
  have hy₁ : x ≤ y := (le_add_of_nonneg_right (mul_pos hbuf' hh).le).trans hy
  have hy₂ : y ≤ x+tileWidth (W i) (V i) := by
    linarith only [hy',mul_pos hh ht,mul_pos hbuf' hh]
  have hy₃ : y ∈ Icc (0:ℝ) 1 := ⟨H.left.trans hy₁,hy₂.trans H.right⟩
  have hlo := P.lower y hy₃
  have hz := SlopeSumScanWitnessLevel.band ha hl hlo hq' (LocateProbe.offset Z V i)
  have hslack : (1+4*K)/(ext f y)^α ≤ tol := div_le_div_of_nonneg_left
    (by positivity) (rpow_pos_of_pos hl α) (rpow_le_rpow hl.le hlo ha)
  have hb := hsite' x hx y hy hy' v hv q hq' 1 le_rfl F hF (Or.inl hslack) _ hz
    (by rw [sub_self,abs_zero]; norm_num)
  obtain ⟨D₀,hd₀,hx₁,hx₂⟩ := hx
  have hr := (B₀.bounds _ hd₀ y ⟨hx₁.trans_le hy₁,hy₂.trans_lt hx₂⟩).1
  exact coarse hA hL hshift hC.le ⟨ht.le,hτ⟩ ⟨htd.trans hr.1,hr.2⟩
    ha (hl.trans_le hlo) (P.upper y hy₃) hq.1 le_rfl hb

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolUpper
