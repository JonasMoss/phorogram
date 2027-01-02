module
public import Penalised.FastSlopeSumMissed
import Mathlib.Tactic

/-! Expected local support for the realised loss at the original fit, with no negative-tilt maximiser. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSupport
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal SlopeSumMask AttainedFamily PressureIntegral SlopeSumPressure SlopeSumMissed LocateBudget
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

variable {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

theorem estimate (R : Safe n k f α γ w h L) (hP : Conditions f D S l U)
    (hf : H1Density f) (ht : Tiling G S (tileWidth h L)) (hx : 6*w ≤ tileWidth h L)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1)
    (Rv : SlopeSumOptimum.Ready n k G f α γ w h L p v)
    (R₀ : SlopeSumOptimum.Ready n k G f α γ w h L p 0)
    (hb : PressureValue.Bounded n α γ f w h L p 0)
    {J : (Fin n → ℝ) → ℝ} (hJ : Integrable J (ScanPooled.data f n))
    (hi : ∀ᵐ Y ∂ScanPooled.data f n, Allows n Y α w h L (J Y))
    (ho : EventMeas.Observable fit (ScanPooled.data f n))
    (hfit : ∀ᵐ Y ∂ScanPooled.data f n, NearMax w 1 (criterion α p Y) (fit Y))
    (hc : Integrable (fun Y => PressureValue.charge γ f h L Y (fit Y)) (ScanPooled.data f n)) :
    -v * MarkedSplit.long γ f fit h L ≤
      change G f n α γ w h L p v + ((∫ Y, J Y ∂ScanPooled.data f n)+h) +
        max (-v) 0 * residue G γ f h L fit := by
  have := hf.prob
  have i₀ := SlopeSumLocal.integrable (ν := ScanPooled.data f n) R₀
  have iᵥ := SlopeSumLocal.integrable (ν := ScanPooled.data f n) Rv
  have im := SlopeSumMissed.integrable R ho (hfit.mono fun _ hy => hy.valid) hc G
  have ij := hJ.add (integrable_const h)
  have hh := integral_mono_ae (hc.const_mul (-v))
    (((iᵥ.sub i₀).add ij).add (im.const_mul (max (-v) 0)))
    ((hi.and hfit).mono fun Y hy => SlopeSumMask.support R hP ht hx hp hv Rv R₀ hb hy.1 hy.2)
  rw [integral_add' ((iᵥ.sub i₀).add ij) (im.const_mul (max (-v) 0)),integral_add' (iᵥ.sub i₀) ij,
    integral_sub' iᵥ i₀,integral_add' hJ (integrable_const h),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul] at hh
  unfold PressureValue.charge at hh
  rw [integral_const_mul] at hh
  exact hh

theorem signed {F : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (r : Row N V W A Z f α F) (hf : H1Density f) (P : Conditions f D S l U)
    (hg : 0 ≤ γ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v, |v| ≤ 1 → ∀ G, Tiling G S (tileWidth (W i) (V i)) →
      V i * (-v * MarkedSplit.long γ f (F i) (W i) (V i) -
        change G f (N i) α γ (A i) (W i) (V i) (Z i) v -
        max (-v) 0 * residue G γ f (W i) (V i) (F i)) ≤ ε := by
  obtain ⟨k,hk⟩ := SlopeSumSample.safe r.reg hf P r.power hg
  have hsmall : Tendsto (fun i => W i*V i) atTop (𝓝 0) := by
    simpa only [rpow_one] using r.reg.h_pow zero_lt_one 1
  filter_upwards [hk,SlopeSumBounds.bounded r.reg P r.power hg,
    PressureValue.bounds r.reg hf P r.power hg,
    SlopeSumInsertion.expected r.reg hf P r.power (half_pos he),r.obs,r.near,
    LocateExpected.integrable r hf P hg,SlopeSumCriterion.near r.reg.level r.price,
    hsmall.eventually (gt_mem_nhds (half_pos he))]
    with i hi hB hb hj ho hn ht hp hw' v hv G hG
  obtain ⟨R,hw,hc⟩ := hi
  obtain ⟨J,hJ,_,hm,hall⟩ := hj
  have h₀ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) (Z i) 0 :=
    fun _ hy => site R hw hc P hB hG hp (by norm_num) hy
  have hᵥ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) (Z i) v :=
    fun _ hy => site R hw hc P hB hG hp hv hy
  have h := estimate R P hf hG (widths R hw).2 hp hv hᵥ h₀ (hb (Z i) 0) hJ hall ho hn
    ((ht _).const_mul _)
  linarith only [hm,hw',mul_le_mul_of_nonneg_left h (by linarith [R.level] : 0 ≤ V i)]

end OracleCount.Penalised.Extreme.Fast.SlopeSumSupport
