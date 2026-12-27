module
public import Penalised.FastSlopeSumSelectorTilt
public import Penalised.FastSlopeSumTerminalValue
public import Penalised.FastSlopeSumCapMean
import Mathlib.Tactic

/-! At the terminal surcharge, the tilt increment has the same expectation as
the all-long increment up to an error of order tile width over L². See
oracle/notes/response-pressure.md, Terminal comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSelectorTilt
open MeasureTheory Filter Set ShapeReplace SlopeSumBounds SlopeSumFit SlopeSumMarked
  SlopeSumTrial SlopeSumOffer OuterCode
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ}
  {w α γ h L K p v q x δ : ℝ} {fit : (Fin n → ℝ) → Bins}
variable {D S : Bins} {u l U ε : ℝ} {N : ℕ → ℕ} {V W A : ℕ → ℝ}
open Real Topology ScanSampleRate MarkedPieces SlopeSumTerminal SlopeSumTerminalValue SlopeSumCapMean

theorem clean_gap (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hk : K ∈ Icc (0:ℝ) L) (Y : Fin n → ℝ) :
    |clean f α γ w h L K p v x Y - clean f α γ w h L K p 0 x Y| ≤
      tileWidth h L * L^7 := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]
    apply SlopeSumTerminalValue.below J
    intro D hD
    linarith only [(abs_le.mp (patch J hk 0 Y hD.1)).2,SlopeSumTerminalValue.above J₀ hk.1 Y hD]
  rw [sub_le_iff_le_add]
  apply SlopeSumTerminalValue.below J₀
  intro D hD
  linarith only [(abs_le.mp (patch J hk 0 Y hD.1)).1,SlopeSumTerminalValue.above J hk.1 Y hD]

def cleanMean (f : ℝ → ℝ) (n : ℕ) (α γ w h L K p v x : ℝ) :=
  ∫ Y, clean f α γ w h L K p v x Y ∂ScanPooled.data f n

theorem difference (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hf : H1Density f) (hk : K ∈ Icc (0:ℝ) L)
    {T : ℝ} {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (ht : (ScanPooled.data f n).real E ≤ T/L^9)
    (hc : ∀ Y ∉ E, Clear f Y α γ w h L x (x+tileWidth h L) K p q) :
    L * |(avg f n α γ w h L K p v q x - avg f n α γ w h L K p 0 q x) -
      (cleanMean f n α γ w h L K p v x - cleanMean f n α γ w h L K p 0 x)| ≤
      tileWidth h L * (2*T/L) := by
  have := hf.prob
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  let d := tileWidth h L * (2*L^7)
  have h₁ := SlopeSumOffer.integrable (ν := ScanPooled.data f n) J hk.1 q
  have h₂ := SlopeSumOffer.integrable (ν := ScanPooled.data f n) J₀ hk.1 q
  have h₃ := SlopeSumTerminalValue.integrable (ν := ScanPooled.data f n) J hk.1
  have h₄ := SlopeSumTerminalValue.integrable (ν := ScanPooled.data f n) J₀ hk.1
  have he := (integrable_const (μ := ScanPooled.data f n) d).indicator hE
  have hgap (Y) :
      |(value f α γ w h L K p v q x Y - value f α γ w h L K p 0 q x Y) -
        (clean f α γ w h L K p v x Y - clean f α γ w h L K p 0 x Y)| ≤
      E.indicator (fun _ => d) Y := by
    by_cases hy : Y ∈ E
    · rw [indicator_of_mem hy]
      exact (abs_sub ..).trans ((add_le_add (gap J J₀ hk q Y)
        (clean_gap J J₀ hk Y)).trans_eq (by unfold d; ring))
    rw [indicator_of_notMem hy,SlopeSumTerminalValue.equal J hk.1 (hc Y hy),
      SlopeSumTerminalValue.equal J₀ hk.1 (hc Y hy),sub_self,abs_zero]
  have hu := integral_mono ((h₁.sub h₂).sub (h₃.sub h₄)).abs he hgap
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul] at hu
  have hd : 0 ≤ d := by unfold d tileWidth; positivity
  have hs := abs_integral_le_integral_abs.trans (hu.trans
    (mul_le_mul_of_nonneg_right ht hd))
  rw [integral_sub' (h₁.sub h₂) (h₃.sub h₄),integral_sub' h₁ h₂,integral_sub' h₃ h₄] at hs
  refine (mul_le_mul_of_nonneg_left hs hl.le).trans_eq ?_
  unfold d
  field_simp

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hK : 0 ≤ K) :
    ∃ T > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S, ∀ x, e.1 < x →
      x+tileWidth (W i) (V i) < e.2 → ∀ p ∈ Icc (V i) (2*V i),
      ∀ v, |v| ≤ 1 → V i *
        |(avg f (N i) α γ (A i) (W i) (V i) K p v (V i) x -
          avg f (N i) α γ (A i) (W i) (V i) K p 0 (V i) x) -
         (cleanMean f (N i) α γ (A i) (W i) (V i) K p v x -
          cleanMean f (N i) α γ (A i) (W i) (V i) K p 0 x)| ≤
        tileWidth (W i) (V i) * (2*T/(V i)) := by
  obtain ⟨c,_,T,hT,hu⟩ := SlopeSumTerminal.uniform reg hf P hs ha hg hK 9
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  rw [mul_zero] at ht
  refine ⟨T,hT,?_⟩
  filter_upwards [h₀,hu,SlopeSumBounds.bounded reg P ha hg,
    reg.level.eventually (eventually_ge_atTop K),ht.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hj hB hk ht e he x hx hy p hp v hv
  obtain ⟨E,hE,hE',hc⟩ := hj e he x hx.le hy.le
  have hl : 0 < V i := by linarith [hi.1.level]
  change c*(log (V i)/V i) < 1 at ht
  rw [← mul_div_assoc,div_lt_iff₀ hl,one_mul] at ht
  have hp' : p ∈ Icc (V i/2) (2*V i) := ⟨by linarith [hp.1],hp.2⟩
  exact difference (site_at hi.1 hi.2.1 hi.2.2 P hB he hx hy hp' hv)
    (site_at hi.1 hi.2.1 hi.2.2 P hB he hx hy hp' (by simp)) hf ⟨hK,hk⟩ hE hE'
    (fun Y hY => hc Y hY p hp _ ht.le)

end OracleCount.Penalised.Extreme.Fast.SlopeSumSelectorTilt
