module
public import Penalised.FastSlopeSumCap
import Mathlib.Tactic

/-! Error from replacing the level-dependent cap by a fixed linear tilt. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCapMean
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

def avg (f : ℝ → ℝ) (n : ℕ) (α γ w h L K p v q x : ℝ) :=
  ∫ Y, SlopeSumOffer.value f α γ w h L K p v q x Y ∂ScanPooled.data f n

def mean (f : ℝ → ℝ) (n : ℕ) (α γ w h L K p v x : ℝ) :=
  avg f n α γ w h L K p v 0 x -
    ∫ Y, SlopeSumValue.optimum f α γ h L p v x Y ∂ScanPooled.data f n

theorem zero (hL : 0 ≤ L) (f : ℝ → ℝ) (n : ℕ) (α γ w h K p x : ℝ) :
    SlopeSumGain.gain f n α γ w h L p 0 x = SlopeSumCapMean.mean f n α γ w h L K p 0 x := by
  simp only [SlopeSumGain.gain,SlopeSumCapMean.mean,avg,SlopeSumCap.zero hL f α γ w h K,SlopeSumCap.best]

theorem difference (J : Site n k f α γ w h L p v x) (hf : H1Density f)
    (hM : M ≤ K) (hk : K ∈ Icc (0:ℝ) L)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (ht : (ScanPooled.data f n).real E ≤ T/L^9)
    (hc : ∀ Y ∉ E, Controlled f Y α γ w h L x (x+tileWidth h L) R M) :
    L * |SlopeSumGain.gain f n α γ w h L p v x -
      SlopeSumCapMean.mean f n α γ w h L K p v x| ≤ tileWidth h L * (2*T/L) := by
  have := hf.prob
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  let d := tileWidth h L * (2*L^7)
  have h₁ := SlopeSumFree.integrable (ν := ScanPooled.data f n) J
  have h₂ := SlopeSumOffer.integrable (ν := ScanPooled.data f n) J hk.1 0
  have h₃ := (integrable_const (μ := ScanPooled.data f n) d).indicator hE
  have hgap (Y) : |free f α γ w h L p v x Y - best f α γ w h L K p v x Y| ≤
      E.indicator (fun _ => d) Y := by
    by_cases hy : Y ∈ E
    · rw [indicator_of_mem hy]
      exact SlopeSumCap.gap J hk Y
    rw [indicator_of_notMem hy,SlopeSumCap.equal J (hc Y hy) hM hk,sub_self,abs_zero]
  have hu := integral_mono (h₁.sub h₂).abs h₃ hgap
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul] at hu
  have hd : 0 ≤ d := by unfold d tileWidth;positivity
  have hs := abs_integral_le_integral_abs.trans (hu.trans
    (mul_le_mul_of_nonneg_right ht hd))
  rw [integral_sub' h₁ h₂] at hs
  rw [SlopeSumGain.gain,SlopeSumCapMean.mean,sub_sub_sub_cancel_right,avg]
  refine (mul_le_mul_of_nonneg_left hs hl.le).trans_eq ?_
  unfold d
  field_simp

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S, ∀ x, e.1 < x →
      x+tileWidth (W i) (V i) < e.2 → ∀ K ∈ Icc M (V i), ∀ p ∈ Icc (V i/2) (2*V i),
      ∀ v, |v| ≤ 1 → V i * |SlopeSumGain.gain f (N i) α γ (A i) (W i) (V i) p v x -
        SlopeSumCapMean.mean f (N i) α γ (A i) (W i) (V i) K p v x| ≤
        tileWidth (W i) (V i) * (2*T/(V i)) := by
  obtain ⟨_,_,M,hM,hc⟩ := SlopeSumTileBound.uniform reg hf P hs ha hg
  obtain ⟨T,hT,hu⟩ := hc 9
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  refine ⟨M,hM,T,hT,?_⟩
  filter_upwards [h₀,hu,SlopeSumBounds.bounded reg P ha hg] with i hi hj hB e he x hx hy K hk p hp v hv
  obtain ⟨E,hE,ht,hc⟩ := hj e he x hx.le hy.le
  exact difference (site_at hi.1 hi.2.1 hi.2.2 P hB he hx hy hp hv) hf hk.1
    ⟨hM.le.trans hk.1,hk.2⟩ hE ht hc


def Interior (S : Bins) (h L x : ℝ) :=
  ∃ e ∈ S, e.1 < x ∧ x+tileWidth h L < e.2

def Stable (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ) (K v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
    V i * (SlopeSumCapMean.mean f (N i) α γ (A i) (W i) (V i) K (Z i) v x -
           SlopeSumCapMean.mean f (N i) α γ (A i) (W i) (V i) K (Z i) 0 x) ≤
      tileWidth (W i) (V i) * (ε * PressurePair.width γ f S Z V i)

theorem small (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∀ᶠ K in atTop, ∀ Z : ℕ → ℝ, Tendsto (fun i => Z i/V i) atTop (𝓝 1) →
      ∀ v, |v| ≤ 1 → Stable f S α γ N A W V Z K v →
        SlopeSumGain.Small f S α γ N A W V Z v := by
  obtain ⟨M,_,T,_,h⟩ := uniform reg hf P hs ha hg
  filter_upwards [eventually_ge_atTop M] with K hK Z hp v hv H ε he
  have ht : Tendsto (fun i => 2*T/V i) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 2*T)).div_atTop reg.level
  filter_upwards [h,reg.level.eventually (eventually_ge_atTop K),reg.pos,
    reg.level.eventually (eventually_gt_atTop 0),SlopeSumCriterion.near reg.level hp,
    ht.eventually (gt_mem_nhds (half_pos he)),H _ (half_pos he)]
    with i hi hk hh hl hz hu hm e he' x hx hy
  have h₁ := hi e he' x hx hy K ⟨hK,hk⟩ _ hz v hv
  have h₂ := hm x ⟨e,he',hx,hy⟩
  rw [zero hl.le f (N i) α γ (A i) (W i) K (Z i) x]
  have h₃ := hu.le.trans (le_mul_of_one_le_right (half_pos he).le (SlopeSumTest.width hf P hs γ Z V i))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ tileWidth (W i) (V i) by unfold tileWidth; positivity)
  have h₅ := (mul_le_mul_of_nonneg_left (le_abs_self _) hl.le).trans h₁
  linarith only [h₅,h₂,h₄]

end OracleCount.Penalised.Extreme.Fast.SlopeSumCapMean
