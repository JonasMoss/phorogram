module
public import Penalised.FastSlopeSumCapMean
public import Penalised.FastSlopeSumSelectorTilt
public import Penalised.FastSlopeSumTerminalValue
import Mathlib.Tactic

/-! Trim the surcharge integrals to an arbitrary high-probability event. Only signed increments enter the exceptional-set bound. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumKeep
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}

def part (E : Set (Fin n → ℝ)) (f : ℝ → ℝ) (α γ w h L K p v q x : ℝ) :=
  ∫ Y in E, SlopeSumOffer.value f α γ w h L K p v q x Y ∂ScanPooled.data f n

theorem difference (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hf : H1Density f) (hk : K ∈ Icc (0:ℝ) L)
    (hE : MeasurableSet E) (ht : (ScanPooled.data f n).real Eᶜ ≤ T/L^9) (q : ℝ) :
    L * |(avg f n α γ w h L K p v q x - avg f n α γ w h L K p 0 q x) -
      (part E f α γ w h L K p v q x - part E f α γ w h L K p 0 q x)| ≤
       tileWidth h L * (T/L) := by
  have := hf.prob
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  let d := tileWidth h L * L^7
  have h₁ := SlopeSumOffer.integrable (ν := ScanPooled.data f n) J hk.1 q
  have h₂ := SlopeSumOffer.integrable (ν := ScanPooled.data f n) J₀ hk.1 q
  have h₃ := integrable_const (μ := (ScanPooled.data f n).restrict Eᶜ) d
  have hu := integral_mono ((h₁.sub h₂).integrableOn (s := Eᶜ)).abs h₃
    (fun Y => SlopeSumSelectorTilt.gap J J₀ hk q Y)
  rw [setIntegral_const,smul_eq_mul] at hu
  have hd : 0 ≤ d := by unfold d tileWidth;positivity
  have hs := abs_integral_le_integral_abs.trans (hu.trans (mul_le_mul_of_nonneg_right ht hd))
  unfold avg part
  rw [← integral_sub' h₁ h₂,← integral_sub' h₁.integrableOn h₂.integrableOn,
    ← integral_add_compl hE (h₁.sub h₂),add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left hs hl.le).trans_eq ?_
  unfold d
  field_simp


theorem sites (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hv : |v| ≤ 1) :
    ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → ∃ k,
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) v x ∧
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) 0 x := by
  obtain ⟨k,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  filter_upwards [h₀,SlopeSumBounds.bounded reg P ha hg,SlopeSumCriterion.near reg.level hp]
    with i hi hb hz x hx
  obtain ⟨e,he,hl,hr⟩ := hx
  exact ⟨k,site_at hi.1 hi.2.1 hi.2.2 P hb he hl hr hz hv,
    site_at hi.1 hi.2.1 hi.2.2 P hb he hl hr hz (by norm_num)⟩

theorem prices (hl : Tendsto V atTop atTop)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) :
    ∀ᶠ i in atTop, Z i ∈ Icc (V i) (2*V i) := by
  filter_upwards [ho.eventually (eventually_ge_atTop 0),hl.eventually (eventually_ge_atTop 1),
    SlopeSumCriterion.near hl hp] with i h₁ h₂ h₃
  unfold LocateProbe.offset LossProbe.center at h₁
  exact ⟨by linarith only [h₁,log_nonneg h₂],h₃.2⟩


def Full (f : ℝ → ℝ) (S : Bins) (N : ℕ → ℕ) (W V : ℕ → ℝ)
    (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) (T : ℝ) :=
  ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
    MeasurableSet (I i x) ∧ (ScanPooled.data f (N i)).real (I i x)ᶜ ≤ T/(V i)^9

def Effective (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (A W V : ℕ → ℝ) (K U : ℝ)
    (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) (c : ℝ) :=
  ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → ∀ Y ∈ I i x,
    SlopeSumTerminal.Effective f Y α γ (A i) (W i) (V i) x K U c

theorem prepare (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hk : 0 ≤ K) :
    ∃ c > (0:ℝ), ∃ T > (0:ℝ), ∃ I,
      Full f S N W V I T ∧ Effective f S α γ N A W V K U I c := by
  obtain ⟨c,hc,T,hT,hu⟩ := SlopeSumTerminal.effective reg hf P hs ha hg hk 9
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  have h (i) (hi : m ≤ i) (x) (hx : Interior S (W i) (V i) x) :
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (ScanPooled.data f (N i)).real E ≤ T/(V i)^9 ∧ ∀ Y ∉ E,
        SlopeSumTerminal.Effective f Y α γ (A i) (W i) (V i) x K U c := by
    obtain ⟨e,he,hl,hr⟩ := hx
    exact hm i hi e he x hl.le hr.le
  choose! I hI ht hh using h
  refine ⟨c,hc,T,hT,fun i x => (I i x)ᶜ,?_,?_⟩
  · filter_upwards [eventually_ge_atTop m] with i hi x hx
    exact ⟨(hI i hi x hx).compl,by rw [compl_compl];exact ht i hi x hx⟩
  filter_upwards [eventually_ge_atTop m] with i hi x hx
  exact hh i hi x hx

end OracleCount.Penalised.Extreme.Fast.SlopeSumKeep
