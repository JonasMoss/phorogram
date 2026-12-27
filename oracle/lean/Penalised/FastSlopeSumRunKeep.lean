module
public import Penalised.FastSlopeSumRunQuarter
public import Penalised.FastSlopeSumRunSpacing
public import Penalised.FastSlopeSumRunTrim
import Mathlib.Tactic

/-! Events for the trimmed count tests with simultaneous mixed-width geometry. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunKeep
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumMarked SlopeSumTrial SlopeSumOffer ShapeResidual SlopeSumRunScale SlopeSumRunCost SlopeSumRunMerge SlopeSumRuns SlopeSumRunIsolation SlopeSumTileBound SlopeSumLongScan SlopeSumRunEvent SlopeSumCapMean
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
variable {J Z₀ : ℝ}

def Balanced (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L K x c J : ℝ) :=
  ∀ p ∈ Icc L (2*L), ∀ q ∈ Icc 0 (c*log L), ∀ v, |v| ≤ 1 → ∀ B,
    Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v q Y)) B →
    ∀ a t u r, ShapeInterface.Cut B (h/L^6) a t u r →
      |(2*t-a-r)/h| ≤ J*(log L/L)^(1/4:ℝ)

def Spaced (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L K p x c ε : ℝ) :=
  ∀ q ∈ Icc 0 (c*log L), ∀ v, |v| ≤ 1 → ∀ B,
    Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v q Y)) B →
    ∀ e ∈ B, h/L^6 < e.2-e.1 → |(e.2-e.1)/h - PressureIntegral.radius f e.1| < ε

/-- Common deterministic tile events chosen independently of the accuracy,
price sequence, tilt and surcharge. -/
structure Retained (f : ℝ → ℝ) (S : Bins) (α γ U : ℝ) (N : ℕ → ℕ) (A W V : ℕ → ℝ)
    (K : ℝ) (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) (T c δ R M J : ℝ) : Prop where
  full : SlopeSumKeep.Full f S N W V I T
  clear : SlopeSumKeep.Effective f S α γ N A W V K U I c
  shape : ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → ∀ Y ∈ I i x,
    SlopeSumRunEvent.Geometry f Y α γ (A i) (W i) (V i) K x δ R M (c*U^α) ∧
    Balanced f Y α γ (A i) (W i) (V i) K x (c*U^α) J
  spacing : ∀ Z : ℕ → ℝ, Tendsto (fun i => Z i/V i) atTop (𝓝 1) →
    Tendsto (LocateProbe.offset Z V) atTop atTop → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x, Interior S (W i) (V i) x → ∀ Y ∈ I i x,
        Spaced f Y α γ (A i) (W i) (V i) K (Z i) x (c*U^α) ε

/-- The same events also retain the raw bounds used in window comparisons. -/
def Observed (f : ℝ → ℝ) (S : Bins) (l U : ℝ) (N : ℕ → ℕ) (A W V : ℕ → ℝ)
    (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) : Prop :=
  ∃ B > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → ∀ Y ∈ I i x,
    Evidence f Y l U (A i) (W i) (V i) x B b

theorem prepare (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) (hK : 0 ≤ K) :
    ∃ I, ∃ T > (0:ℝ), ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∃ R > (0:ℝ), ∃ M > (0:ℝ), ∃ J > (0:ℝ),
      Retained f S α γ U N A W V K I T c δ R M J ∧ Observed f S l U N A W V I := by
  have := hf.prob
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  obtain ⟨c,hc,T,hT,hclear⟩ := SlopeSumTerminal.effective reg hf P hs ha hg hK 80
  have hc' : 0 ≤ c*U^α := by positivity
  obtain ⟨δ,hd,R,hR,M,hM,B,hB,b,hb,C,hC,hgeom⟩ := SlopeSumRunEvent.uniform reg hf P hs ha hg hK hc'
  obtain ⟨J,hJ,hbal⟩ := SlopeSumRunQuarter.uniform (γ := γ) reg hf P ha hd hR hK hc' hB hb
  obtain ⟨m,hstart⟩ := eventually_atTop.mp (hclear.and hgeom)
  have he (i) (hi : m ≤ i) (x) (hx : Interior S (W i) (V i) x) :
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (ScanPooled.data f (N i)).real Eᶜ ≤ (T+C)/(V i)^80 ∧ ∀ Y ∈ E,
        SlopeSumTerminal.Effective f Y α γ (A i) (W i) (V i) x K U c ∧
        Evidence f Y l U (A i) (W i) (V i) x B b ∧
        SlopeSumRunEvent.Geometry f Y α γ (A i) (W i) (V i) K x δ R M (c*U^α) := by
    obtain ⟨e,he,hl,hr⟩ := hx
    obtain ⟨E,hE,h₁,h₂⟩ := (hstart i hi).1 e he x hl.le hr.le
    obtain ⟨F,hF,h₃,h₄⟩ := (hstart i hi).2 e he x hl.le hr.le
    refine ⟨(E ∪ F)ᶜ,(hE.union hF).compl,?_,?_⟩
    · rw [compl_compl,add_div]
      exact (measureReal_union_le ..).trans (add_le_add h₁ h₃)
    exact fun Y hY => ⟨h₂ Y (not_or.mp hY).1,h₄ Y (not_or.mp hY).2⟩
  choose! I hI htail hgood using he
  refine ⟨I,T+C,by positivity,c,hc,δ,hd,R,hR,M,hM,J,hJ,⟨?_,?_,?_,?_⟩,B,hB,b,hb,?_⟩
  case refine_5 =>
    filter_upwards [eventually_ge_atTop m] with i hi x hx Y hY
    exact (hgood i hi x hx Y hY).2.1
  · filter_upwards [eventually_ge_atTop m,reg.level.eventually (eventually_ge_atTop 1)]
      with i hi hL x hx
    exact ⟨hI i hi x hx,(htail i hi x hx).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_right₀ hL (by decide : 9 ≤ 80)))⟩
  · filter_upwards [eventually_ge_atTop m] with i hi x hx Y hY
    exact (hgood i hi x hx Y hY).1
  · filter_upwards [eventually_ge_atTop m,hbal] with i hi hb x hx Y hY
    obtain ⟨_,h₁,h₂⟩ := hgood i hi x hx Y hY
    obtain ⟨d,hd,hl,hr⟩ := hx
    exact ⟨h₂,hb d hd x hl hr Y h₁ M h₂⟩
  intro Z hp ho ε hε
  have ht := (eventually_all_finset S).mpr fun d hd' =>
    SlopeSumRunSpacing.close (γ := γ) reg hf P ha hp ho hd' hK hB.le hb.le hd hε R M (c*U^α)
  filter_upwards [eventually_ge_atTop m,ht] with i hi ht x hx Y hY
  obtain ⟨_,h₁,h₂⟩ := hgood i hi x hx Y hY
  obtain ⟨d,hd,hl,hr⟩ := hx
  exact ht d hd x hl hr Y h₁ h₂

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunKeep
