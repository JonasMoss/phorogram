module
public import Penalised.FastSlopeSumCode
import Mathlib.Tactic

/-! The empirical optimum on one regular tile, with all real cuts and the actual sample. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumValue
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode SlopeSumCode
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

def optimum (f : ℝ → ℝ) (α γ h L p v x : ℝ) (Y : Fin n → ℝ) :=
  sSup {z | ∃ D, Regular f α γ h L p v x D ∧ scoreAt α γ f h L p v Y D = z}

theorem above (R : Site n k f α γ w h L p v x)
    (Y : Fin n → ℝ) (hD : Regular f α γ h L p v x D) :
    scoreAt α γ f h L p v Y D ≤ optimum f α γ h L p v x Y := by
  refine le_csSup ⟨tileWidth h L * SlopeSumEnvelope.ceiling n k,?_⟩ ⟨D,hD,rfl⟩
  rintro _ ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (R.bound Y hE)

theorem below (R : Site n k f α γ w h L p v x)
    (Y : Fin n → ℝ) (hb : ∀ D, Regular f α γ h L p v x D → scoreAt α γ f h L p v Y D ≤ z) :
    optimum f α γ h L p v x Y ≤ z := by
  obtain ⟨D,hD⟩ := R.exists_patch
  refine csSup_le ⟨_,D,hD,rfl⟩ ?_
  rintro _ ⟨E,hE,rfl⟩
  exact hb _ hE

theorem bound (R : Site n k f α γ w h L p v x) (Y : Fin n → ℝ) :
    |optimum f α γ h L p v x Y| ≤ tileWidth h L * SlopeSumEnvelope.ceiling n k := by
  obtain ⟨D,hD⟩ := R.exists_patch
  exact abs_le.mpr ⟨(abs_le.mp (R.bound Y hD)).1.trans (above R Y hD),
    below R Y fun _ h => (le_abs_self _).trans (R.bound Y h)⟩

theorem approx (R : Site n k f α γ w h L p v x) (Y : Fin n → ℝ) (he : 0 < ε) :
    ∃ D, Regular f α γ h L p v x D ∧
      optimum f α γ h L p v x Y ≤ scoreAt α γ f h L p v Y D + ε := by
  by_contra! h'
  exact (sub_lt_self _ he).not_ge (below R Y fun D hD => le_sub_iff_add_le.mpr (h' D hD).le)

theorem meas {ν : Measure (Fin n → ℝ)} [SFinite ν]
    (R : Site n k f α γ w h L p v x) :
    AEMeasurable (optimum f α γ h L p v x) ν := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  have hh := R.safe.small.1
  have hl : 0 < L := by linarith [R.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  let U := {q : (Fin n → ℝ) × Code | Regular f α γ h L p v x (decode q.2) ∧
    t < scoreAt α γ f h L p v q.1 (decode q.2)}
  have hu : MeasurableSet U := (measurable_snd (regular_meas ht f α γ p v x)).inter
    (measurableSet_lt measurable_const (PressureValue.code R.safe.cont R.safe.loss n α h L p v))
  have eq : (optimum f α γ h L p v x) ⁻¹' Ioi t = {Y | ∃ c, (Y,c) ∈ U} := by
    ext Y
    change t < optimum f α γ h L p v x Y ↔ _
    constructor
    · intro he
      by_contra hbad
      refine he.not_ge (below R Y ?_)
      intro D hD
      exact le_of_not_gt fun h => hbad ⟨encode D,by simpa [U] using And.intro hD h⟩
    rintro ⟨c,hc,he⟩
    exact he.trans_le (above R Y hc)
  rw [eq]
  exact ScanWinMeas.projects U hu

theorem integrable {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (R : Site n k f α γ w h L p v x) :
    Integrable (optimum f α γ h L p v x) ν := by
  refine (integrable_const (tileWidth h L * SlopeSumEnvelope.ceiling n k)).mono'
    (meas R).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
  rw [Real.norm_eq_abs]
  exact bound R Y

end OracleCount.Penalised.Extreme.Fast.SlopeSumValue
