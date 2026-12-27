module
public import Penalised.FastSlopeSumClip
import Mathlib.Tactic

/-! Real-cut optima on a single tile with the original minimum bin width. Short extremes are allowed. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFree
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

def free (f : ℝ → ℝ) (α γ w h L p v x : ℝ) (Y : Fin n → ℝ) :=
  sSup {z | ∃ D, Feasible w x (x+tileWidth h L) D ∧ capped γ f h L p v α Y D = z}

theorem feasible_meas (ht : 0 < tileWidth h L) (w x : ℝ) :
    MeasurableSet {q : Code | Feasible w x (x+tileWidth h L) (decode q)} := by
  refine MeasurableSet.inter (SlopeSumCode.piece_meas (lt_add_of_pos_right _ ht))
    (forall_meas measurable_id ?_)
  exact fun _ he => measurableSet_le measurable_const (he.snd.sub he.fst)

variable (R : Site n k f α γ w h L p v x)
include R

theorem patch_bound (Y : Fin n → ℝ) (hD : Feasible w x (x+tileWidth h L) D) :
    |capped γ f h L p v α Y D| ≤ tileWidth h L * SlopeSumEnvelope.ceiling n k := by
  have hh := R.safe.small.1
  have hl : 0 < L := by linarith [R.safe.level]
  have hb (q) (hq : |q| ≤ 1) : |scoreAt α γ f h L p q Y D| ≤
      tileWidth h L * SlopeSumEnvelope.ceiling n k := by
    simpa only [add_sub_cancel_left] using SlopeSumEnvelope.patch R.safe R.price hq
      R.left R.right (lt_add_of_pos_right _ (by unfold tileWidth;positivity)) hD Y
  have ho (e) (he : e ∈ D) : Bias.Inside e := by
    obtain ⟨h₁,h₂,h₃⟩ := hD.1.proper e he
    exact ⟨R.left.trans h₁,h₂,h₃.trans R.right⟩
  have h₀ := abs_le.mp (hb 0 (by simp))
  have hᵥ := abs_le.mp (hb v R.tilt)
  rcases le_total 0 v with hv|hv
  · obtain ⟨ha,hb'⟩ := SlopeSumClip.sandwich R.safe hv ho Y p
    exact abs_le.mpr ⟨hᵥ.1.trans ha,hb'.trans h₀.2⟩
  obtain ⟨ha,hb'⟩ := SlopeSumClip.negative R.safe hv ho Y p
  exact abs_le.mpr ⟨h₀.1.trans ha,hb'.trans hᵥ.2⟩

theorem above (Y : Fin n → ℝ) (hD : Feasible w x (x+tileWidth h L) D) :
    capped γ f h L p v α Y D ≤ free f α γ w h L p v x Y := by
  refine le_csSup ⟨tileWidth h L * SlopeSumEnvelope.ceiling n k,?_⟩ ⟨D,hD,rfl⟩
  rintro _ ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (patch_bound R Y hE)

theorem below (Y : Fin n → ℝ) (hb : ∀ D, Feasible w x (x+tileWidth h L) D →
    capped γ f h L p v α Y D ≤ z) :
    free f α γ w h L p v x Y ≤ z := by
  obtain ⟨D,hD⟩ := R.exists_patch
  refine csSup_le ⟨_,D,(R.legal_patch hD).1,rfl⟩ ?_
  rintro _ ⟨E,hE,rfl⟩
  exact hb _ hE

theorem approx (Y : Fin n → ℝ) (he : 0 < ε) :
    ∃ D, Feasible w x (x+tileWidth h L) D ∧
      free f α γ w h L p v x Y ≤ capped γ f h L p v α Y D + ε := by
  by_contra! h'
  exact (sub_lt_self _ he).not_ge (below R Y fun D hD => le_sub_iff_add_le.mpr (h' D hD).le)

theorem meas [SFinite ν] : AEMeasurable (free f α γ w h L p v x) ν := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  have hh := R.safe.small.1
  have hl : 0 < L := by linarith [R.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  let U := {q : (Fin n → ℝ) × Code | Feasible w x (x+tileWidth h L) (decode q.2) ∧
    t < capped γ f h L p v α q.1 (decode q.2)}
  have hu : MeasurableSet U := (measurable_snd (feasible_meas ht w x)).inter
    (measurableSet_lt measurable_const (SlopeSumClip.code R.safe.cont R.safe.loss n α h L p v))
  have eq : (free f α γ w h L p v x) ⁻¹' Ioi t = {Y | ∃ c, (Y,c) ∈ U} := by
    ext Y
    change t < free f α γ w h L p v x Y ↔ _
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

theorem integrable [IsFiniteMeasure ν] : Integrable (free f α γ w h L p v x) ν := by
  refine (integrable_const (tileWidth h L * SlopeSumEnvelope.ceiling n k)).mono'
    (meas R).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨D,hD⟩ := R.exists_patch
  have hd := (R.legal_patch hD).1
  exact abs_le.mpr ⟨(abs_le.mp (patch_bound R Y hd)).1.trans (above R Y hd),
    below R Y fun _ he => (le_abs_self _).trans (patch_bound R Y he)⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumFree
