module
public import Penalised.FastPressureValue
public import Penalised.FastPressureSelection
import Mathlib.Tactic

/-! Observable approximate optimisers of the exact tilted pressure, allowing arbitrary real cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureFit
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedFamily OuterCode PressureValue
open scoped Classical

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {w α γ h L p v δ : ℝ}
    {fit : (Fin n → ℝ) → Bins}

structure Pick (μ : Measure (Fin n → ℝ)) (α γ : ℝ) (f : ℝ → ℝ) (w h L p v δ : ℝ)
    (fit : (Fin n → ℝ) → Bins) : Prop where
  obs : EventMeas.Observable fit μ
  near : ∀ᵐ X ∂μ, NearMax w δ (scoreAt α γ f h L p v X) (fit X)

theorem selector [SFinite μ] (hf : Continuous (ext f)) (hg : 0 ≤ γ) (hu : w ≤ 1)
    (hb : Bounded n α γ f w h L p v) (hd : 0 < δ) :
    ∃ fit, Pick μ α γ f w h L p v δ fit := by
  have hm := PressureValue.measurable (μ := μ) hf hg hu hb
  let t := hm.mk _
  let S := {q : (Fin n → ℝ) × Code |
    Valid w (decode q.2) ∧ t q.1 < scoreAt α γ f h L p v q.1 (decode q.2) + δ}
  have hs : MeasurableSet S := (measurable_snd (valid_meas w)).inter
    (measurableSet_lt (hm.measurable_mk.comp measurable_fst)
      ((PressureValue.code hf hg n α h L p v).add_const δ))
  have he : ∀ᵐ X ∂μ, ∃ c, (X,c) ∈ S := by
    filter_upwards [hm.ae_eq_mk] with X hx
    change value α γ f w h L p v X = t X at hx
    by_contra h'
    have hi : value α γ f w h L p v X ≤ t X - δ := by
      refine PressureValue.below X (OuterSkip.unit_fits hu le_rfl le_rfl).1 ?_
      intro E hv
      by_contra! hbad
      have hl : t X < scoreAt α γ f h L p v X E + δ := by linarith
      exact h' ⟨encode E,by simpa [S] using And.intro hv hl⟩
    linarith
  obtain ⟨g,hg,hg'⟩ := PressureSelection.select hs he
  refine ⟨fun X => decode (g X),EventMeas.of_code hg.aemeasurable EventuallyEq.rfl,?_⟩
  filter_upwards [hg',hm.ae_eq_mk] with X hx ht
  exact ⟨hx.1,fun E hE => (major hb X hE).trans (ht.trans_lt hx.2).le⟩

theorem Pick.integrable [IsFiniteMeasure μ] (r : Pick μ α γ f w h L p v δ fit)
    (hf : Continuous (ext f)) (hg : 0 ≤ γ) (hb : Bounded n α γ f w h L p v) :
    Integrable (fun X => scoreAt α γ f h L p v X (fit X)) μ := by
  have hm := RawMeas.of_statistic (F := scoreAt α γ f h L p v)
    (RawMeas.single r.obs) (r.near.mono fun _ hx => hx.valid) (PressureValue.code hf hg n α h L p v)
  obtain ⟨M,hM⟩ := hb
  refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
  filter_upwards [r.near] with X hx
  rw [Real.norm_eq_abs]
  exact hM X _ hx.valid

def meanAt (α γ : ℝ) (f : ℝ → ℝ) (h L p v : ℝ) (fit : (Fin n → ℝ) → Bins) :=
  ∫ X, scoreAt α γ f h L p v X (fit X) ∂data f n

theorem Pick.sandwich (r : Pick (data f n) α γ f w h L p v δ fit)
    (hf : H1Density f) (hg : 0 ≤ γ) (hu : w ≤ 1) (hb : Bounded n α γ f w h L p v) :
    meanAt α γ f h L p v fit ≤ pressure α γ f n w h L p v ∧
    pressure α γ f n w h L p v ≤ meanAt α γ f h L p v fit + δ := by
  have := hf.prob
  have hi := r.integrable hf.dens.cont hg hb
  have hi' := PressureValue.integrable (μ := data f n) hf.dens.cont hg hu hb
  refine ⟨integral_mono_ae hi hi' (r.near.mono fun X hx => major hb X hx.valid),?_⟩
  have hle := integral_mono_ae hi' (hi.add (integrable_const δ))
    (r.near.mono fun X hx => PressureValue.below X hx.valid hx.bound)
  rw [integral_add' hi (integrable_const δ),integral_const,probReal_univ,one_smul] at hle
  exact hle


theorem eventually_pick {N : ℕ → ℕ} {L h W : ℕ → ℝ} {D S : Bins} {b U : ℝ}
    (reg : Regime atTop N L h W) (hf : H1Density f) (P : Conditions f D S b U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, W i ≤ 1 ∧ ∀ (p v δ : ℝ), 0 < δ →
      ∃ fit, Pick (data f (N i)) α γ f (W i) (h i) (L i) p v δ fit := by
  have := hf.prob
  filter_upwards [bounds reg hf P ha hg,reg.pos,reg.width_eq,
    reg.level.eventually (eventually_ge_atTop 1),reg.h_zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hb hh he hl hh'
  have hu : W i ≤ 1 := by
    rw [he,ScanBlocks.width]
    exact (mul_le_of_le_one_right hh.le (exp_le_one_iff.mpr (by
      linarith [log_nonneg hl]))).trans hh'.le
  exact ⟨hu,fun p v _ hd => selector hf.dens.cont hg hu (hb p v) hd⟩

end OracleCount.Penalised.Extreme.Fast.PressureFit
