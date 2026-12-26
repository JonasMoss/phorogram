module
public import Penalised.FastEventMeas
public import Penalised.Refine
import Mathlib.Tactic

/-! Measurability of empirical sums over a selected partition. An
admissible partition contained in the observed set of bins already
exhausts it. Thus a strict superlevel event can be projected using
only positive membership tests for the bins in one candidate code. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawMeas
open MeasureTheory Real Set Function OuterCode

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fit : Ω → Bins}
  {w M : ℝ} {g : Ω → ℝ × ℝ → ℝ}

/-- Jointly Borel membership in a partition version on the source space. -/
def Graph (fit : Ω → Bins) (μ : Measure Ω) : Prop :=
  ∃ F : Ω → Bins, fit =ᵐ[μ] F ∧ MeasurableSet {p : Ω × (ℝ × ℝ) | p.2 ∈ F p.1}

theorem Graph.snd {Ξ : Type*} [MeasurableSpace Ξ] (hf : Graph fit μ) (ν : Measure Ξ) :
    Graph (fun q : Ξ × Ω => fit q.2) (ν.prod μ) := by
  obtain ⟨F,he,hm⟩ := hf
  exact ⟨fun q => F q.2,Measure.quasiMeasurePreserving_snd.ae he,
    (measurable_fst.snd.prodMk measurable_snd) hm⟩

section Sample
variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins}

theorem single (hf : EventMeas.Observable fit μ) : Graph fit μ := hf

theorem phase (hf : EventMeas.Observable fit μ) (ν : Measure ℝ) :
    Graph (fun q : ℝ × (Fin n → ℝ) => fit q.2) (ν.prod μ) :=
  (single hf).snd ν

end Sample

/-- A covering subpartition leaves no room for further bins. -/
theorem eq_of_subset {A B : Bins} (ha : FreePartition A) (hb : FreePartition B)
    (h : A ⊆ B) : A = B := by
  refine Finset.Subset.antisymm h fun e he => ?_
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  obtain ⟨d,hd,hx⟩ := ha.covers _ ⟨hl,hw.trans_le hr⟩
  rcases hb.sep e he d (h hd) with rfl|h'|h'
  · exact hd
  · exact (hw.not_ge (h'.trans hx.1)).elim
  · exact (hx.2.not_ge h').elim

theorem abs_sum_le {B : Bins} {f : ℝ × ℝ → ℝ} (hv : Valid w B) (hw : 0 < w)
    (hb : ∀ e ∈ B, |f e| ≤ M) :
    |∑ e ∈ B, f e| ≤ 1/w * |M| := by
  calc
    _ ≤ ∑ e ∈ B, |f e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ B, |M| := Finset.sum_le_sum fun e he => (hb e he).trans (le_abs_self _)
    _ = (B.card:ℝ) * |M| := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hw).mpr hv.card_mul_le) (abs_nonneg _)

variable [StandardBorelSpace Ω]

/-- Any real statistic that is jointly Borel in the source and a
partition code can be evaluated on the almost surely valid fit. -/
theorem of_statistic [SFinite μ] {F : Ω → Bins → ℝ}
    (hf : Graph fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hm : Measurable fun q : Ω × Code => F q.1 (decode q.2)) :
    AEMeasurable (fun X => F X (fit X)) μ := by
  obtain ⟨B,he,hB⟩ := hf
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  let S := {q : Ω × Code | Valid w (decode q.2) ∧
      (∀ e ∈ decode q.2, e ∈ B q.1) ∧ t < F q.1 (decode q.2)}
  have hs : MeasurableSet S := (measurable_snd (valid_meas w)).inter
    ((forall_meas (P := fun q : Ω × Code => fun e => e ∈ B q.1) measurable_snd
      (fun e h => (measurable_fst.prodMk h) hB)).inter (measurableSet_lt measurable_const hm))
  refine (ScanWinMeas.projects (μ := μ) S hs).congr ?_
  filter_upwards [he,hv] with X hX hfit
  change (∃ c, Valid w (decode c) ∧ (∀ e ∈ decode c, e ∈ B X) ∧ t < F X (decode c)) ↔
    t < F X (fit X)
  rw [← hX]
  constructor
  · rintro ⟨c,hc,hsub,hgt⟩
    rwa [eq_of_subset hc.1 hfit.1 (fun {_} => hsub _)] at hgt
  · intro hgt
    exact ⟨encode (fit X),by rw [decode_encode]; exact ⟨hfit,fun _ h => h,hgt⟩⟩

theorem aemeasurable [SFinite μ] (hf : Graph fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hg : Measurable (uncurry g)) :
    AEMeasurable (fun X => ∑ e ∈ fit X, g X e) μ := by
  refine of_statistic (F := fun X B => ∑ e ∈ B, g X e) hf hv ?_
  exact sum_meas (g := fun q : Ω × Code => g q.1) measurable_snd
    fun _ he => hg.comp (measurable_fst.prodMk he)

theorem integrable [IsFiniteMeasure μ] (hf : Graph fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hg : Measurable (uncurry g))
    (hb : ∀ᵐ X ∂μ, ∀ e ∈ fit X, |g X e| ≤ M) :
    Integrable (fun X => ∑ e ∈ fit X, g X e) μ := by
  refine (integrable_const (1/w * |M|)).mono' (aemeasurable hf hv hg).aestronglyMeasurable ?_
  filter_upwards [hv,hb] with X hX h
  rw [Real.norm_eq_abs]
  exact abs_sum_le hX hw h

theorem integrable_of_bound [IsFiniteMeasure μ] (hf : Graph fit μ)
    (hv : ∀ᵐ X ∂μ, Valid w (fit X)) (hw : 0 < w) (hg : Measurable (uncurry g))
    (hb : ∀ X e, 0 ≤ e.1 → e.1 < e.2 → e.2 ≤ 1 → w ≤ e.2-e.1 → |g X e| ≤ M) :
    Integrable (fun X => ∑ e ∈ fit X, g X e) μ := by
  refine integrable hf hv hw hg (M := M) ?_
  filter_upwards [hv] with X hX e he
  obtain ⟨hl,ht,hr⟩ := hX.1.proper e he
  exact hb X e hl ht hr (hX.2 e he)

end OracleCount.Penalised.Extreme.Fast.RawMeas
