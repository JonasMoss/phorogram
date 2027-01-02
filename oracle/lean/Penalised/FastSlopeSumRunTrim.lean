module
public import Penalised.FastSlopeSumRunPacking
import Mathlib.Tactic

/-! Discarding short starts near the two ends of a tile. See
oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunTrim
open Real Set MeasureTheory ShapeReplace SlopeSumRunScale SlopeSumBounds
  SlopeSumFit SlopeSumSelector SlopeSumMeshTrim
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {B : Bins}
  {x h L p δ R T M α γ w K c q v : ℝ} {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}

/-- The two discarded strips include their inner endpoints. -/
def core (x h L M : ℝ) (B : Bins) :=
  (shorts B (h/L^6)).filter fun e => e.1 ∈ Ioo (x+M*h) (x+tileWidth h L-M*h)

/-- Keep the original normalisation even when the strips overlap. -/
def rate (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (x h L M : ℝ)
    (F : (Fin n → ℝ) → Bins) :=
  (∫ Y in E, ((core x h L M (F Y)).card:ℝ) ∂μ) / L^4

theorem card_le (x h L M : ℝ) (B : Bins) :
    ((core x h L M B).card:ℝ) ≤ number h L B :=
  Nat.cast_le.mpr (Finset.card_filter_le ..)

theorem discard (hB : Piece x (x+tileWidth h L) B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hM : 0 ≤ M) :
    number h L B - (core x h L M B).card ∈ Icc (0:ℝ) (2*(1+M/δ)) := by
  let D := shorts B (h/L^6)
  let y := x+tileWidth h L
  let P := fun e : ℝ × ℝ => e.1 ∈ Ioo (x+M*h) (y-M*h)
  let A := D.filter fun e => e.1 ∈ Icc x (x+M*h)
  let C := D.filter fun e => e.1 ∈ Icc (y-M*h) y
  have hmh := mul_nonneg hM hh.le
  have hl : (A.card:ℝ) ≤ 1+M/δ := by
    refine (SlopeSumRunPacking.closed hB hs hh hδ ht
      (show x ≤ x+M*h from le_add_of_nonneg_right hmh)).trans_eq ?_
    rw [add_sub_cancel_left,mul_div_mul_right _ _ hh.ne']
  have hr : (C.card:ℝ) ≤ 1+M/δ := by
    refine (SlopeSumRunPacking.closed hB hs hh hδ ht (sub_le_self y hmh)).trans_eq ?_
    rw [sub_sub_cancel,mul_div_mul_right _ _ hh.ne']
  have hu : D.filter (fun e => ¬P e) ⊆ A ∪ C := by
    intro e he
    obtain ⟨he,hout⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hl,hy⟩ := hB.proper e (Finset.mem_filter.mp he).1
    rcases le_or_gt e.1 (x+M*h) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hx,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨he,le_of_not_gt fun h' => hout ⟨h,h'⟩,hl.le.trans hy⟩)
  have hn := (Finset.card_le_card hu).trans (Finset.card_union_le A C)
  have hsum : D.card ≤ (D.filter P).card + (A.card+C.card) :=
    (Finset.card_filter_add_card_filter_not (s := D) P).symm.trans_le
      (Nat.add_le_add_left hn _)
  refine ⟨sub_nonneg.mpr (card_le ..),?_⟩
  change (D.card:ℝ) - (D.filter P).card ≤ _
  have hc := Nat.cast_le (α := ℝ) |>.mpr hsum
  push_cast at hc
  linarith only [hl,hr,hc]

theorem measurable (hF : Pick μ f α γ w h L K p v q x 1 F) (M : ℝ) :
    Measurable fun Y => ((core x h L M (F Y)).card:ℝ) := by
  apply hF.statistic (F := fun _ B => ((core x h L M B).card:ℝ))
  simp only [core,shorts,Finset.filter_filter,← Finset.sum_boole]
  refine OuterCode.sum_meas measurable_snd (g := fun _ e =>
    if e.2-e.1 ≤ h/L^6 ∧ e.1 ∈ Ioo (x+M*h) (x+tileWidth h L-M*h) then 1 else 0) ?_
  intro e he
  exact Measurable.ite ((measurableSet_le (he.snd.sub he.fst) measurable_const).inter
    (he.fst measurableSet_Ioo)) measurable_const measurable_const

theorem integrable [IsFiniteMeasure μ] (J : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x 1 F) (M : ℝ) :
    Integrable (fun Y => ((core x h L M (F Y)).card:ℝ)) μ := by
  refine (hF.count_integrable J).mono' (measurable hF M).aestronglyMeasurable ?_
  filter_upwards with Y
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact card_le ..

variable [IsProbabilityMeasure μ]

private theorem average {Z : (Fin n → ℝ) → ℝ} {A : ℝ}
    (hi : IntegrableOn Z E μ) (ha : 0 ≤ A)
    (hz : ∀ᵐ Y ∂μ.restrict E, Z Y ∈ Icc (0:ℝ) A) (L : ℝ) :
    (∫ Y in E, Z Y ∂μ)/L^4 ∈ Icc (0:ℝ) (A/L^4) := by
  refine ⟨div_nonneg (integral_nonneg_of_ae (hz.mono fun _ h => h.1)) (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity)⟩
  have hu := integral_mono_ae hi (integrable_const A) (hz.mono fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul] at hu
  exact hu.trans (mul_le_of_le_one_left ha measureReal_le_one)

variable (J : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x 1 F)
    (hp : p ∈ Icc L (2*L)) (hq : q ∈ Icc 0 (c*log L)) (hδ : 0 < δ)
    (hE : MeasurableSet E) (hg : ∀ Y ∈ E, SlopeSumRunEvent.Geometry f Y α γ w h L K x δ R T c)
include J hF hp hq hδ hE hg

theorem total :
    trimmed μ E h L F ∈ Icc (0:ℝ) ((1+L^4/δ)/L^4) := by
  refine average (hF.count_integrable J).integrableOn (by positivity) ?_ L
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae hF.near] with Y hy hB
  have H := hg Y hy
  exact ⟨number_nonneg ..,SlopeSumRunPacking.tile hB.feasible.1
    (H.2 p hp q hq v J.tilt _ hB) J.safe.small.1 hδ H.1⟩

theorem difference (hM : 0 ≤ M) :
    trimmed μ E h L F - rate μ E x h L M F ∈ Icc (0:ℝ) (2*(1+M/δ)/L^4) := by
  unfold trimmed rate
  have hi := (hF.count_integrable J).integrableOn (s := E)
  have hi' := (integrable J hF M).integrableOn (s := E)
  rw [← sub_div,← integral_sub' hi hi']
  refine average (hi.sub hi') (by positivity) ?_ L
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae hF.near] with Y hy hB
  have H := hg Y hy
  exact discard hB.feasible.1 (H.2 p hp q hq v J.tilt _ hB) J.safe.small.1 hδ H.1 hM

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunTrim
