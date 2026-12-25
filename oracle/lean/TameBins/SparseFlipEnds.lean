module

public import TameBins.SparseFlip
import Mathlib.Tactic

/-!
# A far region on the left in the original coordinates

With `s = -1` a statement on the reflected sample becomes a statement on the sample. The last
observation of a reflected bin is the first observation of the bin.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Step
open OracleCount (Bins sampleMass)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s r₀ : ℝ} {r₁ : EReal}

/-- The last observation of the bin `e` in the direction `s` is in the region. -/
def Ends (s r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ side s r₀ r₁ ∧ ∀ j, X j ∈ Ico e.1 e.2 → s * X j ≤ s * X i

/-- The number of bins with `k` observations whose last one in the direction `s` is in the
region. -/
def endIn (s r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) (P : Bins) (k : ℕ) : ℕ := by
  classical exact (P.filter fun e => n * sampleMass X e.1 e.2 = k ∧ Ends s r₀ r₁ X e).card

theorem lastIn_image (P : Bins) {g : ℝ × ℝ → ℝ × ℝ} (hg : InjOn g P)
    (h : ∀ e ∈ P, ∀ i, X i ∈ Ico e.1 e.2 ↔ s * X i ∈ Ico (g e).1 (g e).2) (k : ℕ) :
    lastIn r₀ r₁ (fun i => s * X i) (P.image g) k = endIn s r₀ r₁ X P k := by
  classical
  have e1 : {e ∈ ((P.image g : Bins) : Set (ℝ × ℝ)) |
      n * sampleMass (fun i => s * X i) e.1 e.2 = k ∧ ∃ i, s * X i ∈ Ico e.1 e.2 ∧
        s * X i ∈ Exhaust.seg r₀ r₁ ∧ ∀ j, s * X j ∈ Ico e.1 e.2 → s * X j ≤ s * X i} =
      g '' ↑(P.filter fun e => n * sampleMass X e.1 e.2 = k ∧ Ends s r₀ r₁ X e) := by
    have hiff {e} (he : e ∈ P) : (n * sampleMass (fun i => s * X i) (g e).1 (g e).2 = k ∧
        ∃ i, s * X i ∈ Ico (g e).1 (g e).2 ∧ s * X i ∈ Exhaust.seg r₀ r₁ ∧
          ∀ j, s * X j ∈ Ico (g e).1 (g e).2 → s * X j ≤ s * X i) ↔
        (n * sampleMass X e.1 e.2 = k ∧ Ends s r₀ r₁ X e) := by
      rw [mass_eq (h e he)]
      simp only [← h e he]
      rfl
    ext d
    constructor
    · rintro ⟨hd, h1⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd)
      exact ⟨e, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨he, (hiff he).1 h1⟩), rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, h1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      exact ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ he), (hiff he).2 h1⟩
  unfold lastIn endIn
  rw [e1, InjOn.ncard_image (hg.mono fun e he => (Finset.mem_filter.1 he).1), ncard_coe_finset]

/-- A property of the counts of the reflected near best fits holds for the near best fits. -/
theorem region_tol (hf : Integrable f) (hD : D.OrdConnected) (hX : ∀ i, ∃ a ∈ D, a < X i)
    (hX' : ∀ i, ∃ b ∈ D, X i < b) (hs : s = 1 ∨ s = -1) {Q : (ℕ → ℕ) → Prop}
    (h : ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD {x | s * x ∈ D} (fun x => f (s * x)) (fun i => s * X i) τ P →
      Q (lastIn r₀ r₁ (fun i => s * X i) P)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P → Q (endIn s r₀ r₁ X P) := by
  classical
  obtain ⟨τ, hτ, h⟩ := h
  rcases hs with rfl | rfl
  · refine ⟨τ, hτ, fun P hP => ?_⟩
    have h1 := h P (by simpa only [one_mul, ofPred_mem_eq] using hP)
    have h2 := funext (lastIn_image (r₀ := r₀) (r₁ := r₁) (s := 1) (X := X) P (g := id) (injOn_id _)
      fun e _ i => by simp only [one_mul, id])
    rw [Finset.image_id] at h2
    rwa [← h2]
  · refine ⟨τ / 2, half_pos hτ, fun P hP => ?_⟩
    obtain ⟨g, h1, h2, h3⟩ := flip_near hf hD hX hX' (half_pos hτ) hP
    rw [mul_div_cancel₀ _ two_ne_zero] at h3
    have h4 := h (P.image g) (by simpa only [neg_one_mul] using h3)
    rwa [funext (lastIn_image P h1 fun e he i => by simpa only [neg_one_mul] using h2 e he i)] at h4

/-- The reflection of the sample keeps the probabilities of all sets. -/
theorem samples_side (hf : Density f) (hs : s = 1 ∨ s = -1) (n : ℕ) (A : Set (Fin n → ℝ)) :
    samples f n {X | (fun i => s * X i) ∈ A} = samples (fun x => f (s * x)) n A := by
  rcases hs with rfl | rfl
  · simp only [one_mul]; rfl
  simp only [neg_one_mul]
  have := hf.prob
  have h1 : MeasurePreserving (Neg.neg : ℝ → ℝ) (law f) (law fun x => f (-x)) := by
    refine ⟨measurable_neg, ?_⟩
    ext B hB
    rw [Measure.map_apply measurable_neg hB, law, law, withDensity_apply _ (measurable_neg hB),
      withDensity_apply _ hB]
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hB
      (f := fun x => ENNReal.ofReal (f (-x))) (hf.meas.comp measurable_neg).ennreal_ofReal
    simpa only [neg_neg] using h2
  have : IsProbabilityMeasure (law fun x => f (-x)) := by
    rw [← h1.map_eq]
    infer_instance
  exact (measurePreserving_pi (fun _ : Fin n => law f) (fun _ => law fun x => f (-x))
    (fun _ => h1)).measure_preimage_equiv (f := MeasurableEquiv.piCongrRight fun _ =>
      MeasurableEquiv.neg ℝ) A

end TameBins.Sparse.Step
