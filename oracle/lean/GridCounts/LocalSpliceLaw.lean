module
public import GridCounts.LocalSplice
import Mathlib.Tactic

/-! # Exact replacement by independent outside observations

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Each spliced
coordinate retains its original law. The outside draws almost surely
contribute no points to the local record.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable (P : Measure ℝ) [IsProbabilityMeasure P] {A : Set ℝ}

theorem splice_one_preserving (ha : MeasurableSet A) (hp : P.real A < 1) :
    MeasurePreserving (fun z : ℝ × ℝ => if z.1 ∈ A then z.1 else z.2)
      (P.prod (outsideLaw P A)) P := by
  have := outside_probability P ha hp
  let f := fun z : ℝ × ℝ => if z.1 ∈ A then z.1 else z.2
  have hm : Measurable f := Measurable.ite (measurable_fst ha) measurable_fst measurable_snd
  refine ⟨hm,?_⟩
  ext S hS
  have he : f ⁻¹' S = ((S ∩ A) ×ˢ univ) ∪ (Aᶜ ×ˢ S) := by
    ext z
    by_cases hz : z.1 ∈ A <;> simp [f,hz]
  have hd : Disjoint ((S ∩ A) ×ˢ (univ : Set ℝ)) (Aᶜ ×ˢ S) :=
    disjoint_left.mpr fun _ h h' => h'.1 h.1.2
  rw [Measure.map_apply hm hS,he,measure_union hd (ha.compl.prod hS),
    Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,
    outsideLaw,smul_apply,smul_eq_mul,Measure.restrict_apply hS,← mul_assoc,
    ENNReal.mul_inv_cancel (outside_ne_zero P ha hp) (measure_ne_top _ _),one_mul,← sdiff_eq]
  exact measure_inter_add_sdiff S ha

theorem splice_preserving (ha : MeasurableSet A) (hp : P.real A < 1) (n : ℕ) :
    MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) => splice A z.1 z.2)
      ((iidLaw P n).prod (iidLaw (outsideLaw P A) n)) (iidLaw P n) := by
  have := outside_probability P ha hp
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => P) (fun _ => outsideLaw P A)
  have hm := measurePreserving_pi (fun _ : Fin n => P.prod (outsideLaw P A)) (fun _ => P)
    (f := fun _ z => if z.1 ∈ A then z.1 else z.2) (fun _ => splice_one_preserving P ha hp)
  exact hm.comp he.symm

theorem localRecord_splice {n : ℕ} (X Y : Fin n → ℝ) (hy : ∀ i, Y i ∉ A) :
    localRecord A (draw n (splice A X Y)) = localRecord A (draw n X) := by
  funext S
  unfold localRecord countIn draw
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : X i ∈ A
  · simp [splice,hx]
  · simp [splice,hx,hy i]

theorem splice_record (ha : MeasurableSet A) (hp : P.real A < 1) (n : ℕ) :
    ∀ᵐ z ∂(iidLaw P n).prod (iidLaw (outsideLaw P A) n),
      localRecord A (draw n (splice A z.1 z.2)) = localRecord A (draw n z.1) := by
  have := outside_probability P ha hp
  have hy : ∀ᵐ Y ∂iidLaw (outsideLaw P A) n, ∀ i, Y i ∉ A :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => outsideLaw P A) i).quasiMeasurePreserving.ae
        (outside_ae P ha)
  filter_upwards [(measurePreserving_snd (μ := iidLaw P n)).quasiMeasurePreserving.ae hy] with z hz
  exact localRecord_splice z.1 z.2 hz

end OracleCount.GridCone
