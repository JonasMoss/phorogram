module

public import CountClt.Field
public import CountClt.Efron
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-! # The Poisson model as a product over blocks

Take one independent Poisson sample for each block, and keep from the sample i the points in the
block i only. All statistics of the data in the blocks have the same law as for one sample. So the
data in one block can be drawn again, and the inequality of Efron and Stein holds for blocks. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {ι : Type*} [Fintype ι] {A : ι → Set ℝ}

open scoped Classical in
/-- The points of the sample i in A i, for all i, as one configuration. -/
def glue (A : ι → Set ℝ) (ω : ι → Batch) : Batch :=
  ⟨Fintype.card (Σ i, {j : Fin (ω i).1 // (ω i).2 j ∈ A i}), fun l =>
    let p := (Fintype.equivFin (Σ i, {j : Fin (ω i).1 // (ω i).2 j ∈ A i})).symm l
    (ω p.1).2 p.2⟩

theorem countIn_glue (S : Set ℝ) (ω : ι → Batch) :
    countIn S (glue A ω) = ∑ i, countIn (S ∩ A i) (ω i) := by
  classical
  let J := Σ i, {j : Fin (ω i).1 // (ω i).2 j ∈ A i}
  have h1 : countIn S (glue A ω) = ∑ p : J, if (ω p.1).2 p.2 ∈ S then 1 else 0 := by
    rw [countIn]
    exact Equiv.sum_comp (Fintype.equivFin J).symm
      (fun p : J => if (ω p.1).2 p.2 ∈ S then (1:ℕ) else 0)
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∑ j ∈ Finset.univ.filter fun j => (ω i).2 j ∈ A i,
      (if (ω i).2 j ∈ S then (1:ℕ) else 0) =
      ∑ j : {j // (ω i).2 j ∈ A i}, if (ω i).2 j ∈ S then 1 else 0 :=
    Finset.sum_subtype _ (by simp) _
  refine h2.symm.trans ?_
  rw [countIn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : (ω i).2 j ∈ S <;> by_cases h2 : (ω i).2 j ∈ A i <;> simp [h1, h2]

/-- Counts outside block i do not change when the data in block i are drawn again. -/
theorem countIn_glue_update [DecidableEq ι] {S : Set ℝ} (ω : ι → Batch) (i : ι) (v : Batch)
    (h : Disjoint S (A i)) :
    countIn S (glue A (Function.update ω i v)) = countIn S (glue A ω) := by
  rw [countIn_glue, countIn_glue]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [disjoint_iff_inter_eq_empty.mp h, countIn]
  · rw [Function.update_of_ne hj]

/-- Statistics of the data outside block i do not change either. -/
theorem glue_update_congr [DecidableEq ι] {T : Set ℝ} {Φ : Batch → ℝ}
    (hΦ : Measurable[countField T] Φ) (ω : ι → Batch) (i : ι) (v : Batch)
    (h : Disjoint T (A i)) : Φ (glue A (Function.update ω i v)) = Φ (glue A ω) :=
  field_congr hΦ fun _ _ hST => countIn_glue_update ω i v (h.mono_left hST)

theorem countIn_split (hd : Pairwise fun i j => Disjoint (A i) (A j)) {S : Set ℝ}
    (hS : S ⊆ ⋃ i, A i) (w : Batch) : countIn S w = ∑ i, countIn (S ∩ A i) w := by
  classical
  simp only [countIn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hS h)
    refine ((Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => ?_).trans ?_).symm
    · exact ite_eq_right fun h' => disjoint_left.mp (hd hk) h'.2 hi
    · exact ite_eq_left ⟨h, hi⟩
  · exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun h' => h h'.1).symm

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)

theorem measurable_glue (hA : ∀ i, MeasurableSet (A i)) (T : Set ℝ) :
    @Measurable _ _ _ (countField T) (glue A) := by
  refine measurable_comap_iff.mpr (Measurable.of_eval fun S => ?_)
  have e : (fun ω => countIn S.1 (glue A ω)) = fun ω => ∑ i, countIn (S.1 ∩ A i) (ω i) :=
    funext fun ω => countIn_glue S.1 ω
  change Measurable fun ω => countIn S.1 (glue A ω)
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_countIn (S.2.1.inter (hA i))).comp (measurable_pi_apply i)

/-- **The Poisson model is a product over blocks**, for all events that depend on the data in the
blocks. -/
theorem glue_law (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    {E : Set Batch} (hE : MeasurableSet[countField (⋃ i, A i)] E) :
    Measure.pi (fun _ : ι => poissonSample μ r) (glue A ⁻¹' E) = poissonSample μ r E := by
  classical
  set P := poissonSample μ r
  let κ := {S : Set ℝ // MeasurableSet S ∧ S ⊆ ⋃ i, A i}
  let F (w : Batch) (S : κ) : ℕ := countIn S.1 w
  let G (i : ι) (w : Batch) (S : κ) : ℕ := countIn (S.1 ∩ A i) w
  let H (g : ι → κ → ℕ) (S : κ) : ℕ := ∑ i, g i S
  have hG (i) : Measurable (G i) :=
    Measurable.of_eval fun S => measurable_countIn (S.2.1.inter (hA i))
  have hF : Measurable F := Measurable.of_eval fun S => measurable_countIn S.2.1
  have hH : Measurable H := Measurable.of_eval fun S => Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply S).comp (measurable_pi_apply i)
  have hind : iIndepFun G P := independent_regions μ r (A := A) (S := fun i (S : κ) => S.1 ∩ A i)
    hd (fun i S => S.2.1.inter (hA i)) fun i S => inter_subset_right
  have h1 : P.map (fun w i => G i w) = Measure.pi fun i => P.map (G i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hG i).aemeasurable).mp hind
  have h2 : (Measure.pi fun _ : ι => P).map (fun ω i => G i (ω i)) =
      Measure.pi fun i => P.map (G i) :=
    Measure.pi_map_pi fun i => (hG i).aemeasurable
  have e1 : F = H ∘ fun w i => G i w :=
    funext fun w => funext fun S => countIn_split hd S.2.2 w
  have e2 : F ∘ glue A = H ∘ fun ω i => G i (ω i) :=
    funext fun ω => funext fun S => countIn_glue S.1 ω
  have m1 : Measurable fun w i => G i w := Measurable.of_eval hG
  have m2 : Measurable fun (ω : ι → Batch) i => G i (ω i) :=
    Measurable.of_eval fun i => (hG i).comp (measurable_pi_apply i)
  obtain ⟨D, hD, rfl⟩ := hE
  change Measure.pi _ ((F ∘ glue A) ⁻¹' D) = P (F ⁻¹' D)
  rw [e2, ← Measure.map_apply (hH.comp m2) hD, ← Measure.map_apply hF hD, e1,
    ← Measure.map_map hH m2, ← Measure.map_map hH m1, h1, h2]

/-- Statistics of the data in the blocks have the same law in both models. -/
theorem glue_map (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    {α : Type*} [MeasurableSpace α] {Φ : Batch → α} (hΦ : Measurable[countField (⋃ i, A i)] Φ) :
    (Measure.pi fun _ : ι => poissonSample μ r).map (Φ ∘ glue A) = (poissonSample μ r).map Φ := by
  ext E hE
  have hm : Measurable (Φ ∘ glue A) := @Measurable.comp _ _ _ _ (countField _) _ _ _ hΦ
    (measurable_glue hA _)
  rw [Measure.map_apply hm hE, Measure.map_apply (hΦ.mono (countField_le _) le_rfl) hE,
    preimage_comp]
  exact glue_law μ r hA hd (hΦ hE)

/-- **Efron and Stein for blocks of the Poisson model.** -/
theorem efron_stein_blocks [DecidableEq ι] (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {Φ : Batch → ℝ}
    (hΦ : Measurable[countField (⋃ i, A i)] Φ) (h2 : MemLp Φ 2 (poissonSample μ r)) :
    Var[Φ; poissonSample μ r] ≤ ∑ i, (1/2) *
      ∫ p, (Φ (glue A p.1) - Φ (glue A (Function.update p.1 i (p.2 i))))^2
        ∂((Measure.pi fun _ : ι => poissonSample μ r).prod
          (Measure.pi fun _ : ι => poissonSample μ r)) := by
  have hm : Measurable (Φ ∘ glue A) := @Measurable.comp _ _ _ _ (countField _) _ _ _ hΦ
    (measurable_glue hA _)
  have hm' : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  have h1 := glue_map μ r hA hd hΦ
  have hid : IdentDistrib (Φ ∘ glue A) Φ (Measure.pi fun _ : ι => poissonSample μ r)
      (poissonSample μ r) := ⟨hm.aemeasurable, hm'.aemeasurable, h1⟩
  rw [← hid.variance_eq]
  exact efron_stein (fun _ : ι => poissonSample μ r) (hid.memLp_iff.mpr h2)

end OracleCount.CLT
