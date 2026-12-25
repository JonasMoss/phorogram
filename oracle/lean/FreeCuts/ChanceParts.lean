module

public import FreeCuts.ChanceDaniels
public import FreeCuts.ChanceClose

/-!
# Four independent parts

The observations with index in `S` lie in an interval of length `w`, and Daniels' condition holds at
one end of it. For disjoint `S` these events are independent, and each has at least one fifth of the
probability of the interval condition alone.
-/

open MeasureTheory Set ProbabilityTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ}

/-- The observations in `S` lie in the interval `0 < φ < w`, and none of the intervals `0 < φ ≤ s`
contains more than `5/4` times the expected number of them. Here `φ` is the distance to one end. -/
def dan (φ : ℝ → ℝ) (w : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {U | (∀ i ∈ S, φ (U i) ∈ Ioo 0 w) ∧
    ∀ i ∈ S, 4 * w * (S.filter fun j => φ (U j) ≤ φ (U i)).card ≤ 5 * S.card * φ (U i)}

theorem measurableSet_dan' {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ S, Measurable (g i)) (w : ℝ) :
    MeasurableSet {x | (∀ i ∈ S, g i x ∈ Ioo 0 w) ∧
      ∀ i ∈ S, 4 * w * (S.filter fun j => g j x ≤ g i x).card ≤ 5 * S.card * g i x} := by
  have : {x | (∀ i ∈ S, g i x ∈ Ioo 0 w) ∧
      ∀ i ∈ S, 4 * w * (S.filter fun j => g j x ≤ g i x).card ≤ 5 * S.card * g i x} =
      (⋂ i ∈ S, g i ⁻¹' Ioo 0 w) ∩
      ⋂ i ∈ S, {x | 4 * w * (S.filter fun j => g j x ≤ g i x).card ≤ 5 * S.card * g i x} := by
    ext x; simp
  rw [this]
  exact (Finset.measurableSet_biInter _ fun i hi => hg i hi measurableSet_Ioo).inter
    (Finset.measurableSet_biInter _ fun i hi =>
      measurableSet_le ((measurable_rank S hg hi).const_mul _) ((hg i hi).const_mul _))

/-- The events that depend only on the observations with index in `S`. -/
@[instance_reducible]
def coords (S : Finset (Fin n)) : MeasurableSpace (Fin n → ℝ) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun U => U i) inferInstance

theorem coords_mono {S T : Finset (Fin n)} (h : S ⊆ T) : coords S ≤ coords T :=
  biSup_mono fun _ hi => h hi

theorem coords_le (S : Finset (Fin n)) : coords S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem measurableSet_dan {φ : ℝ → ℝ} (hφ : Measurable φ) (w : ℝ) (S : Finset (Fin n)) :
    MeasurableSet[coords S] (dan φ w S) := by
  refine @measurableSet_dan' _ _ (coords S) S (fun i U => φ (U i)) (fun i hi => ?_) w
  refine hφ.comp ?_
  exact measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun i (_ : i ∈ S) =>
      MeasurableSpace.comap (fun U : Fin n → ℝ => U i) inferInstance) i hi)

/-- Events for disjoint groups of observations are independent. -/
theorem unif_inter {S T : Finset (Fin n)} (h : Disjoint S T) {P Q : Set (Fin n → ℝ)}
    (hP : MeasurableSet[coords S] P) (hQ : MeasurableSet[coords T] Q) :
    unif n (P ∩ Q) = unif n P * unif n Q := by
  have h1 : iIndepFun (fun (i : Fin n) (U : Fin n → ℝ) => U i) (unif n) :=
    iIndepFun_pi (μ := fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h2 := indep_iSup_of_disjoint (S := (S : Set (Fin n))) (T := T)
    (fun i => (measurable_pi_apply i).comap_le) h1.iIndep (Finset.disjoint_coe.mpr h)
  exact (Indep_iff _ _ _).mp h2 P Q hP hQ

/-- Daniels' theorem for the observations with index in `S`. -/
theorem unif_dan_ge {φ : ℝ → ℝ} (hφ : MeasurePreserving φ volume volume) {w : ℝ} (hw : 0 ≤ w)
    (h01 : ∀ x, φ x ∈ Ioo 0 w → x ∈ Icc (0 : ℝ) 1) (S : Finset (Fin n)) :
    ENNReal.ofReal (w ^ S.card / 5) ≤ unif n (dan φ w S) := by
  let e := S.orderEmbOfFin rfl
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let D : Set (Fin S.card → ℝ) := {u | (∀ i, u i ∈ Ioo 0 w) ∧
      ∀ i, 4 * w * (Finset.univ.filter fun j => u j ≤ u i).card ≤ 5 * S.card * u i}
  have hD : MeasurableSet D := by
    have := measurableSet_dan' (Finset.univ : Finset (Fin S.card))
      (g := fun i (u : Fin S.card → ℝ) => u i) (fun i _ => measurable_pi_apply i) w
    simpa [D] using this
  have hm (i : Fin n) : Measurable fun U : Fin n → ℝ => φ (U i) :=
    hφ.measurable.comp (measurable_pi_apply i)
  have hi : iIndepFun (fun i (U : Fin n → ℝ) => φ (U (e i))) (unif n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => φ)
      fun _ => hφ.measurable.aemeasurable).precomp e.injective
  have hmap : (unif n).map (fun U i => φ (U (e i))) = Measure.pi fun _ => ν.map φ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm (e i)).aemeasurable).mp hi]
    congr 1; funext i
    have := (measurePreserving_eval (fun _ : Fin n => ν) (e i)).map_eq
    conv_rhs => rw [← this, Measure.map_map hφ.measurable (measurable_pi_apply _)]
    rfl
  have hres : (ν.map φ).restrict (Ioo 0 w) = volume.restrict (Ioo 0 w) := by
    rw [Measure.restrict_map hφ.measurable measurableSet_Ioo,
      Measure.restrict_restrict (hφ.measurable measurableSet_Ioo),
      inter_eq_left.mpr (fun x hx => h01 x hx), ← Measure.restrict_map hφ.measurable
      measurableSet_Ioo, hφ.map_eq]
  have hsub : D ⊆ univ.pi fun _ => Ioo 0 w := fun u hu i _ => hu.1 i
  have hvol : Measure.pi (fun _ => ν.map φ) D = volume D := by
    rw [← Measure.restrict_eq_self _ hsub, Measure.restrict_pi_pi, ← Measure.restrict_eq_self
      volume hsub, volume_pi, Measure.restrict_pi_pi]
    simp only [hres]
  have hpre : (fun (U : Fin n → ℝ) i => φ (U (e i))) ⁻¹' D ⊆ dan φ w S := by
    rintro U ⟨h1, h2⟩
    have hs (i) (hi : i ∈ S) : ∃ k, e k = i := by
      have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨k, rfl⟩ := hs i hi; exact h1 k
    · obtain ⟨k, rfl⟩ := hs i hi
      refine le_trans (le_of_eq ?_) (h2 k)
      congr 2
      have : (S.filter fun j => φ (U j) ≤ φ (U (e k))) =
          (Finset.univ.filter fun j => φ (U (e j)) ≤ φ (U (e k))).map e.toEmbedding := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hj'⟩
          obtain ⟨l, rfl⟩ := hs j hj
          exact ⟨l, hj', rfl⟩
        · rintro ⟨l, hl, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem S rfl l, hl⟩
      rw [this, Finset.card_map]
  calc _ ≤ volume D := volume_five_fourths hw
    _ = (unif n).map (fun U i => φ (U (e i))) D := by rw [hmap, hvol]
    _ = unif n ((fun U i => φ (U (e i))) ⁻¹' D) :=
        Measure.map_apply (measurable_pi_iff.mpr fun i => hm (e i)) hD
    _ ≤ _ := measure_mono hpre

theorem preserving_right (e : ℝ) : MeasurePreserving (fun x : ℝ => x - e) volume volume :=
  measurePreserving_sub_right volume e

theorem preserving_left (e : ℝ) : MeasurePreserving (fun x : ℝ => e - x) volume volume :=
  Measure.measurePreserving_sub_left volume e

/-- The place `α + (i/c)(β-α)`. -/
def cutPlace (α β : ℝ) (i c : ℕ) : ℝ := α + (i : ℝ) / c * (β - α)

/-- The observations in `T` lie in `(α,β)`, those in `S` to the left of `z` and the others to the
right. The observations in `A` lie to the left of `α`, the rest to the right of `β`. The four
conditions of Daniels hold at `α` and at `β`, on both sides. -/
def parts (α β : ℝ) (T S A : Finset (Fin n)) : Set (Fin n → ℝ) :=
  (dan (fun x => x - α) (cutPlace α β S.card T.card - α) S ∩
    dan (fun x => β - x) (β - cutPlace α β S.card T.card) (T \ S)) ∩
  (dan (fun x => α - x) α A ∩ dan (fun x => x - β) (1 - β) (Tᶜ \ A))

theorem measurableSet_parts (α β : ℝ) (T S A : Finset (Fin n)) :
    MeasurableSet (parts α β T S A) :=
  (((coords_le _ _ (measurableSet_dan (by fun_prop) _ _)).inter
    (coords_le _ _ (measurableSet_dan (by fun_prop) _ _))).inter
    ((coords_le _ _ (measurableSet_dan (by fun_prop) _ _)).inter
    (coords_le _ _ (measurableSet_dan (by fun_prop) _ _))))

/-- **Four independent parts.** The four conditions cost a factor of at most `5⁴`. -/
theorem unif_parts_ge {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {T S A : Finset (Fin n)}
    (hS : S ⊆ T) (hA : A ⊆ Tᶜ) :
    ENNReal.ofReal (1 / 625 * (((β - α) ^ T.card * (((S.card : ℝ) / T.card) ^ S.card *
      (1 - (S.card : ℝ) / T.card) ^ (T.card - S.card))) *
      (α ^ A.card * (1 - β) ^ (Tᶜ.card - A.card)))) ≤ unif n (parts α β T S A) := by
  set z := cutPlace α β S.card T.card with hz
  have hr0 : 0 ≤ (S.card : ℝ) / T.card := by positivity
  have hr1 : (S.card : ℝ) / T.card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card hS) (by positivity)
  have hz1 : z - α = (S.card : ℝ) / T.card * (β - α) := by rw [hz, cutPlace]; ring
  have hz2 : β - z = (1 - (S.card : ℝ) / T.card) * (β - α) := by rw [hz, cutPlace]; ring
  have hq : 0 < β - α := sub_pos.mpr hαβ
  have hz3 : 0 ≤ z - α := by rw [hz1]; positivity
  have hz4 : 0 ≤ β - z := by rw [hz2]; exact mul_nonneg (by linarith) hq.le
  have d1 : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have d2 : Disjoint A (Tᶜ \ A) := Finset.disjoint_sdiff
  have m1 := measurableSet_dan (n := n) (φ := fun x => x - α) (by fun_prop) (z - α) S
  have m2 := measurableSet_dan (n := n) (φ := fun x => β - x) (by fun_prop) (β - z) (T \ S)
  have m3 := measurableSet_dan (n := n) (φ := fun x => α - x) (by fun_prop) α A
  have m4 := measurableSet_dan (n := n) (φ := fun x => x - β) (by fun_prop) (1 - β) (Tᶜ \ A)
  have p1 := unif_dan_ge (preserving_right α) hz3
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) S
  have p2 := unif_dan_ge (preserving_left β) hz4
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) (T \ S)
  have p3 := unif_dan_ge (preserving_left α) hα
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) A
  have p4 := unif_dan_ge (preserving_right β) (w := 1 - β) (by linarith)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Tᶜ \ A)
  have i12 := unif_inter d1 m1 m2
  have i34 := unif_inter d2 m3 m4
  have i := unif_inter (S := T) (T := Tᶜ) disjoint_compl_right
    (@MeasurableSet.inter _ (coords T) _ _ (coords_mono hS _ m1)
      (coords_mono Finset.sdiff_subset _ m2))
    (@MeasurableSet.inter _ (coords Tᶜ) _ _ (coords_mono hA _ m3)
      (coords_mono Finset.sdiff_subset _ m4))
  rw [parts, i, i12, i34]
  refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' p1 p2) (mul_le_mul' p3 p4))
  have h1b : 0 ≤ 1 - β := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hz1, hz2, Finset.card_sdiff_of_subset hS, Finset.card_sdiff_of_subset hA, mul_pow, mul_pow]
  have : (β - α) ^ T.card = (β - α) ^ S.card * (β - α) ^ (T.card - S.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.card_le_card hS)]
  rw [this]; ring

end FreeCuts
