module

public import CountClt.ShapeProb
public import CountClt.PointsLaw
import Mathlib.Tactic

/-! # A law that is changed outside a block

`shape_prob_unif` asks for a density between two positive bounds on all of [0,1]. Its event depends
on the data in one block only. So P may be replaced outside of the block by a uniform law
(`exists_patch`). The event, the mark and its probability stay the same (`shapeEvent_congr`,
`shapeMark_congr`, `block_law`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT

variable {P μ : Measure ℝ} {c d lo hi x y : ℝ}

theorem time_sub [IsProbabilityMeasure P] (h : x ≤ y) :
    lawTime P y - lawTime P x = P.real (Ioc x y) := by
  rw [lawTime, cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic h,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]

/-- **P on the block, uniform elsewhere.** -/
theorem exists_patch [IsProbabilityMeasure P] [NullSingletonClass P] (hc : 0 ≤ c) (hcd : c < d)
    (hd : d ≤ 1) (hlo : 0 < lo) (hs : d - c ≤ 1/2) (hm : hi*(d-c) ≤ 1/2)
    (h : ∀ x y, c ≤ x → x ≤ y → y ≤ d →
      lo*(y-x) ≤ P.real (Ioc x y) ∧ P.real (Ioc x y) ≤ hi*(y-x)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      Steady μ (min lo (1/2)) (max hi 2) ∧
      ∀ S, MeasurableSet S → S ⊆ Icc c d → μ.real S = P.real S := by
  set A := Ioc c d
  have hA : MeasurableSet A := measurableSet_Ioc
  have hP : P.real A ≤ 1/2 := (h c d le_rfl hcd.le le_rfl).2.trans hm
  set U := (volume : Measure ℝ).restrict (Ioc 0 1 \ A)
  have hsub : A ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hc hd
  have hUm : U.real univ = 1 - (d-c) := by
    rw [measureReal_restrict_apply_univ, measureReal_sdiff hsub hA, Real.volume_real_Ioc_of_le
      zero_le_one, Real.volume_real_Ioc_of_le hcd.le]
    ring
  set q := (1 - P.real A)/(1-(d-c)) with hq
  have hd1 : 0 < 1-(d-c) := by linarith
  have q0 : 1/2 ≤ q := by rw [hq, le_div_iff₀ hd1]; linarith
  have q1 : q ≤ 2 := by
    rw [hq, div_le_iff₀ hd1]; linarith [measureReal_nonneg (μ := P) (s := A)]
  have hq0 : 0 ≤ q := by linarith
  have : IsFiniteMeasure U := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono sdiff_subset).trans_lt (by simp)⟩
  set ν := P.restrict A + q.toNNReal • U with hν
  have hr (S : Set ℝ) (hS : MeasurableSet S) :
      ν.real S = P.real (S ∩ A) + q * volume.real (S ∩ (Ioc 0 1 \ A)) := by
    have e : ν.real S = (P.restrict A).real S + (q.toNNReal • U).real S :=
      measureReal_add_apply
    rw [e, measureReal_restrict_apply hS, measureReal_nnreal_smul_apply,
      measureReal_restrict_apply hS, Real.coe_toNNReal _ hq0]
  have hν1 : ν.real univ = 1 := by
    have e : volume.real (univ ∩ (Ioc 0 1 \ A)) = 1 - (d-c) := by
      rw [univ_inter, ← hUm, measureReal_restrict_apply_univ]
    rw [hr _ .univ, e, univ_inter, hq]; field_simp; ring
  have i1 : IsProbabilityMeasure ν := ⟨by
    rw [← ENNReal.toReal_eq_one_iff]; exact hν1⟩
  have i2 : NullSingletonClass ν := ⟨fun x => by
    rw [← measureReal_eq_zero_iff, hr _ (measurableSet_singleton x)]
    have e1 : P.real ({x} ∩ A) = 0 := by
      refine le_antisymm ((measureReal_mono inter_subset_left).trans ?_) measureReal_nonneg
      simp [measureReal_def]
    have e2 : volume.real ({x} ∩ (Ioc 0 1 \ A)) = 0 := by
      refine le_antisymm ((measureReal_mono inter_subset_left (by simp)).trans ?_)
        measureReal_nonneg
      simp [measureReal_def]
    rw [e1, e2]; ring⟩
  have key (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      min lo (1/2)*(y-x) ≤ ν.real (Ioc x y) ∧ ν.real (Ioc x y) ≤ max hi 2*(y-x) := by
    have e1 : Ioc x y ∩ (Ioc 0 1 \ A) = Ioc x y \ A := by
      rw [← inter_sdiff_assoc, inter_eq_left.mpr (Ioc_subset_Ioc hx hy)]
    have e2 : volume.real (Ioc x y ∩ A) + volume.real (Ioc x y \ A) = y - x := by
      rw [measureReal_inter_add_sdiff hA, Real.volume_real_Ioc_of_le hxy]
    have e3 : lo*volume.real (Ioc x y ∩ A) ≤ P.real (Ioc x y ∩ A) ∧
        P.real (Ioc x y ∩ A) ≤ hi*volume.real (Ioc x y ∩ A) := by
      rw [Ioc_inter_Ioc]
      rcases le_total (max x c) (min y d) with h1 | h1
      · rw [Real.volume_real_Ioc_of_le h1]
        exact h _ _ (le_max_right _ _) h1 (min_le_right _ _)
      · rw [Ioc_eq_empty h1.not_gt]; simp
    have p1 := measureReal_nonneg (μ := (volume:Measure ℝ)) (s := Ioc x y ∩ A)
    have p2 := measureReal_nonneg (μ := (volume:Measure ℝ)) (s := Ioc x y \ A)
    rw [hr _ measurableSet_Ioc, e1, ← e2, mul_add, mul_add]
    have g1 := mul_le_mul_of_nonneg_right (min_le_left lo (1/2)) p1
    have g2 := mul_le_mul_of_nonneg_right ((min_le_right lo (1/2)).trans q0) p2
    have g3 := mul_le_mul_of_nonneg_right (le_max_left hi 2) p1
    have g4 := mul_le_mul_of_nonneg_right (q1.trans (le_max_right hi 2)) p2
    exact ⟨by linarith [e3.1], by linarith [e3.2]⟩
  refine ⟨ν, i1, i2, ⟨by positivity, fun x y h1 h2 h3 => ?_, fun x y h1 h2 h3 => ?_⟩,
    fun S hS hSA => ?_⟩
  · rw [time_sub h2]; exact (key x y h1 h2 h3).1
  · rw [time_sub h2]; exact (key x y h1 h2 h3).2
  · have e0 (ρ : Measure ℝ) [NullSingletonClass ρ] : ρ.real S = ρ.real (S \ {c}) :=
      (measureReal_congr (sdiff_null_ae_eq_self (measure_singleton c))).symm
    have hSA' : S \ {c} ⊆ A := fun z hz =>
      ⟨(hSA hz.1).1.lt_of_ne fun h => hz.2 h.symm, (hSA hz.1).2⟩
    have e : (S \ {c}) ∩ (Ioc 0 1 \ A) = ∅ := by
      ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun hz => hz.2.2 (hSA' hz.1)
    rw [e0 ν, e0 P, hr _ (hS.diff (measurableSet_singleton c)), e, inter_eq_left.mpr hSA']; simp

/-! ### The shape depends on the increments in the block only -/

section congr
variable {F F' g : ℝ → ℝ} {δ T Λ C₁ M ρ γ b t R : ℝ} {n : ℕ} {w : Batch} {J : Set ℝ}

theorem isMark_law (hJ : J ⊆ Ico c d) (h : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, F y - F x = F' y - F' x) :
    IsMark F g δ n T c d J w x ↔ IsMark F' g δ n T c d J w x := by
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  have hx' := Ico_subset_Icc_self (hJ hx)
  refine and_congr (forall_congr' fun y => forall_congr' fun h1 => forall_congr' fun h2 => ?_)
    (forall_congr' fun y => forall_congr' fun h1 => forall_congr' fun h2 => ?_)
  · rw [h x hx' y ⟨hx'.1.trans h1, h2.le⟩]
  · rw [h y ⟨h1, h2.trans hx'.2⟩ x hx']

theorem strip_sub (hT : 0 < T) (hb : b ≤ T*(d-c)) (hb0 : 0 < b) :
    strip T c d (min (1/2) (b/8)) ⊆ Ico c d := fun x hx => by
  have h1 : min (1/2) (b/8) ≤ b/8 := min_le_right _ _
  have h2 : min (1/2) (b/8)/T ≤ (d-c)/8 := by rw [div_le_iff₀ hT]; linarith
  have h3 : 0 < d-c := by by_contra! h; nlinarith
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem shapeEvent_congr (hn : 0 < n) (hb0 : 0 < b) (hB : IsBlock n b c d)
    (h : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, F y - F x = F' y - F' x) :
    shapeEvent F Λ C₁ M ρ γ b n c d = shapeEvent F' Λ C₁ M ρ γ b n c d := by
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  ext w
  exact exists_congr fun x => isMark_law (strip_sub hT hB.2.2.1 hb0) h

theorem shapeMark_congr (hn : 0 < n) (hb0 : 0 < b) (hB : IsBlock n b c d)
    (h : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, F y - F x = F' y - F' x) :
    shapeMark F Λ C₁ M ρ γ b n c d w = shapeMark F' Λ C₁ M ρ γ b n c d w := by
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  unfold shapeMark
  congr 1; ext x
  exact isMark_law (strip_sub hT hB.2.2.1 hb0) h

theorem path_law (h : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, F y - F x = F' y - F' x) (hx : x ∈ Icc c d)
    (ht : x + t/T ∈ Icc c d) : pathL F Λ n T w x t = pathL F' Λ n T w x t ∧
      pathU F Λ n T w x t = pathU F' Λ n T w x t := by
  have h1 := h x hx _ ht
  constructor
  · unfold pathL compL
    congr 2; linear_combination -(n:ℝ)*h1
  · unfold pathU compU compL
    congr 2; linear_combination -(n:ℝ)*h1

end congr

/-- **The law of the data in the block.** -/
theorem block_law [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) (h : ∀ S, MeasurableSet S → S ⊆ A → μ.real S = P.real S) (r : ℝ≥0)
    {E : Set Batch} (hE : MeasurableSet[countField A] E) :
    poissonSample μ r E = poissonSample P r E :=
  move_law μ P r r (φ := id) measurable_id hA (fun S h1 h2 => by rw [h S h1 h2, preimage_id]) hE

end OracleCount.VarRough
