module

public import StringLines.Faces
public import StringSlope.Gaps
import Mathlib.Tactic

/-! # The mean number of faces in a sample

y is a sorted sample, its observations in [u,v] are p, …, q, and the density is constant on [u,v].
`face_region`: the mean number of faces of the convex minorant of these observations, with a mean
gap in A, is at most the sum over j of 1/j times the probability that the mean of the first j gaps
is in A. The gaps are in random order (`shuffle_pres`), so this follows from `face_count`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope

variable {n : ℕ} {A : Set ℝ} {s : ℝ}

/-- The number of faces between the observations p and q with a mean of s·gap in A. -/
def sampleFaces (s : ℝ) (A : Set ℝ) (p q : ℕ) (y : Fin n → ℝ) : ℕ :=
  faceNum (fun r => s * gaps y r) A (labels n p q)

/-- The mean of s·gap over the first j gaps after the observation p is in A. -/
def FirstGaps (s : ℝ) (A : Set ℝ) (p q j : ℕ) (y : Fin n → ℝ) : Prop :=
  mean (fun r => s * gaps y r) ((labels n p q).take j) ∈ A

theorem mean_measurable (s : ℝ) (b : List (Fin n)) :
    Measurable fun y : Fin n → ℝ => mean (fun r => s * gaps y r) b :=
  (wt_gaps_measurable s b).div_const _

theorem firstGaps_measurable (s : ℝ) (hA : MeasurableSet A) (p q j : ℕ) :
    MeasurableSet {y : Fin n → ℝ | FirstGaps s A p q j y} := mean_measurable s _ hA

theorem face_measurable (s : ℝ) (p : List (Fin n) × List (Fin n) × List (Fin n)) :
    MeasurableSet {y : Fin n → ℝ | Face (fun r => s * gaps y r) p} := by
  have hw := wt_gaps_measurable (n := n) s
  have hm := mean_measurable (n := n) s
  have hl (i : ℕ) : Measurable fun y : Fin n → ℝ =>
      lift (fun r => s * gaps y r) (mean (fun r => s * gaps y r) p.2.1) (p.1 ++ p.2.2) i :=
    (hw _).sub ((hm _).const_mul _)
  simp only [Face, Good, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.const _) ?_) ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (hw _) ((hm _).const_mul _)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (hl _) (hl _)

/-- The cuts of a list into three parts. -/
theorem splits_finite {α : Type*} (l : List α) :
    {p : List α × List α × List α | p.1 ++ p.2.1 ++ p.2.2 = l}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p => (p.1.length, p.2.1.length))
    (((Set.finite_Iic l.length).prod (Set.finite_Iic l.length)).subset ?_) ?_
  · rintro _ ⟨p, rfl, rfl⟩
    simp only [mem_prod, mem_Iic, List.length_append]; omega
  · rintro ⟨a, b, c⟩ hp ⟨a', b', c'⟩ hq e
    simp only [Prod.mk.injEq] at e
    have h := (show a ++ b ++ c = l from hp).trans (show a' ++ b' ++ c' = l from hq).symm
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨e1, e2⟩ := List.append_inj h e.1
    obtain ⟨e3, e4⟩ := List.append_inj e2 e.2
    rw [e1, e3, e4]

open Classical in
theorem sampleFaces_eq (s : ℝ) (A : Set ℝ) (p q : ℕ) (y : Fin n → ℝ) : sampleFaces s A p q y =
    ∑ c ∈ (splits_finite (labels n p q)).toFinset,
      if Face (fun r => s * gaps y r) c ∧ mean (fun r => s * gaps y r) c.2.1 ∈ A then 1 else 0 := by
  rw [← Finset.card_filter, sampleFaces, faceNum, ← Set.ncard_coe_finset]
  congr 1; ext c; simp

theorem sampleFaces_measurable (s : ℝ) (hA : MeasurableSet A) (p q : ℕ) :
    Measurable fun y : Fin n → ℝ => (sampleFaces s A p q y : ℝ≥0∞) := by
  classical
  simp only [sampleFaces_eq, Nat.cast_sum]
  refine Finset.measurable_fun_sum _ fun c _ => ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Measurable.ite ((face_measurable s c).inter (mean_measurable s _ hA)) measurable_const
    measurable_const

/-! ### Permuted gaps -/

theorem labels_map_perm {p q : ℕ} {π : Equiv.Perm (Fin n)} (hπ : Inner p q π) :
    ((labels n p q).map π).Perm (labels n p q) := by
  have hU := labels_nodup n p q
  refine (List.perm_ext_iff_of_nodup (hU.map π.injective) hU).mpr fun r => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact hπ.mem.mpr ha
  · intro hr; exact ⟨π.symm r, hπ.mem.mp (by simpa using hr), by simp⟩

/-- The inner permutations are the orderings of the labels. -/
theorem inner_bij (p q : ℕ) [DecidablePred fun π : Equiv.Perm (Fin n) => Inner p q π]
    (φ : List (Fin n) → ℝ) :
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Inner p q π), φ ((labels n p q).map π) =
      ∑ l ∈ (labels n p q).permutations.toFinset, φ l := by
  set U := labels n p q
  have hU : U.Nodup := labels_nodup n p q
  set G := Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π
  have hinj : ∀ π ∈ G, ∀ π' ∈ G, U.map π = U.map π' → π = π' := by
    intro π h1 π' h2 e
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    ext1 r
    by_cases hr : r ∈ U
    · exact List.map_inj_left.mp e r hr
    · rw [h1' r hr, h2' r hr]
  have hcard : G.card = U.length.factorial := by
    have h1 : G.card = Fintype.card (Equiv.Perm {r // r ∈ U}) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ((Equiv.subtypeEquivRight fun π => ?_).trans
        (Equiv.Perm.subtypeEquivSubtypePerm fun r => r ∈ U).symm)
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [h1, Fintype.card_perm]
    congr 1
    rw [Fintype.card_of_subtype U.toFinset (fun r => List.mem_toFinset),
      List.toFinset_card_of_nodup hU]
  have himg : G.image (fun π : Equiv.Perm (Fin n) => U.map π) = U.permutations.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) ?_
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hl
      simpa using labels_map_perm (Finset.mem_filter.mp hπ).2
    · rw [Finset.card_image_of_injOn fun π h1 π' h2 => hinj π h1 π' h2, hcard,
        List.toFinset_card_of_nodup (List.nodup_permutations U hU), List.length_permutations]
  rw [← himg, Finset.sum_image fun π h1 π' h2 => hinj π h1 π' h2]

theorem wt_shuffle (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (b : List (Fin n)) :
    wt (fun r => s * gaps (shuffle π y) r) b = wt (fun r => s * gaps y r) (b.map π) := by
  rw [gaps_shuffle]; simp [wt, Function.comp_def]

theorem mean_shuffle (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (b : List (Fin n)) :
    mean (fun r => s * gaps (shuffle π y) r) b = mean (fun r => s * gaps y r) (b.map π) := by
  rw [mean, wt_shuffle, mean, List.length_map]

theorem face_shuffle (y : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (c : List (Fin n) × List (Fin n) × List (Fin n)) :
    Face (fun r => s * gaps (shuffle π y) r) c ↔
      Face (fun r => s * gaps y r) (c.1.map π, c.2.1.map π, c.2.2.map π) := by
  simp only [Face, Good, lift, mean_shuffle, wt_shuffle, List.map_take, List.map_append,
    List.length_map, List.length_append, ne_eq, List.map_eq_nil_iff]

theorem sampleFaces_shuffle (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (p q : ℕ) :
    sampleFaces s A p q (shuffle π y) =
      faceNum (fun r => s * gaps y r) A ((labels n p q).map π) := by
  rw [sampleFaces, faceNum, faceNum]
  have hi : Function.Injective (List.map π) := List.map_injective_iff.mpr π.injective
  refine Set.ncard_congr (fun c _ => (c.1.map π, c.2.1.map π, c.2.2.map π)) ?_ ?_ ?_
  · rintro c ⟨h1, h2, h3⟩
    refine ⟨by rw [← h1]; simp, (face_shuffle y π c).mp h2, ?_⟩
    rw [mean_shuffle] at h3; exact h3
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ e
    simp only [Prod.mk.injEq] at e
    rw [hi e.1, hi e.2.1, hi e.2.2]
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    have hs (l : List (Fin n)) : (l.map π.symm).map π = l := by simp [Function.comp_def]
    refine ⟨(a.map π.symm, b.map π.symm, c.map π.symm), ⟨hi ?_, ?_, ?_⟩, ?_⟩
    · simp only [List.map_append, hs]; exact h1
    · rw [face_shuffle]; simp only [hs]; exact h2
    · simp only [mean_shuffle, hs]; exact h3
    · simp only [hs]

/-- **The mean number of faces where the density is constant.** -/
theorem face_region {u v : ℝ} (hs : s ≠ 0) (hA : MeasurableSet A) {g : ℝ → ℝ≥0∞}
    (hgm : Measurable g) {c : ℝ≥0∞} (hc : ∀ x ∈ Icc u v, g x = c) (p q : ℕ)
    (hR : MeasurableSet (region n (Icc u v) p q)) :
    ∫⁻ y in region n (Icc u v) p q, sampleFaces s A p q y * ∏ l, g (y l) ≤
      ∑ j ∈ Finset.Icc 1 (labels n p q).length, ENNReal.ofReal (1/j) *
        ∫⁻ y in region n (Icc u v) p q ∩ {y | FirstGaps s A p q j y}, ∏ l, g (y l) := by
  classical
  set R := region n (Icc u v) p q
  set U := labels n p q
  set G := Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π
  let w (y : Fin n → ℝ) : ℝ≥0∞ := ∏ l, g (y l)
  have hw : Measurable w := Finset.measurable_fun_prod _ fun l _ => hgm.comp (measurable_pi_apply l)
  have hinv (π : Equiv.Perm (Fin n)) (hπ : Inner p q π) : Inner p q π.symm := fun r hr =>
    π.symm_apply_eq.mpr (hπ r hr).symm
  have hsh (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ) : shuffle π.symm (shuffle π y) = y := by
    rw [shuffle, gaps_shuffle]
    conv_rhs => rw [← sums_gaps y]
    congr 1; funext r; simp
  have hwR (π : Equiv.Perm (Fin n)) (hπ : Inner p q π) (y) (hy : y ∈ R) : w (shuffle π y) = w y := by
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l.val ≤ p ∨ q ≤ l.val
    · rw [shuffle_outside hπ y hl]
    · push Not at hl
      have h1 : p ≤ l.val ∧ l.val ≤ q := ⟨hl.1.le, hl.2.le⟩
      rw [hc _ ((hy.2 l).mpr h1), hc _ (((shuffle_region hπ hy).2 l).mpr h1)]
  -- a permutation of the gaps does not change an integral over the region
  have key (φ : (Fin n → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (π) (hπ : π ∈ G) :
      ∫⁻ y in R, φ y * w y = ∫⁻ y in R, φ (shuffle π y) * w y := by
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [← lintegral_indicator hR, ← lintegral_indicator hR,
      ← (shuffle_pres π).lintegral_comp (f := R.indicator fun y => φ y * w y)
        ((hφ.mul hw).indicator hR)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ R
    · rw [indicator_of_mem hy, indicator_of_mem (shuffle_region hπ' hy), hwR π hπ' y hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem]
      intro h
      have := shuffle_region (hinv π hπ') h
      rw [hsh] at this; exact hy this
  have avg (φ : (Fin n → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
      (G.card : ℝ≥0∞) * ∫⁻ y in R, φ y * w y = ∫⁻ y in R, (∑ π ∈ G, φ (shuffle π y)) * w y := by
    calc (G.card : ℝ≥0∞) * ∫⁻ y in R, φ y * w y = ∑ π ∈ G, ∫⁻ y in R, φ (shuffle π y) * w y := by
          rw [← Finset.sum_congr rfl (key φ hφ), Finset.sum_const, nsmul_eq_mul]
      _ = ∫⁻ y in R, ∑ π ∈ G, φ (shuffle π y) * w y := (lintegral_finsetSum _ fun π _ =>
          (hφ.comp (shuffle_pres π).measurable).mul hw).symm
      _ = _ := by simp only [Finset.sum_mul]
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by
    have : (1 : Equiv.Perm (Fin n)) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  let ψ (j : ℕ) (y : Fin n → ℝ) : ℝ≥0∞ := if FirstGaps s A p q j y then 1 else 0
  have hψ (j) : Measurable (ψ j) :=
    Measurable.ite (firstGaps_measurable s hA p q j) measurable_const measurable_const
  have hψi (j) : ∫⁻ y in R ∩ {y | FirstGaps s A p q j y}, w y = ∫⁻ y in R, ψ j y * w y := by
    rw [inter_comm, ← Measure.restrict_restrict (firstGaps_measurable s hA p q j),
      ← lintegral_indicator (firstGaps_measurable s hA p q j)]
    refine lintegral_congr fun y => ?_
    simp only [indicator_apply, ψ, mem_ofPred_eq, ite_mul, one_mul, zero_mul]
  let Φ (y : Fin n → ℝ) : ℝ≥0∞ := ∑ j ∈ Finset.Icc 1 U.length, ENNReal.ofReal (1/j) * ψ j y
  have hΦ : Measurable Φ := Finset.measurable_fun_sum _ fun j _ => (hψ j).const_mul _
  have e : ∑ j ∈ Finset.Icc 1 U.length, ENNReal.ofReal (1/j) *
      ∫⁻ y in R ∩ {y | FirstGaps s A p q j y}, w y = ∫⁻ y in R, Φ y * w y := by
    simp only [Φ, Finset.sum_mul, hψi]
    rw [lintegral_finsetSum (f := fun (j : ℕ) y => ENNReal.ofReal (1/j) * ψ j y * w y) _
      fun j _ => ((hψ j).const_mul _).mul hw]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
    exact (lintegral_const_mul _ ((hψ j).mul hw)).symm
  change ∫⁻ y in R, sampleFaces s A p q y * w y ≤ _
  rw [e]
  refine (ENNReal.mul_le_mul_iff_right hG0 (ENNReal.natCast_ne_top _)).mp ?_
  rw [avg _ (sampleFaces_measurable s hA p q), avg _ hΦ]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [generic_ae hs U] with y hy
  gcongr ?_ * _
  have h1 := face_count (labels_nodup n p q) hy A
  -- in real numbers
  have e1 : ∑ π ∈ G, (sampleFaces s A p q (shuffle π y) : ℝ≥0∞) = ENNReal.ofReal
      (∑ l ∈ U.permutations.toFinset, (faceNum (fun r => s * gaps y r) A l : ℝ)) := by
    rw [← inner_bij p q (fun l => (faceNum (fun r => s * gaps y r) A l : ℝ)),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
    exact Finset.sum_congr rfl fun π _ => by rw [sampleFaces_shuffle, ENNReal.ofReal_natCast]
  have e2 : ∑ π ∈ G, Φ (shuffle π y) = ENNReal.ofReal
      (∑ j ∈ Finset.Icc 1 U.length, (1:ℝ)/j * (starts (fun r => s * gaps y r) U A j).ncard) := by
    simp only [Φ]
    rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : ((starts (fun r => s * gaps y r) U A j).ncard : ℝ) =
        ∑ l ∈ U.permutations.toFinset, if mean (fun r => s * gaps y r) (l.take j) ∈ A then 1 else 0 := by
      rw [Finset.sum_boole, ← Set.ncard_coe_finset]
      congr 2; ext l; simp [starts]
    rw [h3, ← inner_bij p q, ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h4 : FirstGaps s A p q j (shuffle π y) ↔
        mean (fun r => s * gaps y r) (((labels n p q).map π).take j) ∈ A := by
      rw [FirstGaps, mean_shuffle, List.map_take]
    simp only [ψ, h4]
    split_ifs <;> simp
  rw [e1, e2]
  exact ENNReal.ofReal_le_ofReal h1

end OracleCount.StringLines
