module
public import Count.Energy
import Mathlib.Tactic

/-! # Energy of a polygonal interpolant

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). On each
segment use the slope times the length already traversed. The curve
is constant outside the knot range. Overlap lengths let us apply
Cauchy–Schwarz even if a test interval crosses many segments.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem overlap_sum {ι : Type} {s : Finset ι} {I : ι → Set ℝ}
    (hd : PairwiseDisjoint (↑s) I) (hm : ∀ i ∈ s, MeasurableSet (I i))
    {a b : ℝ} (hab : a ≤ b) :
    ∑ i ∈ s, volume.real (I i ∩ Ioc a b) ≤ b-a := by
  have h : PairwiseDisjoint (↑s) (fun i => I i ∩ Ioc a b) :=
    fun i hi j hj hne => (hd hi hj hne).mono inter_subset_left inter_subset_left
  rw [← measureReal_biUnion_finset h (fun i hi => (hm i hi).inter measurableSet_Ioc)
    (fun _ _ => measure_ne_top_of_subset inter_subset_right (by finiteness)),
    ← volume_real_Ioc_of_le hab]
  exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)

private theorem prefix_diff {a b l r : ℝ} (hlr : l ≤ r) :
    volume.real (Ioc a b ∩ Iic r) - volume.real (Ioc a b ∩ Iic l) =
      volume.real (Ioc a b ∩ Ioc l r) := by
  have hd : Disjoint (Ioc a b ∩ Iic l) (Ioc a b ∩ Ioc l r) :=
    disjoint_left.mpr fun _ h h' => h'.2.1.not_ge h.2
  rw [← Iic_union_Ioc_eq_Iic hlr,inter_union_distrib_left,
    measureReal_union hd (measurableSet_Ioc.inter measurableSet_Ioc)
      (measure_ne_top_of_subset inter_subset_left (by finiteness))
      (measure_ne_top_of_subset inter_subset_left (by finiteness)),add_sub_cancel_left]

variable {x : ℕ → ℝ} {j : ℕ}

private theorem segments_disjoint (hx : ∀ i < j, x i < x (i+1)) :
    PairwiseDisjoint (↑(Finset.range j)) (fun i => Ioc (x i) (x (i+1))) := by
  have hm : MonotoneOn x (Iic j) :=
    (strictMonoOn_of_lt_succ ordConnected_Iic (fun i _ _ hi => hx i hi)).monotoneOn
  intro i hi k hk hne
  have h₁ := Finset.mem_range.mp hi
  have h₂ := Finset.mem_range.mp hk
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (hm h₁ h₂.le h)
  · exact (Ioc_disjoint_Ioc_of_le (hm h₂ h₁.le h)).symm

private def polyline (x y : ℕ → ℝ) (j : ℕ) (t : ℝ) :=
  y 0 + ∑ i ∈ Finset.range j,
    (y (i+1)-y i)/(x (i+1)-x i)*volume.real (Ioc (x i) (x (i+1)) ∩ Iic t)

private theorem polyline_diff (y : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    polyline x y j b - polyline x y j a =
      ∑ i ∈ Finset.range j, (y (i+1)-y i)/(x (i+1)-x i)*
        volume.real (Ioc (x i) (x (i+1)) ∩ Ioc a b) := by
  rw [polyline,polyline,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [← mul_sub,prefix_diff hab]

private theorem polyline_energy (y : ℕ → ℝ) (hx : ∀ i < j, x i < x (i+1))
    (A B : ℝ) : HasEnergyOn (polyline x y j) A B
      (∑ i ∈ Finset.range j, (y (i+1)-y i)^2/(x (i+1)-x i)) := by
  have hw {i} (hi : i ∈ Finset.range j) := sub_pos.mpr (hx i (Finset.mem_range.mp hi))
  refine ⟨Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw hi).le,?_⟩
  intro ι _ s t h
  let O (i : ℕ) (k : ι) := volume.real (Ioc (x i) (x (i+1)) ∩ Ioc (s k) (t k))
  let D (i : ℕ) := (y (i+1)-y i)/(x (i+1)-x i)
  have hd : PairwiseDisjoint (↑(Finset.univ : Finset ι)) (fun k => Ioc (s k) (t k)) := by
    intro k _ l _ hne
    rcases h.sep hne with h|h
    · exact Ioc_disjoint_Ioc_of_le h
    · exact (Ioc_disjoint_Ioc_of_le h).symm
  calc
    _ ≤ ∑ k, ∑ i ∈ Finset.range j, (D i)^2*O i k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [polyline_diff y (h.lt k).le,div_le_iff₀ (sub_pos.mpr (h.lt k))]
      have ho (i : ℕ) : 0 ≤ O i k := measureReal_nonneg
      have hs : ∑ i ∈ Finset.range j, O i k ≤ t k - s k :=
        overlap_sum (segments_disjoint hx) (fun _ _ => measurableSet_Ioc) (h.lt k).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
        (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (ho i)))
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (sq_nonneg _) (ho i)) (fun i _ => ho i)
        (fun i _ => by change (D i * O i k)^2 ≤ _; exact le_of_eq (by ring))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.mul_sum]
      have hs : ∑ k, O i k ≤ x (i+1)-x i := by
        simpa only [O,inter_comm] using overlap_sum hd
          (fun _ _ => measurableSet_Ioc) (hx i (Finset.mem_range.mp hi)).le
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (D i))).trans_eq (by
        unfold D
        have := hw hi
        field_simp)

private theorem polyline_left (y : ℕ → ℝ) (hx : ∀ i < j, x i < x (i+1))
    (t : ℝ) (ht : t ≤ x 0) : polyline x y j t = y 0 := by
  rw [polyline,add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hm : MonotoneOn x (Iic j) :=
    (strictMonoOn_of_lt_succ ordConnected_Iic (fun i _ _ hi => hx i hi)).monotoneOn
  have h : x 0 ≤ x k := hm (Nat.zero_le j) (Finset.mem_range.mp hk).le (Nat.zero_le _)
  have he : Ioc (x k) (x (k+1)) ∩ Iic t = ∅ :=
    eq_empty_of_forall_notMem fun _ hu => hu.1.1.not_ge (hu.2.trans (ht.trans h))
  rw [he,measureReal_empty,mul_zero]

private theorem polyline_knot (y : ℕ → ℝ) (hx : ∀ i < j, x i < x (i+1))
    {i : ℕ} (hi : i ≤ j) : polyline x y j (x i) = y i := by
  induction i with
  | zero => exact polyline_left y hx _ le_rfl
  | succ i ih =>
    apply sub_left_inj (a := polyline x y j (x i)) |>.mp
    have hi' := Finset.mem_range.mpr hi
    rw [polyline_diff y (hx i hi).le,ih (Nat.le_of_succ_le hi)]
    rw [Finset.sum_eq_single_of_mem i hi',inter_self,volume_real_Ioc_of_le (hx i hi).le,
      div_mul_cancel₀ _ (sub_pos.mpr (hx i hi)).ne']
    intro k hk hne
    rw [disjoint_iff_inter_eq_empty.mp (segments_disjoint hx hk hi' hne),
      measureReal_empty,mul_zero]

/-- The polygonal interpolant has its discrete energy as an energy
budget on every interval. This includes the case of a single knot. -/
theorem visit_polyline (y : ℕ → ℝ) (hx : ∀ i < j, x i < x (i+1)) :
    ∃ v : ℝ → ℝ,
      (∀ A B, HasEnergyOn v A B
        (∑ i ∈ Finset.range j, (y (i+1)-y i)^2/(x (i+1)-x i))) ∧
      (∀ i ≤ j, v (x i) = y i) ∧ (∀ t ≤ x 0, v t = y 0) ∧
      (∀ t ≥ x j, v t = y j) := by
  have hm : MonotoneOn x (Iic j) :=
    (strictMonoOn_of_lt_succ ordConnected_Iic (fun i _ _ hi => hx i hi)).monotoneOn
  refine ⟨polyline x y j,polyline_energy y hx,fun _ hi => polyline_knot y hx hi,
    polyline_left y hx,?_⟩
  intro t ht
  rw [← polyline_knot y hx (le_refl j),← sub_eq_zero,polyline_diff y ht]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h : x (k+1) ≤ x j := hm (Finset.mem_range.mp hk) (mem_Iic.mpr le_rfl) (Finset.mem_range.mp hk)
  rw [disjoint_iff_inter_eq_empty.mp (Ioc_disjoint_Ioc_of_le h),
    measureReal_empty,mul_zero]

end OracleCount.GridCone
