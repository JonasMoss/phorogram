module

public import SharpCount.SampleGrid
public import SharpCount.UnitSmall

/-! # Lemma 6 for a small deterministic set

The set may depend on n. In time it is again a finite union of intervals. It fills more than a
given fraction of few cells only, and these cells are left out in `spot_sum`. In the other cells
the third part of Lemma 5 applies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h l r p q c d lo hi t₀ : ℝ}

/-- A finite union of closed intervals. -/
def pieces (s : Finset (ℝ × ℝ)) : Set ℝ := ⋃ q ∈ s, Icc q.1 q.2

/-! ### The set in time -/

theorem countable_frontier_Icc (a b : ℝ) : (frontier (Icc a b)).Countable := by
  rcases le_or_gt a b with h | h
  · rw [frontier_Icc h]; exact (Set.toFinite _).countable
  · rw [Icc_eq_empty h.not_ge, frontier_empty]; exact countable_empty

/-- The image in time of the part inside [c,d]. -/
theorem image_pieces (hD : Dens f g) (s : Finset (ℝ × ℝ)) (c d : ℝ) :
    IsClosed (prim f '' (pieces s ∩ Icc c d)) ∧
      (frontier (prim f '' (pieces s ∩ Icc c d))).Countable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pieces]
  | insert q s _ ih =>
    have h1 : prim f '' (pieces (insert q s) ∩ Icc c d) =
        prim f '' Icc (max q.1 c) (min q.2 d) ∪ prim f '' (pieces s ∩ Icc c d) := by
      rw [← image_union, pieces, Finset.set_biUnion_insert, union_inter_distrib_right,
        Icc_inter_Icc]
      rfl
    have h2 : IsClosed (prim f '' Icc (max q.1 c) (min q.2 d)) ∧
        (frontier (prim f '' Icc (max q.1 c) (min q.2 d))).Countable := by
      rcases le_or_gt (max q.1 c) (min q.2 d) with h | h
      · have h3 : prim f '' Icc (max q.1 c) (min q.2 d) =
            Icc (prim f (max q.1 c)) (prim f (min q.2 d)) := by
          refine Subset.antisymm ?_
            (intermediate_value_Icc h (prim_cont hD.cont).continuousOn)
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨hD.mono hx.1, hD.mono hx.2⟩
        rw [h3]; exact ⟨isClosed_Icc, countable_frontier_Icc _ _⟩
      · rw [Icc_eq_empty h.not_ge]; simp
    rw [h1]
    refine ⟨h2.1.union ih.1, (h2.2.union ih.2).mono ?_⟩
    refine (frontier_union_subset _ _).trans (union_subset_union ?_ ?_)
    · exact inter_subset_left
    · exact inter_subset_right

/-- A set of times in the coordinates of a cell. -/
def cellPart (D : Set ℝ) (p h : ℝ) : Set ℝ := (fun t => p + h*t) ⁻¹' D

theorem cellPart_weight {D : Set ℝ} (hD : (frontier D).Countable) (hh : 0 < h) (p : ℝ) :
    Weight (ind (cellPart D p h)) := by
  refine weight_ind ?_
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ h hh.ne').trans (Homeomorph.addLeft p)
  have h1 : cellPart D p h = e ⁻¹' D := rfl
  rw [h1, ← e.preimage_frontier]
  exact hD.preimage_of_injOn e.injective.injOn

/-- The length of a set inside a cell. -/
theorem cellPart_volume (D : Set ℝ) (hh : 0 < h) (p : ℝ) :
    volume.real (cellPart D p h ∩ Ico 0 1) * h = volume.real (D ∩ Ico p (p+h)) := by
  have h1 : cellPart D p h ∩ Ico 0 1 =
      (fun t => h*t) ⁻¹' ((fun t => p+t) ⁻¹' (D ∩ Ico p (p+h))) := by
    ext t
    simp only [cellPart, mem_inter_iff, mem_preimage, mem_Ico]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hh]
    · rw [add_lt_add_iff_left, mul_lt_iff_lt_one_right hh]
  rw [h1, measureReal_def, Real.volume_preimage_mul_left hh.ne', measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hh),
    measureReal_def]
  field_simp

/-- Few cells are filled by more than the fraction κ. -/
theorem full_cells {D : Set ℝ} (hDm : MeasurableSet D) {κ m : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hfin : volume D ≠ ⊤) (hm : volume.real D ≤ m) (t₀ : ℝ) (N : ℕ) :
    (({j : ℕ | κ < volume.real (cellPart D (t₀+j*h) h ∩ Ico 0 1)} ∩ Set.Iio N).ncard : ℝ) ≤
      m/(κ*h) := by
  classical
  let J := (Finset.range N).filter fun j : ℕ =>
    κ < volume.real (cellPart D (t₀+j*h) h ∩ Ico 0 1)
  have h1 : {j : ℕ | κ < volume.real (cellPart D (t₀+j*h) h ∩ Ico 0 1)} ∩ Set.Iio N = J := by
    ext j; simp [J, and_comm]
  rw [h1, Set.ncard_coe_finset, le_div_iff₀ (by positivity)]
  have hd : (J : Set ℕ).PairwiseDisjoint fun j : ℕ => D ∩ Ico (t₀+j*h) (t₀+j*h+h) := by
    have key {i j : ℕ} (hij : i < j) :
        Disjoint (Ico (t₀+i*h) (t₀+i*h+h)) (Ico (t₀+j*h) (t₀+j*h+h)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have : ((i:ℕ):ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith [hx.2, hx'.1]
    intro i _ j _ hij
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact (lt_or_gt_of_ne hij).elim key fun h => (key h).symm
  calc (J.card:ℝ)*(κ*h) = ∑ _j ∈ J, κ*h := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, volume.real (D ∩ Ico (t₀+j*h) (t₀+j*h+h)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← cellPart_volume D hh]
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2.le hh.le
    _ = volume.real (⋃ j ∈ J, D ∩ Ico (t₀+j*h) (t₀+j*h+h)) :=
        (measureReal_biUnion_finset hd (fun j _ => hDm.inter measurableSet_Ico)
          fun j _ => measure_ne_top_of_subset inter_subset_left hfin).symm
    _ ≤ volume.real D := measureReal_mono (iUnion₂_subset fun j _ => inter_subset_left) hfin
    _ ≤ m := hm

/-- Time is at most hi times length. -/
theorem image_volume (hD : Dens f g) (s : Spot f lo hi c d) {E : Set ℝ} (hE : MeasurableSet E)
    (hEc : E ⊆ Icc c d) : volume (prim f '' E) ≠ ⊤ ∧
      volume.real (prim f '' E) ≤ hi*volume.real E := by
  have hfin : volume E ≠ ⊤ := measure_ne_top_of_subset hEc (by simp)
  have h1 : volume (prim f '' E) ≤ ENNReal.ofReal (hi*volume.real E) := by
    rw [← hD.volume_image hE, ENNReal.ofReal_mul s.hi_pos.le, ofReal_measureReal hfin,
      ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (s.upper x (hEc hx))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg s.hi_pos.le measureReal_nonneg) h1⟩

/-! ### The statement -/

/-- Few up-crossings lie in a finite union of intervals of small total length. The union is chosen
after n. The bound δ₀ depends on Λ, δ, lo and hi only. -/
theorem dens_small {Λ δ lo hi : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (f g : ℝ → ℝ) (c d : ℝ), Dens f g → Spot f lo hi c d →
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℝ × ℝ), volume.real (pieces s ∩ Icc c d) ≤ δ₀ →
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        (ups X B (pieces s ∩ Icc c d) : ℝ) ≤ R X := by
  obtain ⟨w, hw, hw1, H⟩ := spot_sum hΛ hδ hlo
  obtain ⟨κ, ε₀, hκ, hε₀, hunit⟩ := unit_small.{0} (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  refine ⟨κ*w^8/hi, by positivity, fun f g c d hD sp => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H f g hi c d ε₀ hD sp hε₀
  filter_upwards [large_root T₀] with n n1 s hs
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by have : T₀ ≤ T := n1; linarith
  have hnT : (n:ℝ) = T^3 := root_cube n
  let D := prim f '' (pieces s ∩ Icc c d)
  obtain ⟨hDc, hDf⟩ := image_pieces hD s c d
  have hEm : MeasurableSet (pieces s ∩ Icc c d) :=
    (s.measurableSet_biUnion fun _ _ => measurableSet_Icc).inter measurableSet_Icc
  obtain ⟨hfin, hvol⟩ := image_volume hD sp hEm inter_subset_right
  have hvol' : volume.real D ≤ κ*w^8 := by
    refine hvol.trans ?_
    rw [le_div_iff₀' hhi] at hs; exact hs
  let h := w^8/T
  have hh : 0 < h := by positivity
  let J := {j : ℕ | κ < volume.real (cellPart D (prim f c+j*h) h ∩ Ico 0 1)}
  obtain ⟨R, r1, r2, r3, r4⟩ := H n T n1 rfl
    (fun j => SmallGood (cellPart D (prim f c+j*h) h) (w^5)) J
    (fun j hj => fun {Ω} _ {P} _ {ε τ} hm he => hunit hm he _
      (hDc.measurableSet.preimage (by fun_prop)) (cellPart_weight hDf hh _) (not_lt.mp hj))
    (fun N _ => (full_cells hDc.measurableSet hκ hh hfin hvol' (prim f c) N).trans
      (le_of_eq (by unfold h; field_simp)))
  refine ⟨R, r1, r2, r3, ?_⟩
  filter_upwards [r4, ae_ne hD n c] with X hX hXc B hB hl
  obtain ⟨hr, hpos, hX⟩ := hX
  have hZ := hX B hB hl (1/T) le_rfl (fun S => ups X B {x | prim f x ∈ S ∧ prim f x ∈ D})
    (fun p q r h1 h2 => by
      have h3 : {x | prim f x ∈ Ioc p r ∧ prim f x ∈ D} = {x | prim f x ∈ Ioc p q ∧ prim f x ∈ D} ∪
          {x | prim f x ∈ Ioc q r ∧ prim f x ∈ D} := by
        rw [← Ioc_union_Ioc_eq_Ioc h1 h2]
        ext x; simp only [mem_ofPred_eq, mem_union, or_and_right]
      rw [h3]; exact_mod_cast ups_union X B _ _)
    (fun S => (Nat.cast_le.mpr (ups_mono X B (show {x | prim f x ∈ S ∧ prim f x ∈ D} ⊆
      prim f ⁻¹' S from fun x hx => hx.1))).trans (le_max_left _ _)) ?_
  · refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))) hZ
    rintro i ⟨h1, h2⟩
    refine ⟨⟨?_, mem_image_of_mem _ h1⟩, h2⟩
    exact (prim_mem_Ioc hD (sp.fpos (left_mem_Icc.mpr sp.lt.le))
      (sp.fpos (right_mem_Icc.mpr sp.lt.le)) _).mpr ⟨h1.2.1.lt_of_ne (hXc i).symm, h1.2.2⟩
  · intro j p h' _ hh' hp hh0 _ _ hnh _ he hG
    have hh' : h' = h := hh'
    subst hh'
    have hp' : p = prim f c+j*h := hp
    rw [← hp'] at hG
    have h1 := cell_small hD hr hpos hT hnT hB hh0 hnh he hG
    refine le_trans (Nat.cast_le.mpr (ups_mono X B ?_)) h1
    rintro x ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    change p + h*((prim f x-p)/h) ∈ D
    rwa [mul_div_cancel₀ _ hh.ne', add_sub_cancel]

end OracleCount.SharpCount
