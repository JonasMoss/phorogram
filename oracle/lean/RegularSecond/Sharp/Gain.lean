module

public import RegularSecond.Sharp.Select

/-! # The gain from free phases

A family of grids that can move each bump by half a bin, one by one, has a best loss that is lower
than the base loss by the negative parts of all swings, up to a small error. -/

open MeasureTheory Set
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {h a : ℝ} {S : ℕ → Set ℝ} {n : ℕ}

open scoped Classical in
theorem mixK_eq (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (F : Finset ℕ) {i : ℕ} {x : ℝ}
    (hx : x ∈ S i) (y : ℝ) : mixK S F h a x y =
      if y ∈ S i ∧ i ∈ F then eqb h (a - h / 2) x y else eqb h a x y := by
  have h0 : ∀ j ∈ F, j ≠ i → shiftK (S j) h a x y = 0 := fun j _ hj => by
    have : x ∉ S j := fun hxj => Set.disjoint_left.mp (hd j i hj) hxj hx
    simp [shiftK, ind, this]
  rw [mixK]
  by_cases hF : i ∈ F
  · rw [Finset.sum_eq_single_of_mem i hF h0]
    by_cases hy : y ∈ S i <;> simp [shiftK, ind, hx, hy, hF]
  · rw [Finset.sum_eq_zero fun j hj => h0 j hj (fun e => hF (e ▸ hj))]
    simp [hF]

/-- What a layout of bumps must provide for one sample size. -/
structure Flexible (f : ℝ → ℝ) (S : ℕ → Set ℝ) (W : Finset ℕ) (h a : ℝ) (bad : Set ℝ)
    (P T : ℝ) : Prop where
  pos : 0 < h
  le_one : h ≤ 1
  meas : ∀ j, MeasurableSet (S j)
  meas_bad : MeasurableSet bad
  bad_le : ∫ x in bad, f x ≤ P
  supp : ∀ y, f y ≠ 0 → ∃ j, y ∈ S j
  sep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ |x - y|
  grid : ∀ F ⊆ W, ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∀ j, ∃ N : ℤ, ∀ y ∈ S j, y ∉ bad →
    bin (h / (1 + t * h)) (a / (1 + t * h)) y = N + bin h (if j ∈ F then a - h / 2 else a) y

theorem abs_sub_lt_of_bin (hh : 0 < h) {x y : ℝ} (hxy : bin h a x = bin h a y) : |x - y| < h := by
  have h1 := (bin_eq_iff hh).mp hxy
  have h2 := (bin_eq_iff (h := h) (a := a) (x := y) hh).mp rfl
  rw [cell, mem_Ioc] at h1 h2
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable {W : Finset ℕ} {bad : Set ℝ} {P T : ℝ}

theorem Flexible.disj (H : Flexible f S W h a bad P T) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (S i) (S j) := Set.disjoint_left.mpr fun x hi hj => by
  have := H.sep i j hij x hi x hj
  simp at this
  linarith

/-- On good points the moved grid has the mixed kernel. -/
theorem Flexible.eqb_eq (H : Flexible f S W h a bad P T) {F : Finset ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ j, ∃ N : ℤ, ∀ y ∈ S j, y ∉ bad →
      bin (h / (1 + t * h)) (a / (1 + t * h)) y = N + bin h (if j ∈ F then a - h / 2 else a) y)
    {i j : ℕ} {x y : ℝ} (hx : x ∈ S i) (hx' : x ∉ bad) (hy : y ∈ S j) (hy' : y ∉ bad) :
    eqb (h / (1 + t * h)) (a / (1 + t * h)) x y = mixK S F h a x y := by
  have hh := H.pos
  have ht' : 0 < 1 + t * h := by positivity
  rw [mixK_eq H.disj F hx]
  by_cases hij : i = j
  · subst hij
    obtain ⟨N, hN⟩ := hg i
    have e : bin (h / (1 + t * h)) (a / (1 + t * h)) x = bin (h / (1 + t * h)) (a / (1 + t * h)) y ↔
        bin h (if i ∈ F then a - h / 2 else a) x = bin h (if i ∈ F then a - h / 2 else a) y := by
      rw [hN x hx hx', hN y hy hy']; omega
    by_cases hF : i ∈ F
    · simp only [hF, ite_true, hy, and_self, eqb] at e ⊢
      simp only [e]
    · simp only [hF, ite_false, and_false, eqb] at e ⊢
      simp only [e]
  · have hs := H.sep i j hij x hx y hy
    have hy2 : y ∉ S i := fun h' => Set.disjoint_left.mp (H.disj i j hij) h' hy
    simp only [hy2, false_and, ite_false]
    rw [eqb, eqb, ite_eq_right, ite_eq_right]
    · intro h'
      linarith [abs_sub_lt_of_bin hh h', H.le_one]
    · intro h'
      have : h / (1 + t * h) ≤ h := div_le_self hh.le (by nlinarith)
      linarith [abs_sub_lt_of_bin (div_pos hh ht') h', H.le_one]

theorem mixK_bounds (H : Flexible f S W h a bad P T) (F : Finset ℕ) {i : ℕ} {x : ℝ}
    (hx : x ∈ S i) (y : ℝ) : 0 ≤ mixK S F h a x y ∧ mixK S F h a x y ≤ 1 := by
  rw [mixK_eq H.disj F hx]
  split
  · exact ⟨eqb_nonneg _ _ _ _, eqb_le _ _ _ _⟩
  · exact ⟨eqb_nonneg _ _ _ _, eqb_le _ _ _ _⟩

theorem measurable_mixK (H : Flexible f S W h a bad P T) (F : Finset ℕ) (x : ℝ) :
    Measurable fun y => mixK S F h a x y :=
  (measurable_eqb' h a x).add (Finset.measurable_sum _ fun j _ =>
    measurable_shiftK' (H.meas j) h a x)

/-- **Selection.** For a sample of good points. -/
theorem Flexible.select (H : Flexible f S W h a bad P T) (hf : Density f f') (hn : 0 < n)
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : ∀ t, 0 ≤ t → (h / (1 + t * h), a / (1 + t * h)) ∈ 𝒢)
    {X : Fin n → ℝ} (hX : ∀ i, (∃ j, X i ∈ S j) ∧ X i ∉ bad) :
    bestLoss 𝒢 f X ≤ loss f h a X + ∑ j ∈ W, min 0 (swing f (S j) h a X) + (2 * P / h + T) := by
  classical
  have hh := H.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set F := W.filter fun j => swing f (S j) h a X < 0
  obtain ⟨t, ht, htT, hg⟩ := H.grid F (Finset.filter_subset _ _)
  have ht' : 0 < 1 + t * h := by positivity
  have hF : ∑ j ∈ F, swing f (S j) h a X = ∑ j ∈ W, min 0 (swing f (S j) h a X) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [min_eq_right (by linarith)]
    · rw [min_eq_left (by linarith)]
  refine (bestLoss_le f X (h𝒢 t ht)).trans ?_
  rw [← hF, base_add_swing hh hf H.meas F X, loss_quad (div_pos hh ht') hf.sq]
  simp only [quad]
  set e := eqb (h / (1 + t * h)) (a / (1 + t * h)) with he
  have s1 : ∑ i, ∑ k, e (X i) (X k) = ∑ i, ∑ k, mixK S F h a (X i) (X k) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨⟨i', hi⟩, hi'⟩ := hX i
    obtain ⟨⟨k', hk⟩, hk'⟩ := hX k
    exact H.eqb_eq ht hg hi hi' hk hk'
  have s2 (i : Fin n) : ∫ y, f y * mixK S F h a (X i) y ≤ (∫ y, f y * e (X i) y) + P := by
    obtain ⟨⟨i', hi⟩, hi'⟩ := hX i
    have m1 : Integrable fun y => f y * mixK S F h a (X i) y :=
      integrable_mul_bdd hf.integrable (measurable_mixK H F (X i)) (B := 1) fun y => by
        obtain ⟨b1, b2⟩ := mixK_bounds H F hi y
        rw [abs_of_nonneg b1]; exact b2
    have m2 : Integrable fun y => f y * e (X i) y :=
      integrable_mul_bdd hf.integrable (measurable_eqb' _ _ _) (B := 1) fun y => by
        rw [abs_of_nonneg (eqb_nonneg _ _ _ _)]; exact eqb_le _ _ _ _
    have m3 : Integrable (bad.indicator f) := hf.integrable.indicator H.meas_bad
    refine le_trans ?_ (add_le_add_right H.bad_le _)
    rw [← integral_indicator H.meas_bad, ← integral_add m2 m3]
    refine integral_mono m1 (m2.add m3) fun y => ?_
    obtain ⟨b1, b2⟩ := mixK_bounds H F hi y
    have b3 := eqb_nonneg (h / (1 + t * h)) (a / (1 + t * h)) (X i) y
    have b4 := hf.nonneg y
    by_cases hy : y ∈ bad
    · rw [indicator_of_mem hy]
      nlinarith [mul_nonneg b4 b3]
    · rw [indicator_of_notMem hy, add_zero]
      by_cases hy0 : f y = 0
      · simp [hy0]
      · obtain ⟨j, hj⟩ := H.supp y hy0
        rw [he, H.eqb_eq ht hg hi hi' hj hy]
  have s3 : ∑ i, ∑ k, mixK S F h a (X i) (X k) ≤ (n:ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_).trans
      (by simp [sq] : ∑ _i : Fin n, ∑ _k : Fin n, (1:ℝ) ≤ (n:ℝ) ^ 2)
    obtain ⟨⟨i', hi⟩, hi'⟩ := hX i
    exact (mixK_bounds H F hi _).2
  have s4 : 0 ≤ ∑ i, ∫ y, f y * e (X i) y := Finset.sum_nonneg fun i _ =>
    integral_nonneg fun y => mul_nonneg (hf.nonneg y) (eqb_nonneg _ _ _ _)
  have s5 : ∑ i, ∫ y, f y * mixK S F h a (X i) y ≤ (∑ i, ∫ y, f y * e (X i) y) + n * P := by
    refine (Finset.sum_le_sum fun i _ => s2 i).trans_eq ?_
    simp [Finset.sum_add_distrib]
  rw [s1, ← Finset.mul_sum, ← Finset.mul_sum]
  set A := ∑ i, ∑ k, mixK S F h a (X i) (X k)
  set I := ∑ i, ∫ y, f y * e (X i) y
  set J := ∑ i, ∫ y, f y * mixK S F h a (X i) y
  have e1 : 1 / ((n:ℝ) ^ 2 * (h / (1 + t * h))) * A - 2 / (n * (h / (1 + t * h))) * I =
      1 / (n ^ 2 * h) * A - 2 / (n * h) * I + t * (A / n ^ 2) - t * (2 / n * I) := by
    field_simp; ring
  have e2 : A / (n:ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr s3
  have e3 : 0 ≤ t * (2 / n * I) := by positivity
  have e4 : 2 / (n * h) * J ≤ 2 / (n * h) * I + 2 * P / h := by
    have := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ 2 / ((n:ℝ) * h))
    refine this.trans_eq ?_
    field_simp
  have e5 : t * (A / n ^ 2) ≤ T := (mul_le_of_le_one_right ht e2).trans htT
  rw [e1]
  linarith

end OracleCount.RegularSecond
