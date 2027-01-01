module

public import GridCounts.GoodCells
public import GridH1.VisitLeaf

/-! # Quiet cells with a knot, counted over a stopping tree

The part of `good_cells_in` that concerns one sample. `leaves_count` bounds the number of quiet cells
of a set S₀ that contain a knot by a sum over the leaves of the time in the tube. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {d m : ℕ}

/-- The cells of S₀ inside window i of depth d+j. -/
def inNode (d m j i : ℕ) (S₀ : Finset ℕ) : Finset ℕ := S₀.filter fun k =>
  left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)

/-- Their share in the window. -/
def nodeShare (d m j i : ℕ) (S₀ : Finset ℕ) : ℝ :=
  ((inNode d m j i S₀).card:ℝ)*(width (d+m)/width (d+j))

theorem nodeShare_nonneg (d m j i : ℕ) (S₀ : Finset ℕ) : 0 ≤ nodeShare d m j i S₀ :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (width_pos _).le (width_pos _).le)

theorem nodeShare_sum (j : ℕ) (S₀ : Finset ℕ) {μ : ℝ} (hS : (S₀.card:ℝ) ≤ μ*2^(d+m)) :
    ∑ i : Fin (2^(d+j)), nodeShare d m j i S₀ ≤ (2^(d+j):ℕ)*μ := by
  have h1 : ∑ i : Fin (2^(d+j)), (inNode d m j i S₀).card ≤ S₀.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
    · intro i _ i' _ hne
      refine Finset.disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hk
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hk'
      have h5 := left_lt_right (d+m) k
      have key (a b : ℕ) (hab : a < b) (h6 : right (d+m) k ≤ left (d+j) a + width (d+j))
          (h7 : left (d+j) b ≤ left (d+m) k) : False := by
        have h8 : right (d+j) a ≤ left (d+j) b := (left_mono _).monotone hab
        linarith [right_sub_left (d+j) a]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact key _ _ h h2 h3
      · exact key _ _ h h4 h1
  have hj := width_pos (d+j)
  have hm := width_pos (d+m)
  unfold nodeShare
  rw [← Finset.sum_mul, ← Nat.cast_sum, mul_div_assoc', div_le_iff₀ hj]
  have h2 : ((∑ i : Fin (2^(d+j)), (inNode d m j i S₀).card : ℕ):ℝ) ≤ μ*2^(d+m) :=
    (Nat.cast_le.mpr h1).trans hS
  have h3 := width_mul (d+m)
  have h4 := width_mul (d+j)
  push_cast at h3 h4 ⊢
  calc _ ≤ μ*2^(d+m)*width (d+m) := by
        refine mul_le_mul_of_nonneg_right ?_ hm.le
        exact_mod_cast h2
    _ = μ := by rw [mul_assoc, h3, mul_one]
    _ = _ := by rw [mul_right_comm, h4, one_mul]

/-- **Quiet cells with a knot, counted over the leaves of a stopping tree.** The curve has energy at
most one on each leaf above depth m, and K bounds the time in the tube over the cells of S₀. -/
theorem leaves_count {w : Batch} {v : ℝ → ℝ} {T s : ℝ} (hw : Function.Injective w.2) (hT : 0 < T)
    (hs : 1 ≤ s) (hn : (w.1:ℝ) = T^3) (hN : 1 ≤ (w.1:ℝ)*width (d+m)) {S S₀ : Finset ℕ}
    (hSS : S ⊆ S₀) (t : ∀ j, Finset (Fin (2^(d+j)))) (K : ∀ j, Fin (2^(d+j)) → ℝ)
    (hK : ∀ j ≤ m, ∀ i ∈ t j, nodeShare d m j i S₀ ≤ K j i)
    (htube : ∀ j ≤ m, ∀ i ∈ t j, ∀ u, HasEnergyOn u 0 1 1 →
      ∀ r ∈ Icc (1/√((w.1:ℝ)*width (d+j))) 1,
      volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
        timeTubeSet (preState (1/√((w.1:ℝ)*width (d+j)))
          (windowJumps (left (d+j) i) (width (d+j)) w)) u r) ≤ K j i*r)
    (ht : ∀ j ≤ m, ∀ i ∈ t j, j = m ∨
      HasEnergyOn v (left (d+j) i) (left (d+j) i + width (d+j)) 1)
    (hcov : ∀ k ∈ S, ∃ j ≤ m, ∃ i ∈ t j,
      right (d+m) k ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j)))
    (hS : ∀ k ∈ S, QuietAt s w.1 T w (d+m) k ∧ ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
      √(w.1:ℝ)*v y = before w y - (w.1:ℝ)*y) :
    (S.card:ℝ) ≤ 45*s*√((2:ℝ)^m)*∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, K j i/√((2:ℝ)^j) := by
  let W (j : ℕ) (i : Fin (2^(d+j))) := S.filter fun k =>
    left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)
  have hsub : S ⊆ (Finset.range (m+1)).biUnion fun j => (t j).biUnion (W j) := by
    intro k hk
    obtain ⟨j, hj, i, hi, hxi⟩ := hcov k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨hk, dyadic_inside hj rfl hxi⟩⟩⟩
  have hcard : (S.card:ℝ) ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, ((W j i).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
  simp only [Finset.mul_sum]
  refine hcard.trans (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_)
  have hj' : j ≤ m := Finset.mem_range_succ_iff.mp hj
  have hK1 := hK j hj' i hi
  have hK2 : 0 ≤ K j i := (nodeShare_nonneg _ _ _ _ _).trans hK1
  have hsj : 0 < √((2:ℝ)^j) := by positivity
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  have hWS : W j i ⊆ inNode d m j i S₀ := Finset.filter_subset_filter _ hSS
  have hwm := width_pos (d+m)
  have hwj := width_pos (d+j)
  rw [show 45*s*√((2:ℝ)^m)*(K j i/√((2:ℝ)^j)) = 45*s*K j i*(√((2:ℝ)^m)/√((2:ℝ)^j)) by ring]
  rcases ht j hj' i hi with rfl | hen
  · have h1 : ((W j i).card:ℝ) ≤ (inNode d j j i S₀).card := by
      exact_mod_cast Finset.card_le_card hWS
    rw [nodeShare, div_self hwj.ne', mul_one] at hK1
    rw [div_self hsj.ne', mul_one]
    nlinarith
  · have e2 : √(width (d+m)/width (d+j)) = √((2:ℝ)^j)/√((2:ℝ)^m) := by
      rw [← sqrt_div (by positivity)]
      congr 1
      rw [div_eq_div_iff hwj.ne' (by positivity)]
      unfold width
      rw [pow_add, pow_add, mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow]
      norm_num
    have h1 := leaf_good_in (a := left (d+j) i) (b := width (d+j)) (T := T)
      (K := K j i) (v := v) (N := d+m) (S := W j i) hw hwj hT hs hn hN
      (width_anti.antitone (by omega)) hen hWS hK1 (htube j hj' i hi)
      (fun k hk => by
        obtain ⟨hk1, h2, h3⟩ := Finset.mem_filter.mp hk
        exact ⟨h2, h3, hS k hk1⟩)
    rw [e2] at h1
    calc ((W j i).card:ℝ) =
          (W j i).card*(√((2:ℝ)^j)/√((2:ℝ)^m))*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The form in which the sums over the leaves are bounded. -/
theorem leaves_scale {T a c : ℝ} (hT : 0 < T) (ha : 0 < a) (m : ℕ)
    (t : ∀ j, Finset (Fin (2^(d+j)))) (K : ∀ j, Fin (2^(d+j)) → ℝ) :
    c*∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, K j i/√((2:ℝ)^j) =
      c*a/T*∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, T/√((2:ℝ)^j)*(K j i/a) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have : 0 < √((2:ℝ)^j) := by positivity
  field_simp

end OracleCount.GridH1
