import PrunedTree.GoodHaar

/-! # The tree of marked intervals

Mark some intervals of the levels below J. The marked intervals and all dyadic intervals that contain one of them are a
tree. `tree_cost` bounds its cost by sums over the levels: the squared coefficients without mark, the price, and the
squared coefficients of the levels from J on. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {J : ℕ} {Mk : ℕ → ℕ → Prop}

open Classical in
/-- The intervals of level j that contain a marked interval. -/
def hull (J : ℕ) (Mk : ℕ → ℕ → Prop) (j : ℕ) : Finset ℕ :=
  {k ∈ range (2^j) | ∃ l, j+l < J ∧ ∃ k' < 2^(j+l), Mk (j+l) k' ∧ k'/2^l = k}

/-- The marked intervals and all that contain one. -/
def tree (J : ℕ) (Mk : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) := (range J).biUnion fun j => (hull J Mk j).image (Prod.mk j)

theorem mem_tree {i : ℕ × ℕ} : i ∈ tree J Mk ↔ i.1 ∈ range J ∧ i.2 ∈ hull J Mk i.1 := by
  obtain ⟨j, k⟩ := i
  simp only [tree, mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h1, k, h2, rfl, rfl⟩

theorem tree_sum (g : ℕ × ℕ → ℝ) : ∑ i ∈ tree J Mk, g i = ∑ j ∈ range J, ∑ k ∈ hull J Mk j, g (j,k) :=
  sum_finset_product _ _ _ fun _ => mem_tree

theorem hull_sub (j : ℕ) : hull J Mk j ⊆ range (2^j) := by classical exact filter_subset _ _

theorem marked_mem {j k : ℕ} (hj : j < J) (hk : k < 2^j) (h : Mk j k) : k ∈ hull J Mk j := by
  simp only [hull, mem_filter, mem_range]
  exact ⟨hk, 0, hj, k, hk, h, by simp⟩

theorem tree_isTree {n : ℕ} (hJ : ∀ j < J, 2^j ≤ n^2) : IsTree n (tree J Mk) := by
  rintro ⟨j, k⟩ hi
  obtain ⟨h1, h2⟩ := mem_tree.mp hi
  simp only [hull, mem_filter, mem_range] at h1 h2
  obtain ⟨h3, l, h4, k', h5, h6, h7⟩ := h2
  refine ⟨⟨h3, hJ j h1⟩, fun h0 => mem_tree.mpr ⟨?_, ?_⟩⟩
  · simp only [mem_range]; omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by simp only at h0; omega⟩
    have e : i + (l+1) = i+1+l := by ring
    simp only [hull, mem_filter, mem_range, Nat.add_sub_cancel]
    refine ⟨?_, l+1, by omega, k', by rwa [e], by rwa [e], ?_⟩
    · rw [pow_succ] at h3; omega
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, h7]

open Classical in
theorem hull_card {j : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ l, j+l < J → (#{k ∈ range (2^(j+l)) | Mk (j+l) k} : ℝ) ≤ N) : (#(hull J Mk j) : ℝ) ≤ J * N := by
  have h1 : hull J Mk j ⊆ (range (J-j)).biUnion fun l => ({k ∈ range (2^(j+l)) | Mk (j+l) k}).image (· / 2^l) := by
    intro k hk
    simp only [hull, mem_filter, mem_range] at hk
    obtain ⟨_, l, h4, k', h5, h6, h7⟩ := hk
    simp only [mem_biUnion, mem_range, mem_image, mem_filter]
    exact ⟨l, by omega, k', ⟨h5, h6⟩, h7⟩
  calc (#(hull J Mk j) : ℝ) ≤ ∑ l ∈ range (J-j), (#{k ∈ range (2^(j+l)) | Mk (j+l) k} : ℝ) := by
        exact_mod_cast (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ ∑ l ∈ range (J-j), N := sum_le_sum fun l hl => h l (by have := mem_range.mp hl; omega)
    _ = ((J-j:ℕ):ℝ) * N := by simp
    _ ≤ _ := by gcongr; omega

open Classical in
/-- **The cost, level by level.** -/
theorem tree_cost {n : ℕ} {B P R : ℝ} (hf : IntegrableOn f (Set.Ioc 0 1))
    (h2 : IntegrableOn (fun x => f x ^ 2) (Set.Ioc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hB : ∀ j < J, ∑ k ∈ range (2^j) with ¬ Mk j k, coef f (j,k)^2 ≤ B)
    (hP : ∀ j < J, ∑ k ∈ hull J Mk j, price f n (j,k) ≤ P)
    (hR : ∀ m, ∑ i ∈ range m, level f (J+i) ≤ R) : cost f n (tree J Mk) ≤ J * (B + P) + R := by
  have h3 : ∑ j ∈ range J, level f j ≤ ∑ i ∈ tree J Mk, coef f i ^ 2 + J * B := by
    calc _ ≤ ∑ j ∈ range J, (∑ k ∈ hull J Mk j, coef f (j,k)^2 + B) := by
          refine sum_le_sum fun j hj => ?_
          refine le_trans ?_ (add_le_add_right (hB j (mem_range.mp hj)) _)
          rw [level, ← sum_filter_add_sum_filter_not _ (Mk j)]
          refine add_le_add_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _) _
          rw [mem_filter, mem_range] at hk
          exact marked_mem (mem_range.mp hj) hk.1 hk.2
      _ = _ := by rw [sum_add_distrib, tree_sum fun i => coef f i ^ 2]; simp
  have h4 : ∀ j, energy f j ≤ 1 + (∑ i ∈ tree J Mk, coef f i ^ 2 + J * B) + R := fun j => by
    rw [energy_eq hf h1]
    calc _ ≤ 1 + ∑ i ∈ range (J+j), level f i := by
          gcongr
          · intros; exact level_nonneg _ _
          · omega
      _ ≤ _ := by rw [sum_range_add]; linarith [hR j]
  have h5 := square_le hf h2 h4
  have h6 : ∑ i ∈ tree J Mk, price f n i ≤ J * P := by
    rw [tree_sum]
    exact (sum_le_sum fun j hj => hP j (mem_range.mp hj)).trans (by simp)
  rw [cost, bias]; linarith

end OracleCount.PrunedTree.Good
