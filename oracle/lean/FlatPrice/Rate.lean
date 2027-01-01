import FlatPrice.Grow

/-! # Theorem 10, part 1

Let the sums of b(f²)^(2/3) over disjoint intervals be at most V. `grow_bias`: the bias of the tree `grow`, except for
the leaves with mass below μ. `rough_flat`: with μ = 2K log n / n and s = log n / n the tree costs at most a constant times
(1+V)^(3/2) (log n / n)^(2/3). -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest wild)
open SquareRisk (QDens)
open RoughRisk (Family rough)

variable {f : ℝ → ℝ} {n : ℕ} {μ s V K lam : ℝ} {i q : ℕ × ℕ} {T : Finset (ℕ × ℕ)}

theorem wild_nonneg (i : ℕ × ℕ) : 0 ≤ wild f i := SharpRisk.bias_nonneg (bin_lt i).le

/-- The leaves are disjoint intervals. -/
theorem leaves_family (hT : IsTree n T) {R : Finset (ℕ × ℕ)} (hR : R ⊆ leaves T) : Family (R.image bin) := by
  have hP := hT.partition
  have hsub : R.image bin ⊆ leafBins T := image_subset_image hR
  refine ⟨fun I hI => hP.1 I (hsub hI), fun a ha b hb hab => ?_⟩
  rw [mem_coe] at ha hb
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases hP.3 a (hsub ha) b (hsub hb) with h | h | h
  · exact hab h
  · exact (hx.2.trans h).not_gt hy.1
  · exact (hy.2.trans h).not_gt hx.1

theorem leaves_rough (hT : IsTree n T) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ leaves T) : ∑ q ∈ R, wild f q ^ (1/3:ℝ) ≤ V := by
  have h := hV _ (leaves_family hT hR)
  rwa [rough, sum_image bin_inj.injOn] at h

theorem sum_root {ι : Type*} {R : Finset ι} {x : ι → ℝ} (hx : ∀ k ∈ R, 0 ≤ x k) (h : ∑ k ∈ R, x k ^ (1/3:ℝ) ≤ V) :
    ∑ k ∈ R, √(x k) ≤ V^(3/2:ℝ) := by
  have h0 : ∀ k ∈ R, 0 ≤ x k ^ (1/3:ℝ) := fun k hk => Real.rpow_nonneg (hx k hk) _
  have hV : 0 ≤ V := (sum_nonneg h0).trans h
  calc _ ≤ ∑ k ∈ R, x k ^ (1/3:ℝ) * V^(1/2:ℝ) := sum_le_sum fun k hk => by
        have h1 : √(x k) = x k ^ (1/3:ℝ) * (x k ^ (1/3:ℝ))^(1/2:ℝ) := by
          rw [← Real.rpow_mul (hx k hk), ← Real.rpow_add_of_nonneg (hx k hk) (by norm_num) (by norm_num),
            Real.sqrt_eq_rpow]; norm_num
        rw [h1]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 k hk) ((single_le_sum h0 hk).trans h) (by norm_num))
          (h0 k hk)
    _ ≤ V * V^(1/2:ℝ) := by rw [← sum_mul]; gcongr
    _ = _ := by
        nth_rewrite 1 [← Real.rpow_one V]
        rw [← Real.rpow_add_of_nonneg hV (by norm_num) (by norm_num)]; norm_num

open Classical in
/-- **The bias of the tree.** -/
theorem grow_bias (h : QDens f) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) (hn : 0 < n) (hs : 0 < s)
    (hμ : 0 ≤ μ) : bias f (grow μ s f n) ≤ s^(2/3:ℝ) * V + 2 * μ^(2/3:ℝ) *
      ∑ q ∈ (leaves (grow μ s f n)).filter (fun q => mass f q < μ), wild f q^(1/3:ℝ) + 1/n * V^(3/2:ℝ) := by
  have hT := grow_tree (μ := μ) (s := s) (f := f) (n := n)
  have hl := leaves_rough hT hV Subset.rfl
  rw [bias_leaves hT h.memLp h.mass]
  refine (sum_le_sum fun q hq => leaf_rest h hn hs hμ (hT.leaf hq).1 (leaf_not_cut hq)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, ← mul_sum]
  gcongr
  exact sum_root (fun q _ => wild_nonneg q) hl

/-- The intervals of each level are disjoint, and there are at most 5 log n levels. -/
theorem tree_rough (hT : IsTree n T) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) (hn : 2 ≤ n) :
    ∑ i ∈ T, wild f i ^ (1/3:ℝ) ≤ 5 * Real.log n * V := by
  have hV0 := Good.nonneg_of_rough hV
  have hm : ∀ i ∈ T, i.1 ∈ range (Nat.log 2 (n^2) + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two (hT i hi).1.2))
  rw [← sum_fiberwise_of_maps_to hm]
  have hj (j : ℕ) : ∑ i ∈ T with i.1 = j, wild f i ^ (1/3:ℝ) ≤ V := by
    have hinj : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (T.filter fun i => i.1 = j) := fun a ha b hb hab =>
      Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    have e : ∑ i ∈ T with i.1 = j, wild f i ^ (1/3:ℝ) =
        ∑ k ∈ (T.filter fun i => i.1 = j).image Prod.snd, wild f (j,k) ^ (1/3:ℝ) := by
      rw [sum_image hinj]
      exact sum_congr rfl fun i hi => by rw [← (mem_filter.mp hi).2]
    rw [e]
    refine Good.level_rough hV fun k hk => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rw [mem_range, ← h2]; exact (hT i h1).1.1
  calc _ ≤ ∑ j ∈ range (Nat.log 2 (n^2) + 1), V := sum_le_sum fun j _ => hj j
    _ = ((Nat.log 2 (n^2) + 1 : ℕ) : ℝ) * V := by simp
    _ ≤ _ := by gcongr; exact levels_le hn

/-- **The cost of the tree of part 1.** -/
theorem rough_flat (h : QDens f) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) (hn : 2 ≤ n) (hK : 1 ≤ K) :
    ∃ T, IsTree n T ∧ Massive K f n T ∧
      bias f T + ∑ i ∈ T, noise f n i ≤ (4 * K + 8) * (1+V)^(3/2:ℝ) * (Real.log n / n)^(2/3:ℝ) := by
  classical
  obtain ⟨hL, hs, hs1, hL1, -⟩ := Good.rate_facts hn
  have hV0 := Good.nonneg_of_rough hV
  obtain ⟨p1, p2, p3⟩ := Good.power_facts hV0
  have hn0 : (0:ℝ) < n := by positivity
  set s := Real.log n / n with hsd
  set r := s^(2/3:ℝ) with hrd
  set Q := (1+V)^(3/2:ℝ)
  have hr0 : 0 < r := by positivity
  have hsr : s ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  have hnr : 1/(n:ℝ) ≤ 3/2 * r := by
    calc 1/(n:ℝ) ≤ (3/2 * Real.log n) * (1/n) := le_mul_of_one_le_left (by positivity) hL1
      _ = 3/2 * s := by rw [hsd]; ring
      _ ≤ _ := by gcongr
  set μ := 2 * K * s with hμd
  have hμ : 0 ≤ μ := by positivity
  have hT := grow_tree (μ := μ) (s := s) (f := f) (n := n)
  refine ⟨grow μ s f n, hT, fun i hi => ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (cut_of_mem hi).2.1 hn0.le
    refine le_trans (le_of_eq ?_) h1
    rw [hμd, hsd]; field_simp
  have h1 := grow_bias h hV (show 0 < n by omega) hs hμ
  have h2 := leaves_rough hT hV (filter_subset (fun q => mass f q < μ) _)
  have h3 : μ^(2/3:ℝ) ≤ 2 * K * r := by
    rw [hμd, Real.mul_rpow (by positivity) hs.le]
    gcongr
    nth_rewrite 2 [← Real.rpow_one (2*K)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h4 : ∑ i ∈ grow μ s f n, noise f n i ≤ 5 * r * V := by
    calc _ = 1/Real.log n * ∑ i ∈ grow μ s f n, s * (2^i.1 * mass f i) := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          rw [noise, hsd]; field_simp
      _ ≤ 1/Real.log n * ∑ i ∈ grow μ s f n, r * wild f i ^ (1/3:ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
          exact (cut_height h hs (cut_of_mem hi)).2
      _ ≤ 1/Real.log n * (r * (5 * Real.log n * V)) := by
          rw [← mul_sum]; gcongr; exact tree_rough hT hV hn
      _ = _ := by field_simp
  calc _ ≤ r * V + 2 * (2 * K * r) * V + 3/2 * r * V^(3/2:ℝ) + 5 * r * V := by
        refine add_le_add (h1.trans ?_) h4
        have h5 : 0 ≤ ∑ q ∈ (leaves (grow μ s f n)).filter (fun q => mass f q < μ), wild f q^(1/3:ℝ) :=
          sum_nonneg fun q _ => Real.rpow_nonneg (wild_nonneg q) _
        gcongr
    _ = r * ((4 * K + 6) * V + 3/2 * V^(3/2:ℝ)) := by ring
    _ ≤ r * ((4 * K + 6) * Q + 3/2 * Q) := by gcongr
    _ ≤ r * ((4 * K + 8) * Q) := by gcongr; linarith
    _ = _ := by ring

/-- From a tree to the mean loss, for part 1. -/
theorem absorb_flat (hV : 0 ≤ V) (hn : 2 ≤ n) {c F : ℝ} (hlam : 0 ≤ lam) (hF : F ≤ 1 + V^(3/2:ℝ))
    (h : c ≤ (4 * K + 8) * (1+V)^(3/2:ℝ) * (Real.log n / n)^(2/3:ℝ)) :
    5 * lam * c + 5 * lam / n + 16 / n^2 * (1 + F) ≤
      (lam * (20 * K + 48) + 72) * (1+V)^(3/2:ℝ) * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := Good.rate_facts hn
  obtain ⟨p1, -, p3⟩ := Good.power_facts hV
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  set Q := (1+V)^(3/2:ℝ)
  set r := (Real.log n / n)^(2/3:ℝ) with hrd
  have hsr : Real.log n / n ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one (Real.log n / n)]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  have hr0 : 0 < r := by positivity
  have hnr : 1/(n:ℝ) ≤ 3/2 * r := by
    calc 1/(n:ℝ) ≤ (3/2 * Real.log n) * (1/n) := le_mul_of_one_le_left (by positivity) hL1
      _ = 3/2 * (Real.log n / n) := by ring
      _ ≤ _ := by gcongr
  have h2 : 16 / (n:ℝ)^2 ≤ 16 * (1/n) := by
    rw [mul_one_div]; gcongr; exact le_self_pow₀ hn1 (by norm_num)
  have hQr : r ≤ Q * r := le_mul_of_one_le_left hr0.le p1
  calc _ ≤ 5 * lam * ((4 * K + 8) * Q * r) + 5 * lam * (3/2 * (Q * r)) + 16 * (3/2 * r) * (3 * Q) := by
        refine add_le_add (add_le_add (by gcongr) ?_) ?_
        · rw [div_eq_mul_one_div]; gcongr; linarith
        · calc _ ≤ 16 / (n:ℝ)^2 * (3 * Q) := by gcongr; linarith
            _ ≤ _ := by gcongr; exact h2.trans (by gcongr)
    _ = (lam * (20 * K + 47.5) + 72) * Q * r := by ring
    _ ≤ _ := by gcongr; norm_num

end OracleCount.PrunedTree.Flat
