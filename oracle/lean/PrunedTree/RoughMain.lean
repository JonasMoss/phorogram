import PrunedTree.AnyTree
import PrunedTree.Main

/-! # The pruned tree for a density with a rough square

Theorem 10 of `oracle/entries/roughness.md`. Let the sums of b(f²)^(2/3) over disjoint intervals be at most V.
`rough_tree` has a tree of cost at most 60 (1+V)^(3/2) log n (log n / n)^(2/3). `absorb_rest` leads to the mean loss
of the pruned tree. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open SquareRisk (QDens)
open RoughRisk (Family rough)

variable {f : ℝ → ℝ} {n : ℕ} {V : ℝ}

/-- The intervals of one level are disjoint. -/
theorem level_rough (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) {j : ℕ} {K : Finset ℕ}
    (hK : K ⊆ range (2^j)) : ∑ k ∈ K, wild f (j,k)^(1/3:ℝ) ≤ V := by
  have h2 : (0:ℝ) < 2^j := by positivity
  set e : ℕ → ℝ × ℝ := fun k => ((k:ℝ)/2^j, ((k:ℝ)+1)/2^j) with he
  have hinj : Function.Injective e := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    simp only [he] at h1
    exact_mod_cast (div_left_inj₀ h2.ne').mp h1
  have hS : Family (K.image e) := by
    refine ⟨fun I hI => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hI
      have : ((k:ℝ)+1) ≤ 2^j := by exact_mod_cast mem_range.mp (hK hk)
      exact ⟨by positivity, by simp only [he]; gcongr; linarith, (div_le_one h2).mpr this⟩
    · rw [coe_image]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
      refine Set.disjoint_left.mpr fun x h1 h3 => hab ?_
      rw [← number_eq (j := j) (k := a) h1, number_eq (j := j) (k := b) h3]
  have := hV _ hS
  rwa [rough, sum_image hinj.injOn] at this

theorem nonneg_of_rough (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) : 0 ≤ V := by
  simpa [rough] using hV ∅ RoughRisk.family_empty

/-- The sum of the roots is at most a power of the sum of x^(1/3). -/
theorem sum_sqrt_le {K : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ k ∈ K, 0 ≤ x k) (h : ∑ k ∈ K, x k ^ (1/3:ℝ) ≤ V) :
    ∑ k ∈ K, √(x k) ≤ V^(3/2:ℝ) := by
  have h0 : ∀ k ∈ K, 0 ≤ x k ^ (1/3:ℝ) := fun k hk => Real.rpow_nonneg (hx k hk) _
  have hV : 0 ≤ V := (sum_nonneg h0).trans h
  calc _ ≤ ∑ k ∈ K, x k ^ (1/3:ℝ) * V^(1/2:ℝ) := sum_le_sum fun k hk => by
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

/-- The squared distances of the intervals of a level, by the second inequality. -/
theorem fine_level (h : QDens f) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) {j : ℕ} {K : Finset ℕ}
    (hK : K ⊆ range (2^j)) {d : ℝ} (hd0 : 0 ≤ d) (hd : ((2:ℝ)^j)⁻¹ ≤ d^2) :
    ∑ k ∈ K, rest f (j,k) ≤ d * V^(3/2:ℝ) := by
  have hr := fun k (hk : k ∈ K) => rest_ineq h (mem_range.mp (hK hk))
  calc _ ≤ ∑ k ∈ K, d * √(wild f (j,k)) := sum_le_sum fun k hk => by
        obtain ⟨h1, h2, -, h3⟩ := hr k hk
        refine (pow_le_pow_iff_left₀ h1 (by positivity) two_ne_zero).mp (h3.trans ?_)
        rw [mul_pow, Real.sq_sqrt h2]; gcongr
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sum_sqrt_le (fun k hk => (hr k hk).2.1) (level_rough hV hK)

/-- The integral of f² is bounded. -/
theorem square_bound (h : QDens f) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) :
    ∫ x in (0:ℝ)..1, f x ^ 2 ≤ 1 + V^(3/2:ℝ) := by
  have h1 := fine_level h hV (j := 0) (K := range (2^0)) Subset.rfl zero_le_one (by norm_num)
  have e : ∑ k ∈ range (2^0), rest f (0,k) = rest f (0,0) := by simp
  rw [e, rest_top h.l2] at h1; linarith

theorem power_facts (hV : 0 ≤ V) : 1 ≤ (1+V)^(3/2:ℝ) ∧ V ≤ (1+V)^(3/2:ℝ) ∧ V^(3/2:ℝ) ≤ (1+V)^(3/2:ℝ) := by
  have h : 1+V ≤ (1+V)^(3/2:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (1+V)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith, Real.rpow_le_rpow hV (by linarith) (by norm_num)⟩

/-- **A tree for a density with a rough square.** The constant does not depend on f. -/
theorem rough_tree (h : QDens f) (hV : ∀ S, Family S → rough (SquareRisk.sq f) S ≤ V) (hn : 2 ≤ n) :
    ∃ T, IsTree n T ∧ cost f n T ≤ 56 * (1+V)^(3/2:ℝ) * Real.log n * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨hL, hs, hs1, hL1, hr⟩ := rate_facts hn
  have hV0 := nonneg_of_rough hV
  obtain ⟨p1, p2, p3⟩ := power_facts hV0
  set s := Real.log n / n with hsd
  set r := s^(2/3:ℝ) with hrd
  set Q := (1+V)^(3/2:ℝ)
  have hr0 : 0 < r := by positivity
  obtain ⟨T, hT, hc⟩ := any_tree h.l2 hn (a := fun i => 2 * r * wild f i^(1/3:ℝ)) (A := 2 * r * V)
    (E := 1/n * V^(3/2:ℝ))
    (fun j k hk => mul_nonneg (by positivity) (Real.rpow_nonneg (rest_ineq h hk).2.1 _))
    (fun j k hk => price_cut h hk hsd.symm hs)
    (fun j => by rw [← mul_sum]; gcongr; exact level_rough hV Subset.rfl)
    (fun j hj => fine_level h hV Subset.rfl (by positivity) hj)
  refine ⟨T, hT, hc.trans ?_⟩
  have h3 : s ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  calc _ ≤ 2 * ((3/2 * Real.log n) * r) + 25 * Real.log n * (2 * r * V) + 9/4 * (Real.log n * r) * V^(3/2:ℝ) := by
        gcongr
        exact h3.trans (le_mul_of_one_le_left hr0.le hL1)
    _ = (3 * 1 + 50 * V + 9/4 * V^(3/2:ℝ)) * (Real.log n * r) := by ring
    _ ≤ (3 * Q + 50 * Q + 9/4 * Q) * (Real.log n * r) := by gcongr
    _ ≤ (56 * Q) * (Real.log n * r) := by gcongr; linarith
    _ = _ := by ring

/-- From a tree to the mean loss. -/
theorem absorb_rest (hV : 0 ≤ V) (hn : 2 ≤ n) {lam c F : ℝ} (hlam : 0 ≤ lam) (hF : F ≤ 1 + V^(3/2:ℝ))
    (h : c ≤ 56 * (1+V)^(3/2:ℝ) * Real.log n * (Real.log n / n)^(2/3:ℝ)) :
    100 * lam * c + 32 / n^4 * (1 + F) ≤
      (5600 * lam + 216) * (1+V)^(3/2:ℝ) * Real.log n * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨hL, hs, -, -, hr⟩ := rate_facts hn
  obtain ⟨p1, -, p3⟩ := power_facts hV
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : 32 / (n:ℝ)^4 ≤ 32 * (1/n) := by
    rw [mul_one_div]; gcongr; exact le_self_pow₀ hn1 (by norm_num)
  have h5 : 0 ≤ 1 + (1 + V^(3/2:ℝ)) := by positivity
  calc _ ≤ 100 * lam * (56 * (1+V)^(3/2:ℝ) * Real.log n * (Real.log n / n)^(2/3:ℝ)) +
        32 * (9/4 * (Real.log n * (Real.log n / n)^(2/3:ℝ))) * (3 * (1+V)^(3/2:ℝ)) := by
        refine add_le_add (by gcongr) ?_
        calc _ ≤ 32 / (n:ℝ)^4 * (1 + (1 + V^(3/2:ℝ))) := by gcongr
          _ ≤ 32 * (9/4 * (Real.log n * (Real.log n / n)^(2/3:ℝ))) * (1 + (1 + V^(3/2:ℝ))) := by
              gcongr; exact h4.trans (by gcongr)
          _ ≤ _ := by gcongr; linarith
    _ = _ := by ring

end OracleCount.PrunedTree.Good
