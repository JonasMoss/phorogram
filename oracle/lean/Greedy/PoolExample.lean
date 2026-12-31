import Greedy.PoolAny

/-!
# The density 1/2 + x with the odd numbers as starts

The k = ⌊log₂ n⌋ odd numbers from 1 on satisfy the conditions of Greedy/PoolAny.lean, and so do the k
odd numbers from 3 on.
-/

open Filter MeasureTheory GreedyAffine GreedyLimits GreedyMany
open scoped Topology
noncomputable section
namespace GreedyPool

/-- The k odd numbers from 2a+1 on. -/
def odds (a k : ℕ) : List ℕ := (List.range k).map fun i => 2*(a+i)+1

theorem odds_max (a k : ℕ) : (odds a k).foldr max 0 ≤ 2*(a+k) := by
  have : ∀ l : List ℕ, (∀ j ∈ l, j ≤ 2*(a+k)) → l.foldr max 0 ≤ 2*(a+k) := by
    intro l; induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      exact max_le (h x (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
  refine this _ fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  omega

theorem odds_card (a k : ℕ) : ((odds a k).map GreedyStarts.oddPart).toFinset.card = k := by
  have h : (odds a k).map GreedyStarts.oddPart = odds a k := by
    unfold odds
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have ht := Nat.trailingZeros_eq_zero_of_mod_eq (n := 2*(a+i)+1) (by omega)
    simp [Function.comp, GreedyStarts.oddPart, ht]
  rw [h, List.toFinset_card_of_nodup]
  · simp [odds]
  · exact List.nodup_range.map (by intro i j hij; dsimp at hij; omega)

/-- Consecutive odd numbers are good starts if their number grows and is o(n^(1/3)). -/
theorem odds_starts (a : ℕ) {K : ℕ → ℕ} (hk : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Starts fun n => odds a (K n) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨Eventually.of_forall fun n j hj => ?_, ?_, by simpa only [odds_card] using hk⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hj; omega
  · have h := (((tendsto_const_nhds (x := (a:ℝ))).div_atTop ht).add hs).const_mul 2
    rw [add_zero, mul_zero] at h
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
    rw [← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast odds_max a (K n)

theorem log_starts (a : ℕ) : Starts fun n => odds a (Nat.log 2 n) := by
  refine odds_starts a ?_ ?_
  · refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (2^m)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  · have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (1/Real.log 2)
    rw [mul_zero] at h
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : (Nat.log 2 n:ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
    rw [Function.comp, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hl]
    exact h1

theorem line_one : line 1 = fun x => 1/2 + x := by funext x; unfold line; ring

theorem example_odds (a : ℕ) : ReachesBest (fun x => 1/2 + x) (fun n => odds a (Nat.log 2 n))
    (OracleCount.SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ)) := by
  have h := greedy_starts one_pos one_le_two (log_starts a)
  simpa only [coefficient, line_one, mul_one] using h

/-- The density 1/2 + x and the starts 1, 3, 5, ..., 2⌊log₂ n⌋ - 1. -/
theorem greedy_starts_example : ReachesBest (fun x => 1/2 + x) (fun n => odds 0 (Nat.log 2 n))
    (OracleCount.SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ)) := example_odds 0

/-- The density 1/2 + x and the starts 3, 5, 7, ..., 2⌊log₂ n⌋ + 1. No tree starts from one bin. -/
theorem greedy_starts_without_one :
    ReachesBest (fun x => 1/2 + x) (fun n => odds 1 (Nat.log 2 n))
      (OracleCount.SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ)) := example_odds 1

end GreedyPool
