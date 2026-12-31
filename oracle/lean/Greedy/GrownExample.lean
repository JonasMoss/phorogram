import Greedy.GrownTheorem
import Greedy.GrownExists

/-!
# The density 1/2 + x

It meets the hypotheses of all theorems on grown trees, and the fitted trees exist on almost every
sample.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

/-- 1/2 + x. -/
def line (x : ℝ) : ℝ := 1/2 + x

theorem line_smooth : SmoothDensity line where
  smooth := by unfold line; fun_prop
  pos x hx := by unfold line; linarith [hx.1]
  mass := by
    unfold line
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp; norm_num

theorem line_ne : ∃ x ∈ Icc (0:ℝ) 1, line x ≠ line 0 := ⟨1, by simp, by norm_num [line]⟩

/-- Theorem 1 with least width n^(-1/3): the rate is n^(-2/3), and no constant can be removed. -/
example : ∃ (K₁ K₂ : ℝ) (N : ℕ), 0 < K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, N ≤ n → ∀ (w : ℝ) (k : ℕ),
    1 * (n:ℝ)^(-(1/3):ℝ) ≤ max w (k/n) → max w (k/n) ≤ 1 →
      RiskOrder line n K₁ K₂ (max w (k/n) ^ 2) fun _ => CartFit line 2 (floorRule w k) :=
  floor_order line_smooth line_ne one_pos zero_le_two

/-- Theorem 1 with a least count: ⌈n^(2/3)⌉ observations in each bin. -/
example : ∃ (K : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → RiskLe line n (K * (n:ℝ)^(-(2/3):ℝ)) fun _ =>
    CartFit line 0 (floorRule 0 ⌈(n:ℝ)^(2/3:ℝ)⌉₊) := by
  obtain ⟨K, N, H⟩ := floor_usual_rate line_smooth.h1 line_smooth.lower (C := 2) one_pos le_rfl
  refine ⟨K, max 1 N, fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
  have e : (n:ℝ)^(2/3:ℝ) / n = (n:ℝ)^(-(1/3):ℝ) := by
    rw [← Real.rpow_sub_one hn0.ne']; norm_num
  have h1 : 1 ≤ (n:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn.1) (by norm_num)
  refine H n hn.2 0 _ ?_ ?_
  · rw [one_mul, ← e]
    exact le_max_of_le_right (div_le_div_of_nonneg_right (Nat.le_ceil _) hn0.le)
  · refine max_le (by positivity) ?_
    rw [← e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one (by positivity :
      0 ≤ (n:ℝ)^(2/3:ℝ))]) hn0.le

/-- Theorem 3 with a quarter of the observations on each side. -/
example := balance_rate line_smooth.h1 line_smooth.lower (η := 1/4) (by norm_num) (by norm_num)

/-- Theorem 4, first case, with the fractions 0.25 and 0.4, price 2 and least width n^(-1/3). -/
example : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, RiskLe line n (K * (n:ℝ)^(-(2/3):ℝ)) fun _ l P r =>
    CartFit line 2 (menuRule {1/4, 2/5} ((n:ℝ)^(-(1/3):ℝ))) l P r ∨
      GlobalFit 2 (menuRule {1/4, 2/5} ((n:ℝ)^(-(1/3):ℝ))) l P r := by
  refine menu_usual_rate line_smooth.h1 ⟨1/4, by simp, by norm_num, by norm_num⟩ one_pos
    zero_le_two (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_add hn0]; norm_num

/-- On almost every sample all these fits exist, so the theorems are not empty. -/
theorem fits_exist {f : ℝ → ℝ} (hf : H1Density f) (n : ℕ) {w lam η : ℝ} {k : ℕ} (hw : 0 < w)
    (S : Finset ℝ) : ∀ᵐ Y ∂iidLaw (densLaw f) n, ∃ l r : Cut (List.ofFn Y), Root l r ∧
      (∀ s, s = lsScore ∨ s = logScore →
        (∀ A ∈ ({floorRule w k, floorRule 0 (k+1), realRule w, shareRule η, menuRule S w} :
          Set (Rule (List.ofFn Y))), ∃ T, Grown A (scoreGain s) l T r)) ∧
      (∀ T, (∃ P, BestPruning f l P T r) ∧
        ∀ s, ∃ P, MaxPriced s lam (fun P => Prunes P T) l P r) ∧
      ∃ P, GlobalFit lam (menuRule S w) l P r := by
  filter_upwards [exists_root_ae hf n] with Y ⟨l, r, hR⟩
  refine ⟨l, r, hR, fun s hs A hA => ?_, fun T => ⟨exists_bestPruning f T l r, fun s =>
    exists_priced (prunings_finite T) ⟨T, .refl T⟩ s lam l r⟩, exists_global S hw lam l r⟩
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact exists_grown_floor (.inl hw) l r
  · exact exists_grown_floor (.inr (by omega)) l r
  · exact exists_grown_real hw hs l r
  · exact exists_grown_share η l r
  · exact exists_grown_menu S hw l r

end GrownTree
