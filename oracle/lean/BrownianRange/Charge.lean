module

public import BrownianRange.Knots
public import BrownianRange.ArcSeries
public import BrownianRange.Mean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # The mean of the charge -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {b δ T y : ℝ} {n : ℕ}

/-! ### Two geometric sums -/

theorem geo_one (hy : 0 < y) (M : ℕ) : ∑ m ∈ Finset.range M, exp (-y)^(m+1) ≤ 1/y := by
  have hr0 := exp_pos (-y)
  have hr1 : exp (-y) < 1 := exp_lt_one_iff.2 (by linarith)
  have h1 : ∑ m ∈ Finset.range M, exp (-y)^m ≤ (1 - exp (-y))⁻¹ :=
    ((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
      (tsum_geometric_of_lt_one hr0.le hr1)
  simp only [pow_succ, ← Finset.sum_mul]
  have h2 : (y+1) * exp (-y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp y) hr0.le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  have h3 := sub_pos.2 hr1
  calc _ ≤ (1 - exp (-y))⁻¹ * exp (-y) := by gcongr
    _ ≤ 1/y := by
      rw [inv_mul_eq_div, div_le_div_iff₀ h3 hy]; linarith

theorem geo_two (hy : 0 < y) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m:ℝ)+1)*exp (-y)^(m+1) ≤ 1/y^2 := by
  have hr0 := exp_pos (-y)
  have hr1 : exp (-y) < 1 := exp_lt_one_iff.2 (by linarith)
  have hn : ‖exp (-y)‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h1 : ∑ m ∈ Finset.range (M+1), (m:ℝ)*exp (-y)^m ≤ exp (-y)/(1-exp (-y))^2 :=
    (hs.summable.sum_le_tsum _ fun _ _ => by positivity).trans_eq hs.tsum_eq
  rw [Finset.sum_range_succ'] at h1
  push_cast at h1
  rw [zero_mul, add_zero] at h1
  refine h1.trans ?_
  have h3 := sub_pos.2 hr1
  have h4 : y * exp (-(y/2)) ≤ 1 - exp (-y) := by
    have h5 := self_le_sinh_iff.2 (by positivity : 0 ≤ y/2)
    rw [sinh_eq] at h5
    have h6 := mul_le_mul_of_nonneg_right h5 (exp_pos (-(y/2))).le
    have e1 : exp (y/2) * exp (-(y/2)) = 1 := by rw [← exp_add]; simp
    have e2 : exp (-(y/2)) * exp (-(y/2)) = exp (-y) := by rw [← exp_add]; congr 1; ring
    linarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow, show exp (-(y/2))^2 = exp (-y) by rw [sq, ← exp_add]; congr 1; ring] at h5
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### The probability that some cells have no zero -/

theorem resid_cont (w : Path) (hb : b ≠ 0) (T : ℝ) : Continuous (resid b T w) := by
  unfold resid
  exact ((fwd_cont w.continuous b).sub (bwd_cont w.continuous hb T)).div_const 2

theorem quiet_prob (hb : 0 < b) (hδ : 0 < δ) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j*δ < T) :
    wiener {W : Path | Quiet (resid b T W) δ i j} ≤
      ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(((j:ℝ)-i-1)*δ))))) := by
  have h1 : (i:ℝ)+2 ≤ j := by exact_mod_cast hij
  have hs : 0 < ((i:ℝ)+1)*δ := by positivity
  have hst : ((i:ℝ)+1)*δ < j*δ := mul_lt_mul_of_pos_right (by linarith) hδ
  have hsub : {W : Path | Quiet (resid b T W) δ i j} ⊆
      {W : Path | ∀ u ∈ Icc (((i:ℝ)+1)*δ) (j*δ), 0 < 1 * resid b T W u} ∪
      {W : Path | ∀ u ∈ Icc (((i:ℝ)+1)*δ) (j*δ), 0 < (-1) * resid b T W u} := by
    intro W hW
    have hc := resid_cont W hb.ne' T
    have hne : ∀ u ∈ Icc (((i:ℝ)+1)*δ) (j*δ), resid b T W u ≠ 0 := by
      intro u hu h0
      have hu0 : 0 ≤ u := hs.le.trans hu.1
      rcases hu.2.eq_or_lt with rfl | hlt
      · refine hW (j-1) (by omega) (by omega) ⟨_, ⟨?_, ?_⟩, h0⟩
        · rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
        · rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
      · have f1 := Nat.floor_le (div_nonneg hu0 hδ.le)
        have f2 := Nat.lt_floor_add_one (u/δ)
        rw [le_div_iff₀ hδ] at f1
        rw [div_lt_iff₀ hδ] at f2
        refine hW ⌊u/δ⌋₊ ?_ ?_ ⟨u, ⟨f1, f2.le⟩, h0⟩
        · exact Nat.lt_of_succ_le (Nat.le_floor (by rw [le_div_iff₀ hδ]; push_cast; exact hu.1))
        · have := f1.trans_lt hlt
          exact_mod_cast lt_of_mul_lt_mul_right this hδ.le
    have hp : IsPreconnected (Icc (((i:ℝ)+1)*δ) (j*δ)) := isPreconnected_Icc
    by_cases h : ∀ u ∈ Icc (((i:ℝ)+1)*δ) (j*δ), 0 < resid b T W u
    · left; intro u hu; rw [one_mul]; exact h u hu
    · right
      push Not at h
      obtain ⟨v, hv, hv0⟩ := h
      intro u hu
      by_contra h'
      have h2 : 0 ≤ resid b T W u := by linarith
      obtain ⟨x, hx, hx0⟩ := hp.intermediate_value hv hu hc.continuousOn ⟨hv0, h2⟩
      exact hne x hx hx0
  have hle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) := one_sign (T := T) hb hσ hs hst hj
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hle (Or.inl rfl)) (hle (Or.inr rfl))).trans (le_of_eq ?_)))
  rw [show (j:ℝ)*δ - ((i:ℝ)+1)*δ = ((j:ℝ)-i-1)*δ by ring]
  have : 0 ≤ arcsin (exp (-(2*b*(((j:ℝ)-i-1)*δ)))) := arcsin_nonneg.2 (exp_pos _).le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ### The mean -/

/-- The bound for lag l. -/
def lag (b δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m+2 => 2/π*arcsin (exp (-(2*b*((m+1)*δ))))

theorem lag_nonneg (b δ : ℝ) (l : ℕ) : 0 ≤ lag b δ l := by
  rcases l with _ | _ | m
  · simp [lag]
  · simp [lag]
  · have : 0 ≤ arcsin (exp (-(2*b*((m+1)*δ)))) := arcsin_nonneg.2 (exp_pos _).le
    unfold lag; positivity

theorem lag_prob (hb : 0 < b) (hδ : 0 < δ) {l j : ℕ} (hl : l ≤ j) (hj : j*δ < T) :
    wiener {W : Path | Quiet (resid b T W) δ (j-l) j} ≤ ENNReal.ofReal (lag b δ l) := by
  rcases l with _ | _ | m
  · simpa [lag] using prob_le_one
  · simpa [lag] using prob_le_one
  · refine (quiet_prob hb hδ (by omega) hj).trans (le_of_eq ?_)
    rw [Nat.cast_sub hl]; unfold lag; push_cast
    congr 6; ring

theorem indicator_mean (A : Set Path) (c : ℝ) :
    ∫⁻ W, (toMeasurable wiener A).indicator (fun _ => ENNReal.ofReal c) W ∂wiener =
      ENNReal.ofReal c * wiener A := by
  rw [lintegral_indicator (measurableSet_toMeasurable _ _), setLIntegral_const, measure_toMeasurable]

theorem row_mean (hb : 0 < b) (hδ : 0 < δ) {j : ℕ} (hj : j*δ < T) :
    ∃ F : Path → ℝ≥0∞, Measurable F ∧ (∀ W : Path, ENNReal.ofReal (row (resid b T W) δ j) ≤ F W) ∧
      ∫⁻ W, F W ∂wiener ≤
        ENNReal.ofReal (δ^3/2 * ∑ l ∈ Finset.range (j+2), ((l:ℝ)+1)*lag b δ l) := by
  classical
  let A (l : ℕ) : Set Path := {W | Quiet (resid b T W) δ (j-l) j}
  let c (l : ℕ) : ℝ := δ^3/2*((l:ℝ)+1)
  have hc (l) : 0 ≤ c l := by positivity
  have hm (l) : Measurable ((toMeasurable wiener (A l)).indicator fun _ => ENNReal.ofReal (c l)) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  refine ⟨fun W => ∑ l ∈ Finset.range (j+1),
    (toMeasurable wiener (A l)).indicator (fun _ => ENNReal.ofReal (c l)) W,
    Finset.measurable_sum _ fun l _ => hm l, fun W => ?_, ?_⟩
  · unfold row
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => by split_ifs <;> positivity]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with h
    · rw [indicator_of_mem (subset_toMeasurable _ _ h)]
    · simp
  · rw [lintegral_finsetSum _ fun l _ => hm l, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun l _ => by have := lag_nonneg b δ l; positivity]
    refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset
      (Finset.range_mono (by omega : j+1 ≤ j+2)))
    rw [indicator_mean, ← mul_assoc, ENNReal.ofReal_mul (hc l)]
    gcongr
    exact lag_prob hb hδ (by have := Finset.mem_range.1 hl; omega) hj

/-- The lag sum in terms of an upper bound for the arcsine. -/
theorem lag_sum (hb : 0 < b) (hδ : 0 < δ) {N : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) (j : ℕ) :
    δ^2 * ∑ l ∈ Finset.range (j+2), ((l:ℝ)+1)*lag b δ l ≤
      3*δ^2 + 2/π * ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1))^2 + δ*(2/(2*b*(2*k+1)))) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h1 : ∑ m ∈ Finset.range j, (((m+1+1:ℕ):ℝ)+1)*lag b δ (m+1+1) ≤ 2/π *
      ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1)*δ)^2 + 2/(2*b*(2*k+1)*δ)) := by
    calc _ ≤ ∑ m ∈ Finset.range j, 2/π * ∑ k ∈ Finset.range N,
          a k * (((m:ℝ)+1)*exp (-(2*b*(2*k+1)*δ))^(m+1) + 2*exp (-(2*b*(2*k+1)*δ))^(m+1)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h2 := harc (exp (-(2*b*((m+1)*δ)))) (exp_pos _).le
            (exp_le_one_iff.2 (by have : 0 ≤ 2*b*((m+1)*δ) := by positivity
                                  linarith))
          have h3 (k : ℕ) : exp (-(2*b*((m+1)*δ)))^(2*k+1) = exp (-(2*b*(2*k+1)*δ))^(m+1) := by
            rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
          simp only [h3] at h2
          rw [show lag b δ (m+1+1) = 2/π*arcsin (exp (-(2*b*((m+1)*δ)))) from rfl]
          calc _ ≤ (((m+1+1:ℕ):ℝ)+1)*(2/π*∑ k ∈ Finset.range N, a k *
                exp (-(2*b*(2*k+1)*δ))^(m+1)) := by gcongr
            _ = _ := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              push_cast; ring
      _ = 2/π * ∑ k ∈ Finset.range N, a k * ((∑ m ∈ Finset.range j,
            ((m:ℝ)+1)*exp (-(2*b*(2*k+1)*δ))^(m+1)) +
              2 * ∑ m ∈ Finset.range j, exp (-(2*b*(2*k+1)*δ))^(m+1)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          gcongr with k _
          · exact ha k
          · exact geo_two (by positivity) j
          · have := geo_one (y := 2*b*(2*k+1)*δ) (by positivity) j
            rw [show (2:ℝ)/(2*b*(2*k+1)*δ) = 2*(1/(2*b*(2*k+1)*δ)) by ring]
            linarith
  have h2 : δ^2 * (2/π * ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1)*δ)^2 + 2/(2*b*(2*k+1)*δ))) =
      2/π * ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1))^2 + δ*(2/(2*b*(2*k+1)))) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [← h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)
  rw [show lag b δ (0+1) = 1 from rfl, show lag b δ 0 = 1 from rfl]
  push_cast at h3 ⊢
  linarith

end OracleCount.BrownianRange
