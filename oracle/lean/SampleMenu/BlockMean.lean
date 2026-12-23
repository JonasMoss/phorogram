module

public import SampleMenu.Block
public import SampleMenu.Spread
public import SampleMenu.Window
public import Mathlib.Algebra.Order.Chebyshev

/-! # The mean error of a good block

`phase_mean`: the error `phaseErr` of a block has a mean of order √m, plus the differences between
the means of the phases. The mean from moving the points is small if there are many phases. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

/-- The mean cost of the phase j. -/
def phaseMean (f : ℝ → ℝ) (n : ℕ) (u d : ℝ) (K m j : ℕ) : ℝ :=
  ∫ X, opt (meshCost f X (phase u d K j)) m ∂iidLaw (densLaw f) n

/-- The bound for the mean error of a block. -/
def phaseBound (f g : ℝ → ℝ) (M : ℝ) (n : ℕ) (u d : ℝ) (K m : ℕ) (ε V κ b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K+1), (2 * (√(32 * supBd g * phaseMean f n u d K m j +
      (m+1)^2 * (M / √(n*d))) + |phaseMean f n u d K m j - V|) + 4 * (M * √m)) +
    3 * (κ*(m+1)/2 + (K+1) * (M/(ε^2*κ) * (m+1) * (1/K + 1/(n*d))^2)) + b

/-- The errors near the points of one phase. -/
theorem point_osc : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (z e : ℝ), 2 ≤ n →
    z ∈ Icc (0:ℝ) 1 → 0 ≤ e → supBd g * (2*e) ≤ 1/2 →
    ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (iidLaw (densLaw f) n) ∧
      Integrable (fun X => W X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, W X ^ 2 ∂iidLaw (densLaw f) n ≤ M * (n * (supBd g * (2*e)) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ y ∈ Icc (0:ℝ) 1, |y - z| ≤ e →
        (n * (cdfErr f X y - cdfErr f X z))^2 ≤ W X := by
  obtain ⟨M, hM, h⟩ := window_osc
  refine ⟨M, hM, fun f g hD n z e hn hz he hS => ?_⟩
  have hS0 := (supBd_pos g).le
  have h1 : max 0 (z-e) ≤ z := max_le hz.1 (by linarith)
  have h2 : z ≤ min 1 (z+e) := le_min hz.2 (by linarith)
  have h3 : min 1 (z+e) - max 0 (z-e) ≤ 2*e := by
    linarith [min_le_right 1 (z+e), le_max_right 0 (z-e)]
  have h3' := mul_le_mul_of_nonneg_left h3 hS0
  have h4 : 0 ≤ min 1 (z+e) - max 0 (z-e) := by linarith
  obtain ⟨W, a1, a2, a3, a4, -, a6⟩ := h f g hD n _ _ hn (le_max_left 0 (z-e)) (h1.trans h2)
    (min_le_left 1 (z+e)) (h3'.trans hS)
  refine ⟨W, a1, a2, a3, a4.trans (by gcongr), ?_⟩
  filter_upwards [a6] with X hX y hy hyz
  have h5 := abs_le.1 hyz
  have h6 : max 0 (z-e) ≤ y := max_le hy.1 (by linarith [h5.1])
  have h7 : y ≤ min 1 (z+e) := le_min hy.2 (by linarith [h5.2])
  rcases le_total y z with h8 | h8
  · refine le_of_eq_of_le ?_ (hX y z h6 h8 h2)
    rw [massErr_cdf f X h8]; ring
  · have := hX z y h1 h8 h7
    rwa [massErr_cdf f X h8] at this

theorem moveErr_sq {n m : ℕ} {d ε : ℝ} (W : ℕ → ℕ → ℝ) (j : ℕ) : moveErr n m d ε W j ^ 2 ≤
    (32/(ε*(n*d)))^2 * ((m+1) * ∑ i ∈ Finset.range (m+1), W j i ^ 2) := by
  rw [moveErr, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have := sq_sum_le_card_mul_sum_sq (s := Finset.range (m+1)) (f := fun i => W j i)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem phase_mean (hD : Dens f g) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n K m : ℕ) (u h d ε V κ b : ℝ), 2 ≤ n →
    0 ≤ u → u + h ≤ 1 → 0 < d → 0 < K → 0 < m → (m+2)*d ≤ h → 0 < ε → 0 < κ → 1 ≤ n*d →
    supBd g * (2*(2/K*d)) ≤ 1/2 → 0 ≤ b →
    ∃ W : (Fin n → ℝ) → ℕ → ℕ → ℝ, (∀ X j i, 0 ≤ W X j i) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, PhaseBd f X u d K m (W X)) ∧
      (∀ X, 0 ≤ phaseErr f X u d K m ε V (κ*(m+1)) b (W X)) ∧
      Integrable (fun X => phaseErr f X u d K m ε V (κ*(m+1)) b (W X)) (iidLaw (densLaw f) n) ∧
      ∫ X, phaseErr f X u d K m ε V (κ*(m+1)) b (W X) ∂iidLaw (densLaw f) n ≤
        phaseBound f g M n u d K m ε V κ b := by
  obtain ⟨M₀, hM₀, h0⟩ := point_osc
  obtain ⟨M₁, hM₁, h1⟩ := spread
  obtain ⟨M₂, hM₂, h2⟩ := winErr_mean hD
  have hS := supBd_pos g
  set S := supBd g with hSd
  refine ⟨1 + 512*M₀*(4*S+1)^2 + M₁*(S+1)^2 + M₂, by
    have : 0 ≤ M₀ := by linarith
    have : 0 ≤ 512*M₀*(4*S+1)^2 + M₁*(S+1)^2 := by positivity
    linarith, ?_⟩
  intro n K m u h d ε V κ b hn hu hu1 hd hK hm hh hε hκ hnd hSd hb
  set M := 1 + 512*M₀*(4*S+1)^2 + M₁*(S+1)^2 + M₂ with hMd
  have hM₀' : 0 ≤ M₀ := by linarith
  have c1 : 0 ≤ 512*M₀*(4*S+1)^2 := by positivity
  have c2 : 0 ≤ M₁*(S+1)^2 := by positivity
  have hM : 0 ≤ M := by linarith
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hwin (j : ℕ) (hj : j ≤ K) := phase_win (K := K) hu hu1 hd hK hh hj
  have hex (j i : ℕ) : ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧
      Integrable W (iidLaw (densLaw f) n) ∧ Integrable (fun X => W X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, W X ^ 2 ∂iidLaw (densLaw f) n ≤ M₀ * (n * (S * (2*(2/K*d))) + 1)^2 ∧
      (j ≤ K → i ≤ m → ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ y ∈ Icc (0:ℝ) 1,
        |y - phase u d K j i| ≤ 2/K*d →
        (n * (cdfErr f X y - cdfErr f X (phase u d K j i)))^2 ≤ W X) := by
    by_cases hij : j ≤ K ∧ i ≤ m
    · obtain ⟨W, a1, a2, a3, a4, a6⟩ := h0 f g hD n (phase u d K j i) (2/K*d) hn
        ((hwin j hij.1).1.mem hij.2) (by positivity) hSd
      exact ⟨W, a1, a2, a3, a4, fun _ _ => a6⟩
    · refine ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp, ?_, fun a b => absurd ⟨a, b⟩ hij⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
  choose Y hY0 hY1 hY2 hYe hYp using hex
  have hcell (j i : ℕ) : 1 ≤ n * (phase u d K j (i+1) - phase u d K j i) := by
    rw [phase, pt_succ, add_sub_cancel_left]; exact hnd
  -- the best cost
  have hΛ (j : ℕ) (hj : j ≤ K) : Integrable (fun X : Fin n → ℝ =>
      |opt (meshCost f X (phase u d K j)) m - V|) (iidLaw (densLaw f) n) ∧
      ∫ X, |opt (meshCost f X (phase u d K j)) m - V| ∂iidLaw (densLaw f) n ≤
        √(32 * S * phaseMean f n u d K m j + (m+1)^2 * (M / √(n*d))) +
          |phaseMean f n u d K m j - V| := by
    have hq := (hwin j hj).1
    have hi := meshOpt_integrable hD hn0 hq
    obtain ⟨B, hB⟩ := window_bdd (n := n) hD hq
    have hL2 : MemLp (fun X : Fin n → ℝ => opt (meshCost f X (phase u d K j)) m) 2
        (iidLaw (densLaw f) n) :=
      MemLp.of_bound (meshOpt_measurable hD.cont n hq).aestronglyMeasurable B
        (ae_of_all _ fun X => hB X)
    have h3 := h1 f g hD n m _ (n*d) hn0 hq hnd fun i _ => by
      rw [phase, pt_succ, add_sub_cancel_left]
    have h4 := dev_le hL2 h3
    refine ⟨(hi.sub (integrable_const V)).abs, ?_⟩
    have h5 : ∫ X, |opt (meshCost f X (phase u d K j)) m - V| ∂iidLaw (densLaw f) n ≤
        ∫ X, (|opt (meshCost f X (phase u d K j)) m - phaseMean f n u d K m j| +
          |phaseMean f n u d K m j - V|) ∂iidLaw (densLaw f) n :=
      integral_mono (hi.sub (integrable_const V)).abs
        ((hi.sub (integrable_const _)).abs.add (integrable_const _)) fun X => abs_sub_le _ _ _
    refine h5.trans ?_
    have h6 := integral_add (μ := iidLaw (densLaw f) n) (hi.sub (integrable_const
      (phaseMean f n u d K m j))).abs (integrable_const |phaseMean f n u d K m j - V|)
    rw [integral_const, probReal_univ, one_smul] at h6
    refine h6.trans_le ?_
    refine add_le_add (h4.trans (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))) le_rfl
    gcongr
    linarith
  have hE (j : ℕ) (hj : j ≤ K) := h2 n m _ hm hn0 (hwin j hj).1 fun i _ => hcell j i
  -- the points moved
  have hmv (j : ℕ) : Integrable (fun X => (32/(ε*(n*d)))^2 *
      ((m+1) * ∑ i ∈ Finset.range (m+1), Y j i X ^ 2)) (iidLaw (densLaw f) n) :=
    ((integrable_finsetSum _ fun i _ => hY2 j i).const_mul _).const_mul _
  have hmi (j : ℕ) : Integrable (fun X => moveErr n m d ε (fun j i => Y j i X) j ^ 2)
      (iidLaw (densLaw f) n) := by
    refine (hmv j).mono' ?_ (ae_of_all _ fun X => ?_)
    · exact (((integrable_finsetSum _ fun i _ => hY1 j i).const_mul _).aestronglyMeasurable).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact moveErr_sq _ j
  have hme (j : ℕ) : ∫ X, moveErr n m d ε (fun j i => Y j i X) j ^ 2 ∂iidLaw (densLaw f) n ≤
      2*(κ*(m+1)) * (M/(ε^2*κ) * (m+1) * (1/K + 1/(n*d))^2) := by
    refine (integral_mono (hmi j) (hmv j) fun X => moveErr_sq _ j).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hY2 j i]
    have h3 : ∑ i ∈ Finset.range (m+1), ∫ X, Y j i X ^ 2 ∂iidLaw (densLaw f) n ≤
        (m+1) * (M₀ * (n * (S * (2*(2/K*d))) + 1)^2) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hYe j i).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h4 : n * (S * (2*(2/K*d))) + 1 ≤ (n*d) * ((4*S+1) * (1/K + 1/(n*d))) := by
      have e : (n*d) * ((4*S+1) * (1/K + 1/(n*d))) =
          n * (S * (2*(2/K*d))) + 1 + (n*d/K + 4*S) := by field_simp; ring
      rw [e]
      have : 0 ≤ n*d/K + 4*S := by positivity
      linarith
    calc _ ≤ (32/(ε*(n*d)))^2 * ((m+1) * ((m+1) *
          (M₀ * ((n*d) * ((4*S+1) * (1/K + 1/(n*d))))^2))) := by
          have : 0 ≤ n * (S * (2*(2/K*d))) + 1 := by positivity
          gcongr
          exact h3.trans (by gcongr)
      _ = 2*(κ*(m+1)) * ((512*M₀*(4*S+1)^2)/(ε^2*κ) * (m+1) * (1/K + 1/(n*d))^2) := by
          field_simp; ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨fun X j i => Y j i X, fun X j i => hY0 j i X, ?_, fun X => ?_, ?_, ?_⟩
  · have h3 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j i, j ≤ K → i ≤ m → ∀ y ∈ Icc (0:ℝ) 1,
        |y - phase u d K j i| ≤ 2/K*d →
        (n * (cdfErr f X y - cdfErr f X (phase u d K j i)))^2 ≤ Y j i X := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
      by_cases hij : j ≤ K ∧ i ≤ m
      · filter_upwards [hYp j i hij.1 hij.2] with X hX _ _ using hX
      · exact ae_of_all _ fun X a b => absurd ⟨a, b⟩ hij
    filter_upwards [h3] with X hX j hj i hi using hX j i hj hi
  · unfold phaseErr
    have h3 : 0 ≤ ∑ j ∈ Finset.range (K+1), (2 * |opt (meshCost f X (phase u d K j)) m - V| +
        4 * winErr f X (phase u d K j) m) := Finset.sum_nonneg fun j hj => by
      have h5 := winErr_parts f X (hwin j (Finset.mem_range_succ_iff.1 hj)).1
      have h6 : 0 ≤ winErr f X (phase u d K j) m := add_nonneg h5.1 h5.2
      positivity
    positivity
  all_goals
    have i1 : Integrable (fun X => ∑ j ∈ Finset.range (K+1),
        (2 * |opt (meshCost f X (phase u d K j)) m - V| + 4 * winErr f X (phase u d K j) m))
        (iidLaw (densLaw f) n) := integrable_finsetSum _ fun j hj => by
      have hj' := Finset.mem_range_succ_iff.1 hj
      exact ((hΛ j hj').1.const_mul 2).add ((hE j hj').1.const_mul 4)
    have i2 : Integrable (fun X => ∑ j ∈ Finset.range (K+1),
        moveErr n m d ε (fun j i => Y j i X) j ^ 2 / (2*(κ*(m+1)))) (iidLaw (densLaw f) n) :=
      integrable_finsetSum _ fun j _ => (hmi j).div_const _
    have i3 := ((integrable_const (κ*(m+1)/2)).add i2).const_mul 3
  · exact (i1.add i3).add (integrable_const b)
  · have e1 := integral_add (i1.add i3) (integrable_const b)
    have e2 := integral_add i1 i3
    have e3 := integral_add (integrable_const (κ*(m+1)/2)) i2
    rw [integral_const, probReal_univ, one_smul] at e1 e3
    unfold phaseErr phaseBound
    simp only [Pi.add_apply] at e1 e2 e3
    have e5 (j : ℕ) (hj : j ∈ Finset.range (K+1)) : Integrable (fun X =>
        2 * |opt (meshCost f X (phase u d K j)) m - V| + 4 * winErr f X (phase u d K j) m)
        (iidLaw (densLaw f) n) := ((hΛ j (Finset.mem_range_succ_iff.1 hj)).1.const_mul 2).add
      ((hE j (Finset.mem_range_succ_iff.1 hj)).1.const_mul 4)
    rw [e1, e2, integral_const_mul, e3, integral_finsetSum _ fun j _ => (hmi j).div_const _,
      integral_finsetSum _ e5]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun j hj => ?_)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))) le_rfl
    · have hj' := Finset.mem_range_succ_iff.1 hj
      have e4 := integral_add ((hΛ j hj').1.const_mul 2) ((hE j hj').1.const_mul 4)
      rw [integral_const_mul, integral_const_mul] at e4
      refine e4.trans_le (add_le_add (mul_le_mul_of_nonneg_left (hΛ j hj').2 zero_le_two)
        (mul_le_mul_of_nonneg_left ((hE j hj').2.trans ?_) (by norm_num)))
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · refine (Finset.sum_le_card_nsmul _ _ (M/(ε^2*κ) * (m+1) * (1/K + 1/(n*d))^2)
        fun j _ => ?_).trans_eq ?_
      · rw [integral_div, div_le_iff₀ (by positivity)]
        exact (hme j).trans_eq (by ring)
      · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

end OracleCount.SampleMenu
