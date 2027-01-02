import Greedy.BlockSteep

/-!
# The slope of a fitted line, and blocks with a bad fit

The chord slope of a block is the mean of the derivative g. A line that is close to f on the block has
nearly this slope (`slope_close`). An envelope for good lines is extended to all samples by keeping the
block whole when the line is bad (`mixed`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- The slope of the chord of f on [P,Q]. -/
def chord (f : ℝ → ℝ) (P Q : ℝ) : ℝ := (f Q - f P)/(Q-P)

theorem line_sq (u v P Q : ℝ) (h : P ≤ Q) : v^2*(Q-P)^3 ≤ 12*∫ x in P..Q, (lineAt u v x)^2 := by
  have e : ∫ x in P..Q, (lineAt u v x)^2 = (u^2*Q+u*v*Q^2+v^2*Q^3/3) - (u^2*P+u*v*P^2+v^2*P^3/3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => u^2*x+u*v*x^2+v^2*x^3/3) (fun x _ => ?_)
      (((lineAt_cont u v).pow 2).intervalIntegrable _ _)
    have := (((hasDerivAt_id x).const_mul (u^2)).add ((hasDerivAt_pow 2 x).const_mul (u*v))).add
      (((hasDerivAt_pow 3 x).const_mul (v^2)).div_const 3)
    refine HasDerivAt.congr_deriv (f := fun x => u^2*x+u*v*x^2+v^2*x^3/3) this ?_
    unfold lineAt; simp; ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u+v*(P+Q)/2))]

/-- The chord is close to f if the derivative is close to its mean. -/
theorem chord_err {f g : ℝ → ℝ} (hD : Dens f g) {P Q : ℝ} (h : P < Q) :
    (∫ x in P..Q, (f x - lineAt (f P - chord f P Q*P) (chord f P Q) x)^2) ≤
      (Q-P)^2*∫ x in P..Q, (g x - chord f P Q)^2 := by
  set β := chord f P Q
  have hi : ∀ a b, IntervalIntegrable (fun x => g x - β) volume a b := fun a b => (hD.int a b).sub intervalIntegrable_const
  have hs : ∀ a b, IntervalIntegrable (fun x => (g x - β)^2) volume a b := fun a b => by
    have h1 : IntervalIntegrable (fun x => g x^2 - 2*β*g x + β^2) volume a b :=
      ((hD.sq a b).sub ((hD.int a b).const_mul _)).add intervalIntegrable_const
    exact h1.congr fun x _ => by ring
  have hx : ∀ x ∈ Icc P Q, (f x - lineAt (f P - β*P) β x)^2 ≤ (Q-P)*∫ x in P..Q, (g x - β)^2 := by
    intro x hx
    have h0 : 0 ≤ ∫ x in P..Q, (g x - β)^2 := intervalIntegral.integral_nonneg h.le fun x _ => sq_nonneg _
    have e : f x - lineAt (f P - β*P) β x = ∫ t in P..x, (g t - β) := by
      rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← hD.ftc, intervalIntegral.integral_const,
        smul_eq_mul]; unfold lineAt; ring
    rw [e]
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, intervalIntegral.integral_same]
      rw [zero_pow two_ne_zero]; exact mul_nonneg (sub_nonneg.mpr h.le) h0
    refine (integral_cauchy h1 (hi _ _) (hs _ _)).trans ?_
    exact mul_le_mul (by linarith [hx.2]) (intervalIntegral.integral_mono_interval le_rfl h1.le hx.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hs _ _))
      (intervalIntegral.integral_nonneg h1.le fun x _ => sq_nonneg _) (sub_nonneg.mpr h.le)
  refine (intervalIntegral.integral_mono_on h.le (((hD.cont.sub (lineAt_cont _ _)).pow 2).intervalIntegrable _ _)
    intervalIntegrable_const hx).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem slope_close {f : ℝ → ℝ} (hf : Continuous f) {P Q a β a' β' t : ℝ} (h : P ≤ Q)
    (h1 : (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ t) (h2 : (∫ x in P..Q, (f x - lineAt a' β' x)^2) ≤ t) :
    (β-β')^2*(Q-P)^3 ≤ 48*t := by
  have hi : ∀ a β, IntervalIntegrable (fun x => (f x - lineAt a β x)^2) volume P Q := fun a β =>
    ((hf.sub (lineAt_cont a β)).pow 2).intervalIntegrable _ _
  have h3 : (∫ x in P..Q, (lineAt (a-a') (β-β') x)^2) ≤ ∫ x in P..Q, (2*(f x - lineAt a β x)^2 + 2*(f x - lineAt a' β' x)^2) :=
    intervalIntegral.integral_mono_on h (((lineAt_cont _ _).pow 2).intervalIntegrable _ _)
      (((hi a β).const_mul 2).add ((hi a' β').const_mul 2)) fun x _ => by
        have e : lineAt (a-a') (β-β') x = (f x - lineAt a' β' x) - (f x - lineAt a β x) := by unfold lineAt; ring
        rw [e]; nlinarith [sq_nonneg ((f x - lineAt a' β' x) + (f x - lineAt a β x))]
  rw [intervalIntegral.integral_add ((hi a β).const_mul 2) ((hi a' β').const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  have := line_sq (a-a') (β-β') P Q h
  linarith

/-- For lines that depend on the sample: a partition of the block in every pool, with loss at most c(X). -/
def Serves (f : ℝ → ℝ) (n : ℕ) (P Q : ℝ) (js : List ℕ) (a β : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ pick : ℕ → Rule (List.ofFn X),
    (∀ j ∈ js, Greedy (lineAt (a X) (β X)) (pick j)) → ∀ p q : Cut (List.ofFn X), p.x = P → q.x = Q →
      ∀ S : Set (Cut (List.ofFn X)), (∀ j ∈ js, treeOn (pick j) P Q j ⊆ S) → Piece f S p q (c X)

/-- **Mixing.** -/
theorem mixed : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v p : ℝ, ∀ js : List ℕ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 1 ≤ n*v*(Q-P) →
    ∀ (Ok : ℝ → ℝ → Prop) (a β c : (Fin n → ℝ) → ℝ), Integrable c (iidLaw (densLaw f) n) →
      (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c X) → Covers f n P Q js Ok c →
      (iidLaw (densLaw f) n).real {X | ¬Ok (a X) (β X)} ≤ p →
      ∃ c' : (Fin n → ℝ) → ℝ, Integrable c' (iidLaw (densLaw f) n) ∧ (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c' X) ∧
        n*∫ X, c' X ∂iidLaw (densLaw f) n ≤ n*∫ X, c X ∂iidLaw (densLaw f) n +
          n*(Q-P)^2*(∫ x in P..Q, g x^2)*p + C*v ∧
        Serves f n P Q js a β c' := by
  obtain ⟨C, hC, H⟩ := whole
  refine ⟨C, hC, fun f g hD n hn P Q v p js hP hPQ hQ hv hnv Ok a β c c1 c2 c3 hp => ?_⟩
  have := hD.prob
  have hv0 : 0 ≤ v := (hD.nonneg P).trans (hv P ⟨le_rfl, hPQ.le⟩)
  obtain ⟨w, w1, w2, w3, w4⟩ := H f g hD n hn P Q v js hP hPQ hQ hv hnv
  set B := toMeasurable (iidLaw (densLaw f) n) {X | ¬Ok (a X) (β X)}
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBp : (iidLaw (densLaw f) n).real B ≤ p := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hp
  have i2 : Integrable (B.indicator w) (iidLaw (densLaw f) n) := w2.indicator hB
  refine ⟨fun X => c X + B.indicator w X, c1.add i2, ?_, ?_, ?_⟩
  · filter_upwards [c2] with X hX
    exact add_nonneg hX (indicator_nonneg (fun X _ => w1 X) X)
  · rw [integral_add c1 i2, integral_indicator hB, mul_add, add_assoc]
    refine add_le_add_right ((w3 B).trans (add_le_add ?_ ?_)) _
    · have : 0 ≤ ∫ x in P..Q, g x^2 := intervalIntegral.integral_nonneg hPQ.le fun x _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_left hBp (by positivity)
    · exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr measureReal_le_one)
  · filter_upwards [c2, c3, w4] with X h0 h1 h2 pick hpick p' q hp' hq S hS
    by_cases hX : X ∈ B
    · refine (h2 (a X) (β X) trivial pick hpick p' q hp' hq S hS).mono ?_
      rw [indicator_of_mem hX]; linarith
    · have hok : Ok (a X) (β X) := by
        by_contra hno; exact hX (subset_toMeasurable _ _ hno)
      refine (h1 (a X) (β X) hok pick hpick p' q hp' hq S hS).mono ?_
      rw [indicator_of_notMem hX, add_zero]

end GreedyBlock
