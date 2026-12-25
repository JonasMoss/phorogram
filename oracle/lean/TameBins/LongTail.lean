module

public import TameBins.LongInterface
public import TameBins.CriticalCutSup
public import TameBins.NormalGrid
import Count.Bernstein
import Mathlib.Tactic

/-!
# An exponential inequality for the count errors at all distances

`dev f X b t` is the error of the count between `b` and `t`, and `pop f n b t` is the expected count.
`grid_tail` bounds the largest error on a finite grid that starts at `b` and stays in a set `S` with at
most 3/4 of the probability: Bernstein's inequality for the maximum in the Poisson model, and
`transfer_window`. `half_tail` passes to all dyadic distances from `b`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open OracleCount OracleCount.CLT
open FreeCuts (below)
open Profile.Tails.Cut (dev pop dist dist_mono)

variable {μ : Measure ℝ} {n N : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {S : Set ℝ}
  {b t u v x V : ℝ} {z : ℕ → ℝ}

/-- The interval between `b` and `t`. -/
def span (b t : ℝ) : Set ℝ := Ico (min b t) (max b t)

theorem span_comm (b t : ℝ) : span b t = span t b := by rw [span, span, min_comm, max_comm]

theorem span_of_le (h : b ≤ t) : span b t = Ico b t := by rw [span, min_eq_left h, max_eq_right h]

theorem span_self (b : ℝ) : span b b = ∅ := by simp [span]

theorem measurableSet_span : MeasurableSet (span b t) := measurableSet_Ico

/-- An additive function on the steps of a monotone or antitone sequence. -/
theorem sum_steps {F : Set ℝ → ℝ} (h0 : F ∅ = 0)
    (hF : ∀ a b c : ℝ, a ≤ b → b ≤ c → F (Ico a c) = F (Ico a b) + F (Ico b c))
    (hz : Monotone z ∨ Antitone z) (k : ℕ) :
    F (span (z 0) (z k)) = ∑ i ∈ Finset.range k, F (span (z i) (z (i + 1))) := by
  induction k with
  | zero => simp [span_self, h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases hz with hz | hz
    · rw [span_of_le (hz (Nat.zero_le _)), span_of_le (hz (Nat.zero_le _)),
        span_of_le (hz (Nat.le_succ _))]
      exact hF _ _ _ (hz (Nat.zero_le _)) (hz (Nat.le_succ _))
    · rw [span_comm, span_of_le (hz (Nat.zero_le (k + 1))), span_comm (z 0) (z k),
        span_of_le (hz (Nat.zero_le k)), span_comm (z k), span_of_le (hz (Nat.le_succ k)),
        add_comm (F _)]
      exact hF _ _ _ (hz (Nat.le_succ _)) (hz (Nat.zero_le _))

theorem steps_disjoint (hz : Monotone z ∨ Antitone z) :
    Pairwise fun i j => Disjoint (span (z i) (z (i + 1))) (span (z j) (z (j + 1))) := by
  rcases hz with hz | hz
  · intro i j hij
    rw [span_of_le (hz (Nat.le_succ _)), span_of_le (hz (Nat.le_succ _))]
    exact hz.pairwise_disjoint_on_Ico_succ hij
  · intro i j hij
    rw [span_comm, span_comm (z j), span_of_le (hz (Nat.le_succ _)), span_of_le (hz (Nat.le_succ _))]
    exact hz.pairwise_disjoint_on_Ico_succ hij

/-- The exponent. -/
def rateOf (V x : ℝ) : ℝ := min (x ^ 2 / V) x

theorem rateOf_pos (hV : 0 < V) (hx : 0 < x) : 0 < rateOf V x := lt_min (by positivity) hx

theorem rateOf_le : rateOf V x ≤ x := min_le_right _ _

theorem boundary_le (hV : 0 < V) (hx : 0 < x) : boundary 1 V (rateOf V x / 8) ≤ x := by
  have h1 : rateOf V x ≤ x ^ 2 / V := min_le_left _ _
  have h2 := rateOf_le (V := V) (x := x)
  have h3 : √(2 * V * (rateOf V x / 8)) ≤ x / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [le_div_iff₀ hV] at h1
    nlinarith
  unfold boundary; linarith

/-! ### The Poisson model -/

/-- The error of the count between `b` and `t` is at least `x`, inside of `S`. -/
def Off (μ : Measure ℝ) (n : ℕ) (S : Set ℝ) (V x b t : ℝ) : Set Batch :=
  {w | span b t ⊆ S ∧ n * μ.real (span b t) ≤ V ∧
    x ≤ |(countIn (span b t) w : ℝ) - n * μ.real (span b t)|}

theorem Off.measurable : MeasurableSet[countField S] (Off μ n S V x b t) := by
  by_cases h : span b t ⊆ S ∧ n * μ.real (span b t) ≤ V
  · have h1 := countIn_field measurableSet_span h.1
    have h2 : Measurable[countField S]
        fun w => |(countIn (span b t) w : ℝ) - n * μ.real (span b t)| := by
      have h3 : Measurable fun k : ℕ => |(k : ℝ) - n * μ.real (span b t)| :=
        measurable_of_countable _
      exact h3.comp h1
    have e : Off μ n S V x b t = (fun w => |(countIn (span b t) w : ℝ) -
        n * μ.real (span b t)|) ⁻¹' Ici x := by
      ext w; simp only [Off, mem_ofPred_eq, mem_preimage, mem_Ici]; tauto
    rw [e]; exact h2 measurableSet_Ici
  · have : Off μ n S V x b t = ∅ := eq_empty_of_forall_notMem fun w hw => h ⟨hw.1, hw.2.1⟩
    rw [this]; exact @MeasurableSet.empty _ (countField S)

theorem poisson_grid [IsProbabilityMeasure μ] (hz : Monotone z ∨ Antitone z) (hV : 0 < V)
    (hx : 0 < x) (n N : ℕ) (S : Set ℝ) :
    (poissonSample μ n).real (⋃ k ∈ Finset.range (N + 1), Off μ n S V x (z 0) (z k)) ≤
      2 * Real.exp (-(rateOf V x / 8)) := by
  set A : ℕ → Set ℝ := fun i => span (z i) (z (i + 1))
  have hA (i) : MeasurableSet (A i) := measurableSet_span
  have key := poisson_max_bernstein (P := poissonSample μ n) (n := N) (a := fun _ _ => 1) (b := 1)
    (v := V) (x := rateOf V x / 8) (X := fun i => countIn (A i))
    (r := fun i => n * (μ (A i)).toNNReal) (fun i _ => measurable_countIn (hA i))
    (fun i _ => countIn_law μ n (hA i)) (countIn_independent μ n (fun i : Fin N => hA i)
      fun i j hij => steps_disjoint hz fun h => hij (Fin.ext h)) (by simp) zero_le_one hV
      (by have := rateOf_pos hV hx; positivity)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans key
  intro w hw
  simp only [mem_iUnion, Finset.mem_range] at hw
  obtain ⟨k, hk, -, h1, h2⟩ := hw
  have e1 := sum_steps (F := fun S => (countIn S w : ℝ)) (by simp [countIn]) (fun a b c h h' => by
    rw [← Ico_union_Ico_eq_Ico h h', AlmostSure.countIn_union (by
      rw [Set.disjoint_left]; exact fun x hx hy => hx.2.not_ge hy.1)]; push_cast; rfl) hz k
  have e2 := sum_steps (F := fun S => (n:ℝ) * μ.real S) (by simp) (fun a b c h h' => by
    rw [← Ico_union_Ico_eq_Ico h h', measureReal_union (by
      rw [Set.disjoint_left]; exact fun x hx hy => hx.2.not_ge hy.1) measurableSet_Ico]; ring) hz k
  have e3 (i : ℕ) : ((n * (μ (A i)).toNNReal : ℝ≥0) : ℝ) = n * μ.real (A i) := by
    push_cast; rfl
  refine ⟨k, by omega, (boundary_le hV hx).trans (h2.trans (le_of_eq ?_)), le_trans (le_of_eq ?_) h1⟩
  · rw [e1, e2, compensated, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [one_mul, e3]
  · rw [e2, varianceSum]
    exact Finset.sum_congr rfl fun i _ => by rw [e3]; simp [A]

/-! ### Exactly `n` observations -/

theorem grid_tail : ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Set ℝ),
    MeasurableSet S → μ.real S ≤ 3 / 4 → ∀ z : ℕ → ℝ, Monotone z ∨ Antitone z → ∀ V x : ℝ, 0 < V →
      0 < x → ∀ n N : ℕ,
      (iidLaw μ n).real {X | ∃ k ≤ N, draw n X ∈ Off μ n S V x (z 0) (z k)} ≤
        C * Real.exp (-(rateOf V x / 8)) := by
  obtain ⟨C, hC, h⟩ := Normal.transfer_window (δ := 1 / 4) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  refine ⟨2 * C + Real.exp n₀, by positivity, fun μ _ S hS hμ z hz V x hV hx n N => ?_⟩
  have hexp := Real.exp_pos (-(rateOf V x / 8))
  set E := ⋃ k ∈ Finset.range (N + 1), Off μ n S V x (z 0) (z k)
  have e : {X | ∃ k ≤ N, draw n X ∈ Off μ n S V x (z 0) (z k)} = draw n ⁻¹' E := by
    ext X; simp [E]
  rw [e, add_mul]
  rcases le_or_gt n₀ n with hn | hn
  · have hE : MeasurableSet[countField S] E :=
      @Finset.measurableSet_biUnion _ _ (countField S) _ _ fun k _ => Off.measurable
    have hE' : MeasurableSet E := countField_le S _ hE
    have h1 := hn₀ n hn μ S hS (by linarith) (E.indicator 1)
      ((@measurable_const _ _ _ (countField S) (1:ℝ)).indicator hE)
      (fun w => indicator_nonneg (fun _ _ => zero_le_one) w)
      ((integrable_const (1:ℝ)).indicator hE')
    have h2 : (fun x => E.indicator (1 : Batch → ℝ) (draw n x)) = (draw n ⁻¹' E).indicator 1 := rfl
    rw [h2, integral_indicator_one (measurable_draw n hE'), integral_indicator_one hE'] at h1
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (poisson_grid (μ := μ) hz hV hx n N S) hC
    have := mul_pos (Real.exp_pos (n₀:ℝ)) hexp
    linarith
  · have h0 : 0 ≤ 2 * C * Real.exp (-(rateOf V x / 8)) := by positivity
    rcases le_or_gt x n with h1 | h1
    · have h2 : (1:ℝ) ≤ Real.exp n₀ * Real.exp (-(rateOf V x / 8)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h3 := rateOf_le (V := V) (x := x)
        have h4 : (n:ℝ) ≤ n₀ := by exact_mod_cast hn.le
        linarith [n.cast_nonneg (α := ℝ)]
      linarith [measureReal_le_one (μ := iidLaw μ n) (s := draw n ⁻¹' E)]
    · have h2 : draw n ⁻¹' E = ∅ := by
        refine eq_empty_of_forall_notMem fun X hX => ?_
        simp only [E, mem_preimage, mem_iUnion] at hX
        obtain ⟨k, -, -, -, h3⟩ := hX
        have h4 : (countIn (span (z 0) (z k)) (draw n X) : ℝ) ≤ n := by
          exact_mod_cast AlmostSure.countIn_le _ (draw n X)
        have h5 : (n:ℝ) * μ.real (span (z 0) (z k)) ≤ n :=
          mul_le_of_le_one_right n.cast_nonneg measureReal_le_one
        have h6 : 0 ≤ (n:ℝ) * μ.real (span (z 0) (z k)) := by positivity
        have h7 : (0:ℝ) ≤ countIn (span (z 0) (z k)) (draw n X) := Nat.cast_nonneg _
        have : |(countIn (span (z 0) (z k)) (draw n X) : ℝ) - n * μ.real (span (z 0) (z k))| ≤ n :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      rw [h2, measureReal_empty]
      positivity

end TameBins.Long
