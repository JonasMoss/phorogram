module

public import Count.Limit
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Simultaneous Bernstein bounds for all dyadic catalogue entries,
including variance selection and summation over levels and list lengths. -/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount

/-- The finest admissible deterministic variance budget costs at most a
factor two and an additive floor. This includes the atom at zero. -/
theorem dyadic_budget {V : ℝ} (j : ℕ) (hV : V ∈ Set.Icc (0:ℝ) 1) :
    ∃ r ≤ j, V ≤ (1/2:ℝ)^r ∧ (1/2:ℝ)^r ≤ 2*V + (1/2:ℝ)^j := by
  let S := (Finset.range (j+1)).filter fun i => V ≤ (1/2:ℝ)^i
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S id
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hV.2⟩⟩
  obtain ⟨hk', hv⟩ := Finset.mem_filter.mp hk
  have hk'' := Finset.mem_range.mp hk'
  refine ⟨k, by omega, hv, ?_⟩
  by_cases heq : k = j
  · rw [heq]
    exact le_add_of_nonneg_left (by linarith [hV.1])
  have hnext : ¬ V ≤ (1/2:ℝ)^(k+1) := by
    intro hh
    exact (Nat.not_succ_le_self k)
      (hmax (k+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh⟩))
  rw [pow_succ] at hnext
  linarith [show 0 ≤ (1/2:ℝ)^j by positivity]

theorem peel_variance {ε x V M : ℝ} {j : ℕ} (hx : 0 ≤ x) (hV : V ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ r : ℕ, r ≤ j → V ≤ (1/2:ℝ)^r → |M| ≤ boundary ε ((1/2:ℝ)^r) x) :
    |M| ≤ boundary ε (2*V + (1/2:ℝ)^j) x := by
  obtain ⟨r, hr, hvr, hu⟩ := dyadic_budget j hV
  exact (h r hr hvr).trans (add_le_add_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hx)) _)

lemma exp_neg_nat_le_half_pow (j : ℕ) :
    exp (-(j:ℝ)) ≤ (1/2:ℝ)^j := by
  rw [show -(j:ℝ) = (j:ℝ)*(-1) by ring, exp_natCast_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

/-- Summing over all catalogue entries, including the j+1 variance budgets,
leaves a product of geometric weights in j and k. -/
theorem entropy_cost {D y : ℝ} {j k N : ℕ} (hy : 1 ≤ y)
    (hcard : (N : ℝ) ≤ exp (D * (k + 1 : ℝ) * (y + j + 1))) :
    (N:ℝ) * (j + 1 : ℝ) * (2 * exp (-(y + (D + 2) * (k + 1 : ℝ) * (y + j + 1)))) ≤
      2 * exp (-y) * (1/2:ℝ)^j * (1/2:ℝ)^k := by
  let z := D * (k + 1 : ℝ) * (y + j + 1)
  let x := y + (D + 2) * (k + 1 : ℝ) * (y + j + 1)
  calc
    _ ≤ exp z * exp j * (2 * exp (-x)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcard (add_one_le_exp j) (by positivity) (exp_pos _).le) (by positivity)
    _ = 2 * exp (z + j - x) := by rw [sub_eq_add_neg, exp_add, exp_add]; ring
    _ ≤ 2 * exp (-y - j - k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      unfold z x
      nlinarith [show 0 ≤ (k:ℝ)*j by positivity,
        show 0 ≤ (k:ℝ)*y from mul_nonneg (by positivity) (by linarith)]
    _ = 2 * exp (-y) * exp (-(j:ℝ)) * exp (-(k:ℝ)) := by
      simp only [sub_eq_add_neg, exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (exp_neg_nat_le_half_pow j) (by positivity))
      (exp_neg_nat_le_half_pow k) (by positivity) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Countably many events may be union-bounded without any independence. -/
theorem geometric_iUnion {E : ℕ → Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : ℕ, P.real (E j) ≤ c * (1/2:ℝ)^j) :
    P.real (⋃ j, E j) ≤ c * 2 := by
  have hn (j : ℕ) : 0 ≤ c * (1/2:ℝ)^j := by positivity
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left c
  calc
    _ ≤ ∑' j : ℕ, c * (1/2:ℝ)^j := by
      apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hn)
      rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
      exact (measure_iUnion_le _).trans (tsum_le_tsum fun i =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (hn i)).mpr (h i))
    _ = c * 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

/-- A simultaneous event at one fixed scale and list size. -/
theorem entropy_level {ε D y : ℝ} {I : Type*} [Fintype I] (j k : ℕ) (M V : I → Ω → ℝ)
    (hy : 1 ≤ y) (hD : 0 ≤ D)
    (hcard : (Fintype.card I : ℝ) ≤ exp (D * (k + 1 : ℝ) * (y + j + 1)))
    (htail : ∀ i, ∀ v x : ℝ, 0 < v → 0 < x →
      P.real {w | boundary ε v x < |M i w| ∧ V i w ≤ v} ≤ 2 * exp (-x)) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ 2 * exp (-y) * (1/2:ℝ)^j * (1/2:ℝ)^k ∧
      ∀ w ∈ G, ∀ i, V i w ∈ Set.Icc (0:ℝ) 1 →
        |M i w| ≤ boundary ε (2 * V i w + (1/2:ℝ)^j)
          (y + (D + 2) * (k + 1 : ℝ) * (y + j + 1)) := by
  let x := y + (D + 2) * (k + 1 : ℝ) * (y + j + 1)
  have hx : 0 < x := by
    have hy' : 0 < y := by linarith
    unfold x
    positivity
  obtain ⟨G, hm, hp, hg⟩ := bernstein_catalogue
    (fun p : I × Fin (j+1) => M p.1) (fun p => V p.1) (fun _ => ε)
    (fun p => (1/2:ℝ)^p.2.val) (fun _ => x)
    (fun p => htail p.1 _ _ (by positivity) hx) (hasSum_fintype _).summable
  refine ⟨G, hm, hp.trans ?_, ?_⟩
  · simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact entropy_cost hy hcard
  · intro w hw i hV
    exact peel_variance hx.le hV (fun r hr => hg w hw (i, ⟨r, by omega⟩))

/-- A single measurable event covers all deterministic lists across scales,
lengths and variance budgets. On this event the index can be chosen after
seeing the path, even if the selection is not measurable. -/
theorem entropy_catalogue {ε D y : ℝ} {I : ℕ → ℕ → Type*} [∀ j k, Fintype (I j k)]
    (M V : ∀ j k, I j k → Ω → ℝ) (hy : 1 ≤ y) (hD : 0 ≤ D)
    (hcard : ∀ j k : ℕ, (Fintype.card (I j k) : ℝ) ≤ exp (D * (k + 1 : ℝ) * (y + j + 1)))
    (htail : ∀ j k i, ∀ v x : ℝ, 0 < v → 0 < x →
      P.real {w | boundary ε v x < |M j k i w| ∧ V j k i w ≤ v} ≤ 2 * exp (-x)) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 8 * exp (-y) ∧
      ∀ w ∈ G, ∀ j k i, V j k i w ∈ Set.Icc (0:ℝ) 1 →
        |M j k i w| ≤ boundary ε (2 * V j k i w + (1/2:ℝ)^j)
          (y + (D + 2) * (k + 1 : ℝ) * (y + j + 1)) := by
  choose G hm hp hg using fun j k =>
    entropy_level j k (M j k) (V j k) hy hD (hcard j k) (htail j k)
  refine ⟨⋂ j, ⋂ k, G j k, MeasurableSet.iInter (fun j => MeasurableSet.iInter (hm j)), ?_, ?_⟩
  · rw [Set.compl_iInter, show 8 * exp (-y) = 4 * exp (-y) * 2 by ring]
    refine geometric_iUnion (by positivity) (fun j => ?_)
    rw [Set.compl_iInter,
      show 4 * exp (-y) * (1/2:ℝ)^j = 2 * exp (-y) * (1/2:ℝ)^j * 2 by ring]
    exact geometric_iUnion (by positivity) (hp j)
  · intro w hw j k
    exact hg j k w (Set.mem_iInter.mp (Set.mem_iInter.mp hw j) k)

end OracleCount
