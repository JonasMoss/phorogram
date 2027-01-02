module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Counting successful changes

See `oracle/notes/knot-stein.md`, "Counting the successful changes".
The success events are common to every partition. Only the small-ball
estimate is union-bounded over the deterministic list. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Real Filter

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {p T C K L : ℝ}

/-- The blocks in which an event occurs. -/
def hits (E : Fin n → Set Ω) (ω : Ω) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ω ∈ E j

omit [MeasurableSpace Ω] in
theorem mem_hits {E : Fin n → Set Ω} {ω : Ω} {j : Fin n} : j ∈ hits E ω ↔ ω ∈ E j := by
  classical
  simp [hits]

/-- Chebyshev is enough for successes since the same event works for all candidates. -/
theorem few_successes (E : Fin n → Set Ω) (hn : 0 < n) (hp : 0 < p)
    (hm : ∀ j, MeasurableSet (E j)) (hi : iIndepSet E P)
    (hs : ∀ j, p ≤ P.real (E j)) :
    P.real {ω | ((hits E ω).card : ℝ) < p*n/2} ≤ 4/(p^2*n) := by
  classical
  let X (j : Fin n) := (E j).indicator (fun _ => (1:ℝ))
  have hX (j : Fin n) : MemLp (X j) 2 P :=
    memLp_indicator_const _ (hm j).nullMeasurableSet _ (.inr (measure_ne_top _ _))
  have he (j : Fin n) : (∫ ω, X j ω ∂P) = P.real (E j) := integral_indicator_one (hm j)
  have hv (j : Fin n) : Var[X j; P] ≤ 1 := by
    have hsq : X j ^ 2 = X j := by
      ext ω
      simp only [Pi.pow_apply, X, Set.indicator]
      split_ifs <;> norm_num
    apply (variance_le_expectation_sq (hX j).aestronglyMeasurable).trans
    rw [hsq, he]
    exact measureReal_le_one
  have hvar : Var[∑ j, X j; P] ≤ n := by
    rw [IndepFun.variance_sum (fun i _ => hX i)
      fun _ _ _ _ hij => (hi.iIndepFun_indicator (β := ℝ)).indepFun hij]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
  have hmean : p*n ≤ ∫ ω, (∑ j, X j) ω ∂P := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX i).integrable (by norm_num)]
    simp_rw [he]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  have hc := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ (fun i _ => hX i))
    (by positivity : 0 < p*n/2)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans ?_)
  · intro ω hω
    have hcard : (∑ j, X j) ω = ((hits E ω).card : ℝ) := by
      rw [Finset.sum_apply]
      simp only [X, Set.indicator, Finset.sum_boole, hits]
    change ((hits E ω).card : ℝ) < p*n/2 at hω
    change p*n/2 ≤ |(∑ j, X j) ω - _|
    rw [hcard]
    apply le_trans _ (neg_le_abs _)
    linarith
  · rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg ..) (sq_nonneg _))]
    apply (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans
    apply le_of_eq
    field_simp
    ring

/-- Independence is only required within the tests for a single candidate. -/
theorem many_failures (E : Fin n → Set Ω) {r : ℝ} (hr : 0 ≤ r)
    (hi : iIndepSet E P) (he : ∀ j, P.real (E j) ≤ exp (-r)) :
    P.real {ω | p*n/4 ≤ ((hits E ω).card : ℝ)} ≤ exp (n * log 2 - r*(p*n/4)) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powerset.filter fun a => p*n/4 ≤ (a.card : ℝ)
  have hsub : {ω | p*n/4 ≤ ((hits E ω).card : ℝ)} ⊆ ⋃ a ∈ A, ⋂ j ∈ a, E j := by
    intro ω hω
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.subset_univ (hits E ω)), hω⟩) ?_
    exact Set.mem_iInter₂.mpr fun j hj => mem_hits.mp hj
  have hone (a : Finset (Fin n)) (ha : a ∈ A) :
      P.real (⋂ j ∈ a, E j) ≤ exp (-(r*(p*n/4))) := by
    rw [Measure.real_def, hi.meas_biInter, ENNReal.toReal_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun j _ => he j).trans
    rw [Finset.prod_const, ← exp_natCast_mul, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp ha).2 hr]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg, exp_add, exp_natCast_mul,
    exp_log (by norm_num)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hcard : A.card ≤ 2^n := by
    apply (Finset.card_filter_le ..).trans
    simp
  exact_mod_cast hcard


/-- Local gain threshold tuned to the logarithmic list size per unit length. -/
def rate (p T C : ℝ) := 4*(2*T*C + log 2 + 1)/p

def epsilon (p T K C : ℝ) := (exp (-(rate p T C)) / K)^2

def c₁ (p T K : ℝ) := p/(8*T*K^2) * exp (-8*(log 2 + 1)/p)

def c₂ (p T : ℝ) := 16*T/p

theorem rate_pos (hp : 0 < p) (hT : 0 < T) (hC : 0 ≤ C) : 0 < rate p T C := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  unfold rate
  positivity

theorem epsilon_spec (hp : 0 < p) (hT : 0 < T) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    0 < epsilon p T K C ∧ epsilon p T K C ≤ 1 ∧
    K * √(epsilon p T K C) = exp (-(rate p T C)) := by
  have hK' : 0 < K := by linarith
  unfold epsilon
  refine ⟨by positivity, ?_, ?_⟩
  · have hq : exp (-rate p T C) / K ≤ 1 := by
      rw [div_le_iff₀ hK', one_mul]
      exact (exp_le_one_iff.mpr (by linarith [rate_pos hp hT hC])).trans hK
    exact pow_le_one₀ (by positivity) hq
  · rw [sqrt_sq (by positivity)]
    field_simp

theorem tuned (p T K C : ℝ) :
    c₁ p T K * exp (-c₂ p T * C) = p/(8*T) * epsilon p T K C := by
  unfold c₁ c₂ epsilon rate
  rw [mul_assoc, ← exp_add, div_pow, ← exp_natCast_mul]
  push_cast
  rw [show -8*(log 2 + 1)/p + -(16*T/p)*C = 2 * -(4*(2*T*C+log 2+1)/p) by ring]
  ring

def error (p : ℝ) (n : ℕ) := 4/(p^2*n) + exp (-(n:ℝ))

theorem error_tendsto (p : ℝ) : Tendsto (error p) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => 4/p^2/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  unfold error
  simpa only [div_div, zero_add] using h.add he


/-- Finite-sample form of (10), before specialising to the geometry of partitions.
The event is bounded by outer probability, so the comparison can even use a
pathwise supremum before establishing its measurability. -/
theorem block_comparison (s : Finset ι) (E : Fin n → Set Ω)
    (D : ι → Fin n → Set Ω) (gap : ι → Ω → ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hn : 0 < n) (hL : L ≤ 2*T*n) (hc : (s.card:ℝ) ≤ exp (C*L))
    (hm : ∀ j, MeasurableSet (E j)) (hi : iIndepSet E P)
    (hs : ∀ j, p ≤ P.real (E j)) (hdi : ∀ i ∈ s, iIndepSet (D i) P)
    (hd : ∀ i ∈ s, ∀ j, P.real (D i j) ≤ K * √(epsilon p T K C))
    (hg : ∀ i ∈ s, ∀ ω (A : Finset (Fin n)), (∀ j ∈ A, ω ∈ E j ∧ ω ∉ D i j) →
      epsilon p T K C * A.card ≤ gap i ω) :
    P.real {ω | ∃ i ∈ s, gap i ω < c₁ p T K * exp (-c₂ p T * C) * L} ≤ error p n := by
  classical
  let B (i : ι) := {ω | p*n/4 ≤ ((hits (D i) ω).card:ℝ)}
  let U := {ω | ((hits E ω).card:ℝ) < p*n/2}
  obtain ⟨he, _, heq⟩ := epsilon_spec hp hT hK hC
  have hsub : {ω | ∃ i ∈ s, gap i ω < c₁ p T K * exp (-c₂ p T * C) * L} ⊆
      U ∪ ⋃ i ∈ s, B i := by
    rintro ω ⟨i, his, hw⟩
    by_cases h : ω ∈ U
    · exact .inl h
    by_cases h' : ω ∈ B i
    · exact .inr (Set.mem_biUnion his h')
    change ¬ ((hits E ω).card:ℝ) < p*n/2 at h
    change ¬ p*n/4 ≤ ((hits (D i) ω).card:ℝ) at h'
    let A := hits E ω \ hits (D i) ω
    have ha : p*n/4 ≤ (A.card:ℝ) := by
      have hx : (hits E ω).card ≤ A.card + (hits (D i) ω).card := by
        rw [Finset.card_sdiff_add_card]
        exact Finset.card_le_card Finset.subset_union_left
      have hx' : ((hits E ω).card:ℝ) ≤ (A.card:ℝ) + (hits (D i) ω).card := by exact_mod_cast hx
      linarith
    apply False.elim
    apply hw.not_ge
    apply le_trans _ (hg i his ω A (fun j hj => by simpa [A, mem_hits] using hj))
    rw [tuned p T K C]
    calc
      _ ≤ p/(8*T) * epsilon p T K C * (2*T*n) := by gcongr
      _ = epsilon p T K C * (p*n/4) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add (few_successes E hn hp hm hi hs)
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hd' (i) (his : i ∈ s) : P.real (B i) ≤ exp (n * log 2 - rate p T C*(p*n/4)) :=
    many_failures (D i) (rate_pos hp hT hC).le (hdi i his)
      (fun j => (hd i his j).trans_eq heq)
  apply (Finset.sum_le_sum hd').trans
  rw [Finset.sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  have hv : rate p T C * (p*n/4) = (2*T*C + log 2 + 1)*n := by
    unfold rate
    field_simp
  rw [hv]
  linarith [mul_le_mul_of_nonneg_left hL hC]

end OracleCount.Knot.ListGap
