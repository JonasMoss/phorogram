module
public import RegularSecond.AIC.Clipped

/-! # An upper tail for the original iid quadratic term on any regular grid
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

open Upper
variable {f f' : ℝ → ℝ} {m n : ℕ}

theorem single_cell (hf : UnitH1 f f') (hm : 0 < m) {x v : ℝ}
    (hx : 0 < x) (hv : 4*x ≤ v) (j : ℕ) (hp : n * pr f m j ≤ v) :
    (sampleLaw f n).real {X | 4*v*x ≤ xi f m X j ^ 2} ≤ 2 * exp (-x) := by
  have hv' : 0 < v := by linarith
  let θ := √(x/v)
  have ht : 0 < θ := by unfold θ; positivity
  have e : θ^2 = x/v := sq_sqrt (by positivity)
  have h : 2 * θ * 1 ≤ 1 := by
    have h1 : θ^2 ≤ 1/4 := by rw [e,div_le_iff₀ hv']; linarith
    nlinarith
  let g : ℝ → ℝ := fun y => if bin (1 / m) 0 y = (j:ℤ) then 1 else 0
  have hg : Measurable g := measurable_step _ _ fun k => if k = (j:ℤ) then (1:ℝ) else 0
  have eg (y : ℝ) : f y * g y = (ucell m j).indicator f y := by
    have hi : bin (1 / m) 0 y = (j:ℤ) ↔ y ∈ ucell m j := bin_eq_iff (by positivity)
    by_cases hy : bin (1 / m) 0 y = (j:ℤ)
    · rw [Set.indicator_of_mem (hi.mp hy)]; simp only [g,hy,ite_true,mul_one]
    · rw [Set.indicator_of_notMem fun h => hy (hi.mpr h)]; simp only [g,hy,ite_false,mul_zero]
  have h1 : ∫ y, f y * g y = pr f m j := by
    simp_rw [eg]; rw [integral_indicator (measurableSet_ucell m j)]; rfl
  have h2 : ∫ y, f y * g y ^ 2 = pr f m j := by
    rw [← h1]; congr 1; ext y; simp [g]
  have tail := hf.sum_tail hg (fun y => by simp only [g]; split <;> simp) ht.le h n (√(4*v*x))
  rw [h1,h2] at tail
  have := hf.isProbability_sample n
  refine (measureReal_mono ?_).trans (tail.trans ?_)
  · intro X hX
    change √(4*v*x) ≤ |(∑ i, g (X i)) - n * pr f m j|
    rw [show (∑ i, g (X i)) - n * pr f m j = xi f m X j from (xi_eq_sum f m X j).symm]
    exact sqrt_le_iff.mpr ⟨abs_nonneg _,by rw [sq_abs]; exact hX⟩
  · have a : θ * √(4*v*x) = 2*x := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,e,sq_sqrt (by positivity)]
      field_simp
      ring
    rw [a]
    have b : θ^2*(n*pr f m j) ≤ x :=
      (mul_le_mul_of_nonneg_left hp (sq_nonneg θ)).trans_eq (by rw [e,div_mul_cancel₀ _ hv'.ne'])
    gcongr
    linarith

def cap (F x : ℝ) (n m : ℕ) := 4*(n*(F/m)+4*x)*x

def radius (F x : ℝ) (n m : ℕ) :=
  2*(√((6*F*n^2/m+2*n)*x)+x*cap F x n m)

theorem upper_sum (hf : UnitH1 f f') :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {F x : ℝ}, 1 ≤ F → (∀ y, f y ≤ F) →
      ∀ {n m : ℕ}, 0 < n → 0 < m → 0 < x →
      (sampleLaw f n).real {X | n + radius F x n m ≤ ∑ j ∈ range m, xi f m X j ^ 2} ≤
        (K*√n + 2*m)*exp (-x) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K,hK,h⟩ := iid_transfer (dlaw f)
  refine ⟨K,hK,?_⟩
  intro F x hF hB n m hn hm hx
  have := hf.isProbability_sample n
  let B := cap F x n m
  let E := {b : Batch | n + radius F x n m ≤ clippedGrid f n m B b}
  have he : MeasurableSet E := by
    apply measurableSet_le measurable_const
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_of_countable fun i : ℕ => min (((i:ℝ) - n*pr f m j)^2) B).comp
      (measurable_countIn (measurableSet_cell _ _ _))
  have hc : (sampleLaw f n).real (draw n ⁻¹' E) ≤ K*√n*exp (-x) :=
    ((h n hn).1 _ he).trans (mul_le_mul_of_nonneg_left
      (grid_poisson hf (show 0 ≤ B by unfold B cap; positivity) hF hB hn hm hx) (by positivity))
  let A := fun j => {X : Fin n → ℝ | B ≤ xi f m X j ^ 2}
  have ha : (sampleLaw f n).real (⋃ j ∈ range m, A j) ≤ m * (2*exp (-x)) := by
    have u (j : ℕ) : (sampleLaw f n).real (A j) ≤ 2*exp (-x) := by
      apply single_cell hf hm hx (le_add_of_nonneg_left (by positivity))
      exact (mul_le_mul_of_nonneg_left (hf.pr_le hm hB j) (Nat.cast_nonneg n)).trans
        (le_add_of_nonneg_right (by positivity))
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => u j).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  refine (measureReal_mono (s₂ := (draw n ⁻¹' E) ∪ ⋃ j ∈ range m, A j) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hc ha).trans_eq (by ring)))
  intro X hX
  by_cases a : X ∈ ⋃ j ∈ range m, A j
  · exact .inr a
  left
  change n + radius F x n m ≤ clippedGrid f n m B (draw n X)
  refine le_trans hX (le_of_eq (sum_congr rfl fun j hj => ?_))
  have b : xi f m X j ^ 2 ≤ B := le_of_not_ge fun p => a (Set.mem_iUnion₂.mpr ⟨j,hj,p⟩)
  rw [← Upper.count_eq (by positivity)]
  exact (min_eq_left b).symm

/-- One exceptional event for the entire finite search. -/
theorem uniform_upper (hf : UnitH1 f f') {F : ℝ} (hF : 1 ≤ F) (hB : ∀ y, f y ≤ F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      (sampleLaw f n).real {X | ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧
        n + radius F (20*log n) n m ≤ ∑ j ∈ range m, xi f m X j ^ 2} ≤
        K / (n:ℝ)^12 := by
  obtain ⟨K,hK,h⟩ := upper_sum hf
  refine ⟨K+2,by linarith,fun n hn => ?_⟩
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have h4 : √n ≤ (n:ℝ)^4 := by
    apply sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,le_self_pow₀ h1.le (by decide)⟩
  let A := fun m => {X : Fin n → ℝ | n + radius F (20*log n) n m ≤
    ∑ j ∈ range m, xi f m X j ^ 2}
  have u (m : ℕ) (hm : m ∈ Icc 1 (n^4)) :
      (sampleLaw f n).real (A m) ≤ (K+2)*(n:ℝ)^4 / (n:ℝ)^20 := by
    obtain ⟨a,b⟩ := mem_Icc.mp hm
    have hx : 0 < 20*log n := mul_pos (by norm_num) (log_pos h1)
    refine (h hF hB (by omega : 0 < n) a hx).trans ?_
    rw [exp_neg,show 20*log n = log ((n:ℝ)^20) by rw [log_pow]; norm_num,
      exp_log (by positivity),← div_eq_mul_inv]
    have b' : (m:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast b
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 (n^4), A m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum u).trans_eq ?_))
  · rintro X ⟨m,a,b,c⟩
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨a,b⟩,c⟩
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
    field_simp

end OracleCount.RegularSecond.AIC
