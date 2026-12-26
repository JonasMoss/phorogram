module
public import Penalised.SumSlope
public import Penalised.ClockModulus
public import Penalised.ClockTail
public import Penalised.Identity
import Mathlib.Tactic

/-! A simultaneous envelope for Brownian observations and slopes on ordered
positive blocks. The path marginals suffice, irrespective of dependence. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem path_bounds {J : ℕ} {P : Path} (hP : P 0 = 0) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) J) :
    |observation P θ t| ≤ modulus J J P + |θ| *((J:ℝ)^2 + J) ∧
    |θ*t| ≤ modulus J J P + |θ| *((J:ℝ)^2 + J) := by
  have hm := modulus_nonneg J J P
  have hp : |P t| ≤ modulus J J P := by
    have h := modulus_bound P (J := J) (d := J) ht
      (show (0:ℝ) ∈ Icc (0:ℝ) J from ⟨le_rfl,by positivity⟩)
      (by simpa [abs_of_nonneg ht.1] using ht.2)
    simpa [hP] using h
  constructor
  · refine (abs_add_le _ _).trans (add_le_add hp ?_)
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_pos (zero_lt_two : (0:ℝ) < 2),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [pow_le_pow_left₀ ht.1 ht.2 2,Nat.cast_nonneg (α := ℝ) J])
      (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg ht.1]
    exact le_add_of_nonneg_of_le hm
      (mul_le_mul_of_nonneg_left (ht.2.trans (le_add_of_nonneg_left (sq_nonneg _)))
        (abs_nonneg _))

theorem envelope_tight {f : ℝ → ℝ} {c a η : ℝ} {w : ℕ → ℝ} {J : ℕ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} {P : Fin k → Ω → Path},
      (∀ i, HasLaw (P i) wiener μ) → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, x i+w n*J ≤ 1) → (∀ i, a ≤ f (x i)) →
      (∀ i j, i<j → x i+w n*J ≤ x j) →
      let θ := fun i => blockSlope f n (x i) (w n) J
      μ.real {ω | ¬ ∃ A : Fin k → ℝ, w n*(∑ i, A i^2) ≤ K ∧ (∀ i, 0 ≤ A i) ∧
        (∀ i, ∀ t ∈ Icc (0:ℝ) J, |observation (P i ω) (θ i) t| ≤ A i) ∧
        (∀ i, ∀ t ∈ Icc (0:ℝ) J, |θ i*t| ≤ A i)} ≤ η := by
  obtain ⟨B,hB,hbound⟩ := slope_sum_bound hf hc hJ hw
  let D := (J:ℝ)^2 + J
  let M := ∫ W, modulus J J W ^ 2 ∂wiener
  have hm : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  let R := 1 + M/η
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2*R + (2*D^2)*(B/a^2),by positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one hw,hbound] with n hn hb
  intro Ω _ μ _ k P hP x hl hr hpos ho θ
  have hw₀ := hn.2.1
  have hθ : w n * (∑ i, θ i ^ 2) ≤ B/a^2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,Finset.sum_mul]
    refine le_trans ?_ (hb k x hl hr ho)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hw₀.le
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ ha.le (hpos i) 2)
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (sq_nonneg _)
  let E := fun i ω => modulus J J (P i ω) ^ 2
  have hi (i) : Integrable (E i) μ ∧ (∫ ω, E i ω ∂μ) ≤ R*η := by
    refine ⟨(hP i).integrable_comp (modulus_sq_int J J), ?_⟩
    refine ((hP i).integral_comp (modulus_sq_int J J).aestronglyMeasurable).trans_le ?_
    change M ≤ (1+M/η)*η
    rw [add_mul, div_mul_cancel₀ _ hη.ne']
    linarith
  have ht := clock_tail hw₀ (block_count hJ hw₀ hl hr ho) hR hη hi
    (ae_of_all _ fun _ _ => sq_nonneg _)
  have hz : ∀ᵐ ω ∂μ, ∀ i, P i ω 0 = 0 := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (p := fun W : Path => W 0 = 0) (hP i).aemeasurable ?_
    rw [(hP i).map_eq]
    simpa using wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)) ht
  filter_upwards [hz] with ω hω
  intro hfail
  by_contra! he
  let A := fun i => modulus J J (P i ω) + |θ i| * D
  refine hfail ⟨A,?_, fun i => add_nonneg (modulus_nonneg _ _ _) (by unfold D; positivity),
    fun i _ ht => (path_bounds (hω i) (θ i) ht).1,
    fun i _ ht => (path_bounds (hω i) (θ i) ht).2⟩
  calc
    _ ≤ w n * ∑ i, (2 * E i ω + (2*D^2)*θ i^2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hw₀.le
      have ha₂ (u v : ℝ) : (u+v)^2 ≤ 2*u^2 + 2*v^2 := by nlinarith [sq_nonneg (u-v)]
      exact (ha₂ (modulus J J (P i ω)) (|θ i| *D)).trans_eq (by
        unfold E
        rw [mul_pow,sq_abs]
        ring)
    _ = 2*(w n * ∑ i, E i ω) + (2*D^2)*(w n * ∑ i, θ i^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      ring
    _ ≤ _ := by gcongr

end OracleCount.Penalised.Local
