module
public import Penalised.SumSlope
public import Penalised.SumMoment
import Mathlib.Tactic

/-! Weighted block sums have mean-square error of order w about their means,
uniformly over all disjoint windows and all Brownian realizations in law. -/
open MeasureTheory Filter Topology Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {c p q : ℝ} {w : ℕ → ℝ} {J : ℕ}

theorem sum_mse (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2) (hJ : 0<J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {k : ℕ} {P : Fin k → Ω → Path},
      (∀ i, HasLaw (P i) wiener μ) →
      iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
      ∀ x : Fin k → ℝ, (∀ i,0 ≤ x i) → (∀ i,x i+w n*J ≤ 1) →
      (∀ i j,i<j → x i+w n*J ≤ x j) →
      let Y := sumCost (f ∘ x) (fun i => blockSlope f n (x i) (w n) J) (w n) p q J P
      let m := sumMean (f ∘ x) (fun i => blockSlope f n (x i) (w n) J) (w n) p q J
      Integrable (fun ω => (Y ω - m)^2) μ ∧ (∫ ω, (Y ω - m)^2 ∂μ) ≤ K*w n := by
  obtain ⟨A,hA,hvar⟩ := sum_moments hp hq J
  obtain ⟨B,hB,hs⟩ := slope_sum_bound hf hc hJ hw
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [hs,width_window hc zero_lt_one hw] with n hn hn'
  intro Ω _ μ _ k P hP hi x hl hr ho Y m
  let θ := fun i => blockSlope f n (x i) (w n) J
  obtain ⟨hY,hmean,hv⟩ := hvar hP hi (f ∘ x) θ (w n)
  change (∫ ω, Y ω ∂μ) = m at hmean
  refine ⟨(hY.sub (memLp_const m)).integrable_sq,?_⟩
  rw [← hmean,← variance_eq_integral hY.aemeasurable]
  have hpos := hn'.2.1
  apply hv.trans
  calc
    _ = A * (w n * (∑ i, f (x i)^2 * (1+θ i ^2))) * w n := by
      simp only [Function.comp_apply]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn k x hl hr ho) hA.le) hpos.le

theorem sum_concentration (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2) (hJ : 0<J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {k : ℕ} {P : Fin k → Ω → Path},
      (∀ i, HasLaw (P i) wiener μ) →
      iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
      ∀ x : Fin k → ℝ, (∀ i,0 ≤ x i) → (∀ i,x i+w n*J ≤ 1) →
      (∀ i j,i<j → x i+w n*J ≤ x j) → ∀ ε : ℝ, 0<ε →
      μ.real {ω | ε ≤ |sumCost (f ∘ x) (fun i => blockSlope f n (x i) (w n) J) (w n) p q J P ω -
        sumMean (f ∘ x) (fun i => blockSlope f n (x i) (w n) J) (w n) p q J|} ≤ K*w n/ε^2 := by
  obtain ⟨K,hK,h⟩ := sum_mse hf hc hp hq hJ hw
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  intro Ω _ μ _ k P hP hi x hl hr ho ε he
  obtain ⟨hI,hM⟩ := hn hP hi x hl hr ho
  rw [le_div_iff₀ (by positivity : 0 < ε^2),mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hI (ε^2)).trans hM)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_
  intro ω hω
  exact (pow_le_pow_left₀ he.le hω 2).trans_eq (sq_abs _)

end OracleCount.Penalised.Local
