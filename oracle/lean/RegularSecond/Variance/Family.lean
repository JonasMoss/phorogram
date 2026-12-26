module

public import RegularSecond.Variance.Budget

/-! # Any family with a deterministic grid of risk O(n^(-2/3))

The search family may depend on n. Neither its cardinality nor a moment
of the observations enters the bound. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence
open LineGap

variable {f : ℝ → ℝ} {F A D Q : ℝ} {m : ℕ → ℝ}
  {G : ℕ → Set (ℝ × ℝ)}

private theorem count_large (hA : 0 < A)
    (hc : ∀ n, m n ^ 3 = A * (n:ℝ) / 6) (hD : 0 < D) {X : ℝ} (hX : 1 ≤ X) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, Big X x n (Real.log n) (D * m n) := by
  let B := A*D^3/6
  have hB : 0 < B := by unfold B; positivity
  have hx := tendsto_natCast_rpow (show (0:ℝ) < 1/100 by norm_num)
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).bound
    (show 0 < X⁻¹ by positivity)
  filter_upwards [hx.eventually_ge_atTop (max X (max (1/B) B)),
    tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 3] with n h1 h2 h3
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0:ℝ) < n := by linarith
  let x := (n:ℝ) ^ (1/100:ℝ)
  have a1 : X ≤ x := (le_max_left _ _).trans h1
  have a2 : 1/B ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have a3 : B ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hx1 : 1 ≤ x := hX.trans a1
  have hpow : (n:ℝ) = x ^ 100 := by
    unfold x; rw [← rpow_natCast, ← rpow_mul hn.le]; norm_num
  have hl1 : 1 ≤ Real.log n := by
    rw [le_log_iff_exp_le hn]; linarith [exp_one_lt_d9]
  have hcube : (D*m n)^3 = B * x^100 := by
    rw [mul_pow, hc n, ← hpow]; unfold B; ring
  have hm0 : 0 ≤ D*m n := by
    by_contra! ht
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (D*m n)) ht.le
    rw [← pow_succ, hcube, ← hpow] at hneg
    exact (mul_pos hB hn).not_ge hneg
  refine ⟨x,hX,a1,hpow,hl1,?_,?_,?_⟩
  · rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h2
    calc X * Real.log n ≤ X * (X⁻¹ * x) := by gcongr
      _ = x := by field_simp
  · refine le_of_pow_le_pow_left₀ three_ne_zero hm0 ?_
    rw [hcube]
    rw [div_le_iff₀ hB] at a2
    calc (x ^ 33) ^ 3 = x ^ 99 * 1 := by ring
      _ ≤ x ^ 99 * (x * B) := by gcongr
      _ = _ := by ring
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hcube]
    calc B * x ^ 100 ≤ x * x ^ 100 := by gcongr
      _ = x ^ 101 := by ring
      _ ≤ x ^ 102 := pow_le_pow_right₀ hx1 (by norm_num)
      _ = _ := by ring

/-- A family containing a sufficiently good deterministic grid.
The risk bound on the family may lose a constant factor. -/
def Affordable (f : ℝ → ℝ) (m : ℕ → ℝ) (G : ℕ → Set (ℝ × ℝ)) : Prop :=
  ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, (G n).Nonempty ∧ (∀ g ∈ G n, 0 < g.1) ∧
    AEMeasurable (fun X : Fin n → ℝ => bestLoss (G n) f X) (sampleLaw f n) ∧
      bestRisk (G n) f n ≤ D * (m n / n)

/-- Stronger than Proposition 2. The variance bound saves a factor log m₀. -/
theorem variance_family (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F)
    (hA : 0 < A) (hc : ∀ n, m n ^ 3 = A * (n:ℝ) / 6) (hg : Affordable f m G) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, Var[bestLoss (G n) f; sampleLaw f n] ≤ C * m n / n^2 := by
  obtain ⟨D,hD,hd⟩ := hg
  obtain ⟨K,hK,C,hC,hv⟩ := budget hf hF hF0
  refine ⟨C*(D+1),by positivity,?_⟩
  filter_upwards [count_large hA hc (show 0 < D+1 by positivity) hK,hd]
    with n ⟨x,hb⟩ ⟨hne,hp,hme,hr⟩
  have hv' := hv hb (G n) hp hme
  have hn := hb.n0
  have hm : 0 < m n := pos_of_mul_pos_right hb.m0 (by positivity)
  have hu : bestRisk (G n) f n < (D+1)*m n/n := hr.trans_lt (by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_right (by linarith) (by positivity))
  have : Nonempty (G n) := hne.to_subtype
  obtain ⟨g,hg⟩ := exists_lt_of_ciInf_lt hu
  exact (hv' ⟨_,g.2,hg.le⟩).trans_eq (by ring)

theorem best_memLp {n : ℕ} {S : Set (ℝ × ℝ)} (hf : WeakDensity f) (hn : 0 < n)
    (hne : S.Nonempty) (hp : ∀ g ∈ S, 0 < g.1)
    (hme : AEMeasurable (fun X : Fin n → ℝ => bestLoss S f X) (sampleLaw f n)) :
    MemLp (bestLoss S f) 2 (sampleLaw f n) := by
  have := hf.isProbability_sample n
  obtain ⟨g,hg⟩ := hne
  refine MemLp.of_bound hme.aestronglyMeasurable ((∫ t, f t ^ 2) + 1/g.1)
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  exact (bestLoss_le f X hg).trans (loss_le_weak hf (hp g hg) hn X)

/-- Variance divided by γ² tends to zero. -/
theorem variance_ratio {L : (n : ℕ) → (Fin n → ℝ) → ℝ} {γ : ℕ → ℝ}
    (hQ : 0 < Q) (hm : Tendsto m atTop atTop)
    (hγ : ∀ n, γ n = √Q * √(m n * log (m n)) / n)
    (hv : ∃ C > (0:ℝ), ∀ᶠ n in atTop, Var[L n; sampleLaw f n] ≤ C * m n / n^2) :
    Tendsto (fun n => Var[L n; sampleLaw f n] / γ n^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hv⟩ := hv
  have hl : Tendsto (fun n => C/(Q*log (m n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_log_atTop.comp hm).const_mul_atTop hQ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun n => div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [hv,hm.eventually_gt_atTop 1,eventually_gt_atTop 0] with n hv hm hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 := zero_lt_one.trans hm
  have hl := log_pos hm
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  rw [hγ,div_pow,mul_pow,sq_sqrt hQ.le,sq_sqrt (by positivity)]
  field_simp

/-- The second moment around the normalized *expected* gain. No tail
assumption is needed here, even when the gain itself is unbounded. -/
theorem centered_mse {L : (n : ℕ) → (Fin n → ℝ) → ℝ} {R γ : ℕ → ℝ}
    (hQ : 0 < Q) (hm : Tendsto m atTop atTop)
    (hγ : ∀ n, γ n = √Q * √(m n * log (m n)) / n)
    (hme : ∀ᶠ n in atTop, MemLp (L n) 2 (sampleLaw f n))
    (hv : ∃ C > (0:ℝ), ∀ᶠ n in atTop, Var[L n; sampleLaw f n] ≤ C * m n / n^2) :
    Tendsto (fun n : ℕ => ∫ X, ((R n - L n X) / γ n -
      (R n - ∫ Y, L n Y ∂sampleLaw f n) / γ n)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  refine (variance_ratio hQ hm hγ hv).congr' ?_
  filter_upwards [hme] with n hL
  have hh (X : Fin n → ℝ) :
      ((R n - L n X) / γ n - (R n - ∫ Y, L n Y ∂sampleLaw f n) / γ n)^2 =
      (L n X - ∫ Y, L n Y ∂sampleLaw f n)^2 / γ n ^ 2 := by ring
  simp_rw [hh]
  rw [integral_div, ← variance_eq_integral hL.aemeasurable]

end OracleCount.RegularSecond.Influence
