module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A resampling bound for the variance of a function of n iid observations.

This is the Efron-Stein inequality in the form needed for counts of local events.
Changing one observation from x to y alters Z by at most h(x)+h(y). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {α : Type*} {n : ℕ}

private def swapAt (k : Fin n) (ω : Fin n → α × α) : Fin n → α × α :=
  fun i => (if i = k then Prod.swap else id) (ω i)

private def hybrid (k : ℕ) (ω : Fin n → α × α) : Fin n → α :=
  fun i => if i.val < k then (ω i).2 else (ω i).1

private theorem hybrid_swap (k : Fin n) (ω : Fin n → α × α) :
    hybrid k.val (swapAt k ω) = hybrid (k.val + 1) ω := by
  funext i
  by_cases h : i = k
  · subst h; simp [hybrid, swapAt]
  · have : i.val ≠ k.val := fun h' => h (Fin.ext h')
    have h2 : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [hybrid, swapAt, h, h2]

private theorem hybrid_swap' (k : Fin n) (ω : Fin n → α × α) :
    hybrid (k.val + 1) (swapAt k ω) = hybrid k.val ω := by
  funext i
  by_cases h : i = k
  · subst h; simp [hybrid, swapAt]
  · have : i.val ≠ k.val := fun h' => h (Fin.ext h')
    have h2 : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [hybrid, swapAt, h, h2]

private theorem hybrid_zero_swap (k : Fin n) (ω : Fin n → α × α) :
    hybrid 0 (swapAt k ω) = Function.update (hybrid 0 ω) k (ω k).2 := by
  funext i
  by_cases h : i = k
  · subst h; simp [hybrid, swapAt]
  · simp [hybrid, swapAt, h]

private theorem hybrid_step (k : Fin n) (ω : Fin n → α × α) :
    hybrid (k.val + 1) ω = Function.update (hybrid k.val ω) k (ω k).2 := by
  funext i
  by_cases h : i = k
  · subst h; simp [hybrid]
  · have : i.val ≠ k.val := fun h' => h (Fin.ext h')
    have h2 : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [hybrid, h, h2]

variable [MeasurableSpace α]

private theorem measurable_hybrid (k : ℕ) : Measurable (hybrid k : (Fin n → α × α) → Fin n → α) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold hybrid
  by_cases h : i.val < k
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

theorem variance_le_resample (ν : Measure α) [IsProbabilityMeasure ν]
    {Z : (Fin n → α) → ℝ} (hZ : Measurable Z) {M : ℝ} (hM : ∀ X, |Z X| ≤ M)
    {h : α → ℝ} (hh : Measurable h) {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hH : ∀ x, h x ≤ H)
    (hd : ∀ X k y, |Z X - Z (Function.update X k y)| ≤ h (X k) + h y) :
    variance Z (Measure.pi fun _ => ν) ≤ 2 * n * H * ∫ x, h x ∂ν := by
  set P := Measure.pi (fun _ : Fin n => ν)
  set Q := Measure.pi (fun _ : Fin n => ν.prod ν)
  have hswap (k : Fin n) : MeasurePreserving (swapAt k) Q Q := by
    refine measurePreserving_pi (fun _ => ν.prod ν) (fun _ => ν.prod ν) fun i => ?_
    by_cases hi : i = k
    · simp only [hi, ite_true]; exact Measure.measurePreserving_swap
    · simp only [hi, ite_false]; exact MeasurePreserving.id _
  have hpair : MeasurePreserving (fun ω : Fin n → α × α => (fun i => (ω i).1, fun i => (ω i).2))
      Q (P.prod P) := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ => ν) (fun _ => ν)
  have hfst : MeasurePreserving (hybrid 0) Q P := by
    have := measurePreserving_fst.comp hpair
    have e : (hybrid 0 : (Fin n → α × α) → Fin n → α) = fun ω i => (ω i).1 := by
      funext ω i; simp [hybrid]
    rw [e]; exact this
  have hbd (A B : (Fin n → α × α) → ℝ) (hA : Measurable A) (hB : Measurable B) (a b : ℝ)
      (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |B ω| ≤ b) : Integrable (fun ω => A ω * B ω) Q := by
    refine Integrable.of_bound (hA.mul hB).aestronglyMeasurable (a * b) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))
  let D : ℕ → (Fin n → α × α) → ℝ := fun k ω => Z (hybrid k ω)
  have hDm (k : ℕ) : Measurable (D k) := hZ.comp (measurable_hybrid k)
  have hDb (k : ℕ) (ω) : |D k ω| ≤ M := hM _
  have hint (i j : ℕ) : Integrable (fun ω => D i ω * D j ω) Q := hbd _ _ (hDm i) (hDm j) M M (hDb i) (hDb j)
  have hhint : Integrable h ν := Integrable.of_bound hh.aestronglyMeasurable H
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hH x)
  have hstep (k : Fin n) :
      (∫ ω, D 0 ω * D k ω ∂Q) - (∫ ω, D 0 ω * D (k+1) ω ∂Q) ≤ 2 * H * ∫ x, h x ∂ν := by
    let S : (Fin n → α × α) → ℝ := fun ω => D 0 (swapAt k ω)
    have hSm : Measurable S := (hDm 0).comp (hswap k).measurable
    have e1 : (∫ ω, D 0 ω * D k ω ∂Q) = ∫ ω, S ω * D (k+1) ω ∂Q := by
      have := (hswap k).integral_comp' (f := ⟨⟨swapAt k, swapAt k, ?_, ?_⟩, (hswap k).measurable, (hswap k).measurable⟩) (fun ω => D 0 ω * D k ω)
      · rw [← this]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change Z _ * Z (hybrid k.val (swapAt k ω)) = _
        rw [hybrid_swap]; rfl
      all_goals
        intro ω; funext i; by_cases hi : i = k <;> simp [swapAt, hi]
    have e2 : (∫ ω, D 0 ω * D (k+1) ω ∂Q) = ∫ ω, S ω * D k ω ∂Q := by
      have := (hswap k).integral_comp' (f := ⟨⟨swapAt k, swapAt k, ?_, ?_⟩, (hswap k).measurable, (hswap k).measurable⟩) (fun ω => D 0 ω * D (k+1) ω)
      · rw [← this]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change Z _ * Z (hybrid (k.val+1) (swapAt k ω)) = _
        rw [hybrid_swap']; rfl
      all_goals
        intro ω; funext i; by_cases hi : i = k <;> simp [swapAt, hi]
    have hSi (j : ℕ) : Integrable (fun ω => S ω * D j ω) Q :=
      hbd _ _ hSm (hDm j) M M (fun ω => hM _) (hDb j)
    have h1i : Integrable (fun ω : Fin n → α × α => h (ω k).1) Q :=
      integrable_comp_eval (μ := fun _ : Fin n => ν.prod ν) (i := k) (f := fun p => h p.1)
        (hhint.comp_fst ν)
    have h2i : Integrable (fun ω : Fin n → α × α => h (ω k).2) Q :=
      integrable_comp_eval (μ := fun _ : Fin n => ν.prod ν) (i := k) (f := fun p => h p.2)
        (hhint.comp_snd ν)
    have i1 : ∫ ω, h (ω k).1 ∂Q = ∫ x, h x ∂ν := by
      rw [integral_comp_eval (μ := fun _ : Fin n => ν.prod ν) (i := k) (f := fun p => h p.1)
        (hh.comp measurable_fst).aestronglyMeasurable, integral_fun_fst]; simp
    have i2 : ∫ ω, h (ω k).2 ∂Q = ∫ x, h x ∂ν := by
      rw [integral_comp_eval (μ := fun _ : Fin n => ν.prod ν) (i := k) (f := fun p => h p.2)
        (hh.comp measurable_snd).aestronglyMeasurable, integral_fun_snd]; simp
    have key : 2 * ((∫ ω, D 0 ω * D k ω ∂Q) - ∫ ω, D 0 ω * D (k+1) ω ∂Q) =
        ∫ ω, (D 0 ω - S ω) * (D k ω - D (k+1) ω) ∂Q := by
      have : ∀ ω, (D 0 ω - S ω) * (D k ω - D (k+1) ω) =
        (D 0 ω * D k ω - D 0 ω * D (k+1) ω) + (S ω * D (k+1) ω - S ω * D k ω) := fun ω => by ring
      simp_rw [this]
      have a1 := integral_sub (hint 0 k) (hint 0 (k+1))
      have a2 := integral_sub (hSi (k+1)) (hSi k)
      have a3 := integral_add ((hint 0 k).sub (hint 0 (k+1))) ((hSi (k+1)).sub (hSi k))
      simp only [Pi.sub_apply] at a3
      rw [a3, a1, a2, ← e1, ← e2]
      ring
    have hle : ∫ ω, (D 0 ω - S ω) * (D k ω - D (k+1) ω) ∂Q ≤
        ∫ ω, 2 * H * (h (ω k).1 + h (ω k).2) ∂Q := by
      refine integral_mono ?_ ((h1i.add h2i).const_mul _) fun ω => ?_
      · exact hbd _ _ ((hDm 0).sub hSm) ((hDm k).sub (hDm (k+1))) (M + M) (M + M)
          (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _)))
          (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _)))
      · have b1 : |D 0 ω - S ω| ≤ h (ω k).1 + h (ω k).2 := by
          have := hd (hybrid 0 ω) k (ω k).2
          rw [← hybrid_zero_swap] at this
          simpa [hybrid] using this
        have b2 : |D k ω - D (k+1) ω| ≤ h (ω k).1 + h (ω k).2 := by
          have := hd (hybrid k.val ω) k (ω k).2
          rw [← hybrid_step] at this
          simpa [hybrid] using this
        have n1 := h0 (ω k).1
        have n2 := h0 (ω k).2
        have m1 := hH (ω k).1
        have m2 := hH (ω k).2
        calc (D 0 ω - S ω) * (D k ω - D (k+1) ω)
            ≤ |D 0 ω - S ω| * |D k ω - D (k+1) ω| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ (h (ω k).1 + h (ω k).2) * (h (ω k).1 + h (ω k).2) :=
            mul_le_mul b1 b2 (abs_nonneg _) (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [integral_const_mul, integral_add h1i h2i, i1, i2] at hle
    linarith
  have hLp : MemLp Z 2 P := MemLp.of_bound hZ.aestronglyMeasurable M (ae_of_all _ hM)
  have s1 : ∫ X, Z X ^ 2 ∂P = ∫ ω, D 0 ω * D (0 : ℕ) ω ∂Q := by
    rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
      (by exact (hZ.pow_const 2).aestronglyMeasurable)]
    simp only [D, pow_two]
  have s2 : (∫ X, Z X ∂P) ^ 2 = ∫ ω, D 0 ω * D n ω ∂Q := by
    rw [pow_two, ← integral_prod_mul, ← hpair.map_eq, integral_map hpair.measurable.aemeasurable
      (by exact ((hZ.comp measurable_fst).mul (hZ.comp measurable_snd)).aestronglyMeasurable)]
    have e0 (ω : Fin n → α × α) : hybrid 0 ω = fun i => (ω i).1 := by funext i; simp [hybrid]
    have e1 (ω : Fin n → α × α) : hybrid n ω = fun i => (ω i).2 := by funext i; simp [hybrid]
    simp only [D, e0, e1]
  have tele : (∫ ω, D 0 ω * D (0 : ℕ) ω ∂Q) - ∫ ω, D 0 ω * D n ω ∂Q =
      ∑ k : Fin n, ((∫ ω, D 0 ω * D k ω ∂Q) - ∫ ω, D 0 ω * D (k+1) ω ∂Q) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (∫ ω, D 0 ω * D k ω ∂Q) - ∫ ω, D 0 ω * D (k+1) ω ∂Q) n,
      Finset.sum_range_sub']
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [s1, s2, tele]
  refine (Finset.sum_le_sum fun k _ => hstep k).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OracleCount
