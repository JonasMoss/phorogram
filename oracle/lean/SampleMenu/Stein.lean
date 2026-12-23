module

public import TailCounts.Variance

/-! # The Efron–Stein inequality

`efron_stein`: the variance of a bounded function Z of n independent observations is at most the sum
over k of the mean of ((Z X' - Z X)⁺)², where X' has a new observation at k. Only increases of Z
occur. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
variable {α : Type*} {n : ℕ}

/-- Exchange the two samples at the places in s. -/
def swapOn (s : Finset (Fin n)) (ω : Fin n → α × α) : Fin n → α × α :=
  fun i => (if i ∈ s then Prod.swap else id) (ω i)

/-- The first sample. -/
def one (ω : Fin n → α × α) : Fin n → α := fun i => (ω i).1

theorem swapOn_swapOn (s : Finset (Fin n)) (ω : Fin n → α × α) : swapOn s (swapOn s ω) = ω := by
  funext i; by_cases h : i ∈ s <;> simp [swapOn, h]

theorem one_swap (k : Fin n) (ω : Fin n → α × α) :
    one (swapOn {k} ω) = Function.update (one ω) k (ω k).2 := by
  funext i
  by_cases h : i = k
  · subst h; simp [one, swapOn]
  · simp [one, swapOn, h]

/-- The places before k. -/
def before (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

theorem swap_step (k : Fin n) (ω : Fin n → α × α) :
    swapOn {k} (swapOn (before k) ω) = swapOn (before (k+1)) ω := by
  funext i
  by_cases h : i = k
  · subst h; simp [before, swapOn]
  · have h2 : i ≤ k ↔ i < k := ⟨fun h1 => lt_of_le_of_ne h1 h, le_of_lt⟩
    simp [before, swapOn, h, h2]

theorem swap_step' (k : Fin n) (ω : Fin n → α × α) :
    swapOn (before (k+1)) (swapOn {k} ω) = swapOn (before k) ω := by
  funext i
  by_cases h : i = k
  · subst h; simp [before, swapOn]
  · have h2 : i ≤ k ↔ i < k := ⟨fun h1 => lt_of_le_of_ne h1 h, le_of_lt⟩
    simp [before, swapOn, h, h2]

variable [MeasurableSpace α]

theorem swapOn_preserving (ν : Measure α) [IsProbabilityMeasure ν] (s : Finset (Fin n)) :
    MeasurePreserving (swapOn s) (Measure.pi fun _ : Fin n => ν.prod ν)
      (Measure.pi fun _ : Fin n => ν.prod ν) := by
  refine measurePreserving_pi (fun _ => ν.prod ν) (fun _ => ν.prod ν) fun i => ?_
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]; exact Measure.measurePreserving_swap
  · simp only [hi, ite_false]; exact MeasurePreserving.id _

theorem swapOn_integral (ν : Measure α) [IsProbabilityMeasure ν] (s : Finset (Fin n))
    (φ : (Fin n → α × α) → ℝ) : ∫ ω, φ (swapOn s ω) ∂(Measure.pi fun _ : Fin n => ν.prod ν) =
      ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n => ν.prod ν) :=
  (swapOn_preserving ν s).integral_comp' (f := ⟨⟨swapOn s, swapOn s, swapOn_swapOn s,
    swapOn_swapOn s⟩, (swapOn_preserving ν s).measurable, (swapOn_preserving ν s).measurable⟩) φ

/-- **The Efron–Stein inequality**, with increases only. -/
theorem efron_stein (ν : Measure α) [IsProbabilityMeasure ν] {Z : (Fin n → α) → ℝ}
    (hZ : Measurable Z) {M : ℝ} (hM : ∀ X, |Z X| ≤ M) :
    variance Z (Measure.pi fun _ => ν) ≤ ∑ k : Fin n,
      ∫ p, (max (Z (Function.update p.1 k (p.2 k)) - Z p.1) 0)^2
        ∂((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν)) := by
  set P := Measure.pi (fun _ : Fin n => ν)
  set Q := Measure.pi (fun _ : Fin n => ν.prod ν)
  have hpair : MeasurePreserving (fun ω : Fin n → α × α => (fun i => (ω i).1, fun i => (ω i).2))
      Q (P.prod P) :=
    measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ => ν) (fun _ => ν)
  have hfst : MeasurePreserving one Q P := measurePreserving_fst.comp hpair
  have hbd (A B : (Fin n → α × α) → ℝ) (hA : Measurable A) (hB : Measurable B) (a b : ℝ)
      (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |B ω| ≤ b) : Integrable (fun ω => A ω * B ω) Q := by
    refine Integrable.of_bound (hA.mul hB).aestronglyMeasurable (a * b) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))
  let D (s : Finset (Fin n)) (ω : Fin n → α × α) : ℝ := Z (one (swapOn s ω))
  have hDm (s) : Measurable (D s) :=
    hZ.comp (hfst.measurable.comp (swapOn_preserving ν s).measurable)
  have hDb (s) (ω) : |D s ω| ≤ M := hM _
  have hint (s t) : Integrable (fun ω => D s ω * D t ω) Q :=
    hbd _ _ (hDm s) (hDm t) M M (hDb s) (hDb t)
  have hz (ω : Fin n → α × α) : swapOn ∅ ω = ω := by funext i; simp [swapOn]
  have hinc (k : Fin n) : ∫ ω, (D ∅ ω - D {k} ω)^2 ∂Q =
      2 * ∫ ω, (max (D {k} ω - D ∅ ω) 0)^2 ∂Q := by
    have hi : Integrable (fun ω => (max (D {k} ω - D ∅ ω) 0)^2) Q := by
      have h1 : Measurable fun ω => max (D {k} ω - D ∅ ω) 0 :=
        ((hDm _).sub (hDm _)).max measurable_const
      have h2 (ω) : |max (D {k} ω - D ∅ ω) 0| ≤ M + M := by
        have a := abs_le.1 (hDb {k} ω)
        have b := abs_le.1 (hDb ∅ ω)
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (by linarith)
      simpa only [pow_two] using hbd _ _ h1 h1 _ _ h2 h2
    have e1 : ∫ ω, (max (D ∅ ω - D {k} ω) 0)^2 ∂Q = ∫ ω, (max (D {k} ω - D ∅ ω) 0)^2 ∂Q := by
      rw [← swapOn_integral ν {k}]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [D, hz, swapOn_swapOn]
    have hi' : Integrable (fun ω => (max (D ∅ ω - D {k} ω) 0)^2) Q := by
      have := (swapOn_preserving ν {k}).integrable_comp_of_integrable hi
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp only [Function.comp, D, hz, swapOn_swapOn]
    rw [two_mul]
    nth_rewrite 1 [← e1]
    rw [← integral_add hi' hi]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rcases le_total (D ∅ ω) (D {k} ω) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hstep (k : Fin n) : (∫ ω, D ∅ ω * D (before k) ω ∂Q) -
      (∫ ω, D ∅ ω * D (before (k+1)) ω ∂Q) ≤ ∫ ω, (max (D {k} ω - D ∅ ω) 0)^2 ∂Q := by
    have e1 : (∫ ω, D ∅ ω * D (before k) ω ∂Q) = ∫ ω, D {k} ω * D (before (k+1)) ω ∂Q := by
      rw [← swapOn_integral ν {k}]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [D, hz]
      rw [← swap_step' k (swapOn {k} ω), swapOn_swapOn]
    have e2 : (∫ ω, D ∅ ω * D (before (k+1)) ω ∂Q) = ∫ ω, D {k} ω * D (before k) ω ∂Q := by
      rw [← swapOn_integral ν {k}]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [D, hz]
      rw [swap_step' k ω]
    have key : 2 * ((∫ ω, D ∅ ω * D (before k) ω ∂Q) - ∫ ω, D ∅ ω * D (before (k+1)) ω ∂Q) =
        ∫ ω, (D ∅ ω - D {k} ω) * (D (before k) ω - D (before (k+1)) ω) ∂Q := by
      have : ∀ ω, (D ∅ ω - D {k} ω) * (D (before k) ω - D (before (k+1)) ω) =
        (D ∅ ω * D (before k) ω - D ∅ ω * D (before (k+1)) ω) +
          (D {k} ω * D (before (k+1)) ω - D {k} ω * D (before k) ω) := fun ω => by ring
      simp_rw [this]
      have a3 := integral_add ((hint ∅ (before k)).sub (hint ∅ (before (k+1))))
        ((hint {k} (before (k+1))).sub (hint {k} (before k)))
      simp only [Pi.sub_apply] at a3
      rw [a3, integral_sub (hint _ _) (hint _ _), integral_sub (hint _ _) (hint _ _), ← e1, ← e2]
      ring
    have hsq (s t) : Integrable (fun ω => (D s ω - D t ω)^2) Q := by
      simpa only [pow_two, Pi.sub_apply] using
        hbd _ _ ((hDm s).sub (hDm t)) ((hDm s).sub (hDm t)) (M+M) (M+M)
        (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _)))
        (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _)))
    have e3 : ∫ ω, (D (before k) ω - D (before (k+1)) ω)^2 ∂Q = ∫ ω, (D ∅ ω - D {k} ω)^2 ∂Q := by
      rw [← swapOn_integral ν (before k) fun ω => (D ∅ ω - D {k} ω)^2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [D, hz, swap_step]
    have hle : ∫ ω, (D ∅ ω - D {k} ω) * (D (before k) ω - D (before (k+1)) ω) ∂Q ≤
        ∫ ω, ((D ∅ ω - D {k} ω)^2 / 2 + (D (before k) ω - D (before (k+1)) ω)^2 / 2) ∂Q := by
      refine integral_mono (hbd _ _ ((hDm _).sub (hDm _)) ((hDm _).sub (hDm _)) (M+M) (M+M)
        (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _)))
        (fun ω => (abs_sub _ _).trans (add_le_add (hM _) (hM _))))
        (((hsq _ _).div_const _).add ((hsq _ _).div_const _)) fun ω => ?_
      dsimp only
      nlinarith [sq_nonneg ((D ∅ ω - D {k} ω) - (D (before k) ω - D (before (k+1)) ω))]
    rw [integral_add ((hsq _ _).div_const _) ((hsq _ _).div_const _), integral_div, integral_div,
      e3, hinc k] at hle
    linarith
  have hLp : MemLp Z 2 P := MemLp.of_bound hZ.aestronglyMeasurable M (ae_of_all _ hM)
  have s1 : ∫ X, Z X ^ 2 ∂P = ∫ ω, D ∅ ω * D (before 0) ω ∂Q := by
    rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
      (by exact (hZ.pow_const 2).aestronglyMeasurable)]
    have : (before 0 : Finset (Fin n)) = ∅ := by simp [before]
    simp only [D, this, hz, pow_two]
  have s2 : (∫ X, Z X ∂P) ^ 2 = ∫ ω, D ∅ ω * D (before n) ω ∂Q := by
    rw [pow_two, ← integral_prod_mul, ← hpair.map_eq, integral_map hpair.measurable.aemeasurable
      (by exact ((hZ.comp measurable_fst).mul (hZ.comp measurable_snd)).aestronglyMeasurable)]
    have e1 (ω : Fin n → α × α) : one (swapOn (before n) ω) = fun i => (ω i).2 := by
      funext i; simp [one, swapOn, before]
    simp only [D, hz, e1]
    rfl
  have tele : (∫ ω, D ∅ ω * D (before 0) ω ∂Q) - ∫ ω, D ∅ ω * D (before n) ω ∂Q =
      ∑ k : Fin n, ((∫ ω, D ∅ ω * D (before k) ω ∂Q) - ∫ ω, D ∅ ω * D (before (k+1)) ω ∂Q) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (∫ ω, D ∅ ω * D (before k) ω ∂Q) -
      ∫ ω, D ∅ ω * D (before (k+1)) ω ∂Q) n,
      Finset.sum_range_sub' fun k => ∫ ω, D ∅ ω * D (before k) ω ∂Q]
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [s1, s2, tele]
  refine Finset.sum_le_sum fun k _ => (hstep k).trans_eq ?_
  have hm : Measurable fun p : (Fin n → α) × (Fin n → α) =>
      (max (Z (Function.update p.1 k (p.2 k)) - Z p.1) 0)^2 := by
    have h1 : Measurable fun p : (Fin n → α) × (Fin n → α) => Function.update p.1 k (p.2 k) := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : i = k
      · subst h; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne h]; fun_prop
    exact (((hZ.comp h1).sub (hZ.comp measurable_fst)).max measurable_const).pow_const 2
  rw [← hpair.map_eq, integral_map hpair.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [D, hz, one_swap]
  rfl

end OracleCount.SampleMenu
