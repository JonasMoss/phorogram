module

public import CantorBins.Interface
import Mathlib.Tactic

/-!
# Two tools: stable best lists, and close laws

`stable`: for a fixed sample there are finitely many lists of contents, and the loss of a histogram
changes by at most `2 δ` if the density changes by at most `δ`. So all best lists for a close
density are best. `close_laws`: the laws of `n` observations differ by at most `n δ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins
open FreeCuts (Knot loss binLoss height)

variable {n : ℕ} {f g : ℝ → ℝ} {δ : ℝ}

/-! ## Best lists -/

/-- The integrals over a bin in [0,1] are close. -/
theorem integral_close (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ δ * (b - a) := by
  rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := δ)
    (f := fun x => f x - g x) fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact h x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this

/-- The loss changes by at most `2 δ`. -/
theorem loss_close (hn : 0 < n) (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) (s : List Knot) (p : Knot)
    (hs : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2)
    (hp : ∀ q ∈ p :: s, q.1 ∈ Icc (0 : ℝ) 1) :
    |loss f n (p :: s) - loss g n (p :: s)| ≤
      2 * δ * ((((p :: s).getLast (by simp)).2 : ℝ) - p.2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction s generalizing p with
  | nil => simp [loss]
  | cons q s ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.isChain_cons_cons.1 hs
    have h4 := ih q h3 fun r hr => hp r (List.mem_cons_of_mem _ hr)
    have hl : 0 < q.1 - p.1 := sub_pos.2 h1
    have hc : (0 : ℝ) ≤ (q.2 : ℝ) - p.2 := sub_nonneg.2 (by exact_mod_cast h2)
    have h5 : 0 ≤ height n p q := div_nonneg hc (by positivity)
    have h6 := integral_close hf hg h (hp p (by simp)).1 h1.le (hp q (by simp)).2
    have h7 : |binLoss f n p q - binLoss g n p q| ≤ 2 * δ * ((q.2 : ℝ) - p.2) / n := by
      have e : binLoss f n p q - binLoss g n p q =
          -(2 * height n p q * ((∫ x in p.1..q.1, f x) - ∫ x in p.1..q.1, g x)) := by
        simp only [binLoss]; ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
      rw [height]; field_simp
    rw [List.getLast_cons (by simp : q :: s ≠ [])]
    simp only [loss]
    have h8 := abs_add_le (binLoss f n p q - binLoss g n p q)
      (loss f n (q :: s) - loss g n (q :: s))
    rw [show binLoss f n p q + loss f n (q :: s) - (binLoss g n p q + loss g n (q :: s)) =
      (binLoss f n p q - binLoss g n p q) + (loss f n (q :: s) - loss g n (q :: s)) by ring]
    refine h8.trans ((add_le_add h7 h4).trans (le_of_eq ?_))
    ring

theorem loss_empty (f : ℝ → ℝ) : ∀ s : List Knot, loss f 0 s = 0
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by rw [loss, loss_empty f (q :: s)]; simp [binLoss, height]

theorem hist_close (hδ : 0 ≤ δ) (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) {X : Fin n → ℝ} {s : List Knot}
    (hs : IsHist (Icc 0 1) X s) : |loss f n s - loss g n s| ≤ 2 * δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [loss_empty, hδ]
  obtain ⟨p, t, rfl, h0, h1⟩ := hs.exists_cons
  refine (loss_close hn hf hg h t p hs.chain hs.place).trans (le_of_eq ?_)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h0, h1]; field_simp; simp

/-- **Best histograms are stable.** -/
theorem stable : Stable := by
  intro n g hg _ X _
  classical
  -- one `ε` excludes all lists that are not best
  have key (c : List ℕ) : ∃ ε : ℝ, 0 < ε ∧ (c ∉ best g (Icc 0 1) X →
      ∀ s, Near g (Icc 0 1) X ε s → contents s ≠ c) := by
    by_cases hc : c ∈ best g (Icc 0 1) X
    · exact ⟨1, one_pos, fun h => absurd hc h⟩
    · have : ∃ ε : ℝ, 0 < ε ∧ ∀ s, Near g (Icc 0 1) X ε s → contents s ≠ c := by
        by_contra! h; exact hc h
      obtain ⟨ε, h1, h2⟩ := this
      exact ⟨ε, h1, fun _ => h2⟩
  choose ε hε h using key
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℝ, 0 < m ∧ ∀ c ∈ (finite_lists n).toFinset, m ≤ ε c := by
    generalize (finite_lists n).toFinset = F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert c F _ ih =>
      obtain ⟨m, h1, h2⟩ := ih
      refine ⟨min m (ε c), lt_min h1 (hε c), fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      exacts [min_le_right _ _, (min_le_left _ _).trans (h2 d hd)]
  refine ⟨m / 8, by positivity, fun f hf _ hfg c hc => ?_⟩
  by_contra hcg
  obtain ⟨s, ⟨hs, h1⟩, rfl⟩ := hc (m / 2) (by positivity)
  refine h _ hcg s ⟨hs, fun s' hs' => ?_⟩ rfl
  have h2 := abs_le.1 (hist_close (by positivity) hf.integrable hg.integrable hfg hs)
  have h3 := abs_le.1 (hist_close (by positivity) hf.integrable hg.integrable hfg hs')
  linarith [h1 s' hs', hmε _ ((finite_lists n).mem_toFinset.2 hs.contents_mem), h2.1, h3.2]

/-! ## Close laws -/

/-- The means of a function with values in [0,1] are close. -/
theorem mean_close (hf : Density f) (hg : Density g) (hfD : IsDomain f (Icc 0 1))
    (hgD : IsDomain g (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) {u : ℝ → ℝ}
    (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) :
    |(∫ x, u x ∂law f) - ∫ x, u x ∂law g| ≤ δ := by
  have e {f : ℝ → ℝ} (hf : Density f) : ∫ x, u x ∂law f = ∫ x, f x * u x := by
    rw [law, integral_withDensity_eq_integral_toReal_smul hf.meas.ennreal_ofReal
      (.of_forall fun x => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul])
  have hi {f : ℝ → ℝ} (hf : Density f) : Integrable fun x => f x * u x :=
    hf.integrable.mul_bdd (c := 1) hu.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  rw [e hf, e hg, ← integral_sub (hi hf) (hi hg)]
  have h2 : ∀ x, ‖f x * u x - g x * u x‖ ≤ (Icc (0 : ℝ) 1).indicator (fun _ => δ) x := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, ← sub_mul, norm_mul, Real.norm_of_nonneg (h0 x), Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h1 x)).trans (h x hx)
    · rw [indicator_of_notMem hx, hfD.support x hx, hgD.support x hx]; simp
  have h3 : Integrable ((Icc (0 : ℝ) 1).indicator fun _ => δ) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (norm_integral_le_of_norm_le h3 (.of_forall h2)).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_Icc]; simp

/-- **Samples from close densities have close laws.** -/
theorem close_laws : CloseLaws := by
  intro n f g δ hf hg hfD hgD h
  have hpf := hf.prob
  have hpg := hg.prob
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0 (by simp))
  induction n with
  | zero =>
    intro S _
    rw [show samples f 0 = samples g 0 by
      rw [samples, samples, Measure.pi_of_empty (fun _ => law f),
        Measure.pi_of_empty (fun _ => law g)]]
    simp
  | succ n ih =>
    intro S hS
    -- the first observation, and the others
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    set S' := e.symm ⁻¹' S with hS'
    have hm : MeasurableSet S' := e.symm.measurable hS
    have split {f : ℝ → ℝ} (hf : Density f) : (samples f (n + 1)).real S =
        ∫ x, (samples f n).real (Prod.mk x ⁻¹' S') ∂law f := by
      have := hf.prob
      have := hf.prob_samples n
      have h1 := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => law f) 0).measure_preimage hm.nullMeasurableSet
      have h2 : e ⁻¹' S' = S := by ext x; simp [hS']
      rw [measureReal_def, samples, ← h2, h1, Measure.prod_apply hm]
      exact (integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
        (.of_forall fun x => measure_lt_top (samples f n) _)).symm
    have hPf := hf.prob_samples n
    have hPg := hg.prob_samples n
    have um {f : ℝ → ℝ} (hf : Density f) :
        Measurable fun x => (samples f n).real (Prod.mk x ⁻¹' S') := by
      have := hf.prob_samples n
      exact (measurable_measure_prodMk_left hm).ennreal_toReal
    have ui {f g : ℝ → ℝ} (hf : Density f) (hg : Density g) :
        Integrable (fun x => (samples f n).real (Prod.mk x ⁻¹' S')) (law g) := by
      have := hg.prob
      have := hf.prob_samples n
      exact Integrable.of_bound (um hf).aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h1 := mean_close hf hg hfD hgD h (um hf) (fun _ => measureReal_nonneg)
      fun _ => measureReal_le_one
    have h2 : |(∫ x, (samples f n).real (Prod.mk x ⁻¹' S') ∂law g) -
        ∫ x, (samples g n).real (Prod.mk x ⁻¹' S') ∂law g| ≤ n * δ := by
      rw [← integral_sub (ui hf hg) (ui hg hg)]
      have := norm_integral_le_of_norm_le_const (μ := law g) (C := n * δ) (f := fun x =>
        (samples f n).real (Prod.mk x ⁻¹' S') - (samples g n).real (Prod.mk x ⁻¹' S'))
        (.of_forall fun x => ih _ (measurable_prodMk_left hm))
      simpa using this
    rw [split hf, split hg]
    push_cast
    rw [abs_le] at *
    constructor <;> linarith

end CantorBins
