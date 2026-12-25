module

public import TameBins.GreedyOrder
public import CountClt.PoissonWindow

/-!
# The greedy rule for a Poisson number of independent observations

`unif r` is the uniform law on `(0, r]`. The set of the observations of `poissonSample (unif r) r`
has the same law as the set of the observations in `(0, r]` of a sequence of exponential gaps. This
is stated as an inequality for the outer measure of an arbitrary property of the point set, so no
property has to be measurable.
-/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

/-- The uniform law on `(0, r]`. -/
def unif (r : ℝ≥0) : Measure ℝ := (r : ℝ≥0∞)⁻¹ • volume.restrict (Ioc 0 (r : ℝ))

variable {r : ℝ≥0} {n : ℕ}

theorem isProbabilityMeasure_unif (hr : 0 < r) : IsProbabilityMeasure (unif r) := by
  constructor
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_coe_nnreal, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hr.ne') ENNReal.coe_ne_top

instance : NullSingletonClass (unif r) :=
  ⟨fun x => by rw [unif, smul_apply, measure_singleton, smul_zero]⟩

/-- The joint density of `n` uniform observations is at most `r^(-n)`. -/
theorem pi_unif_le (hr : 0 < r) (B : Set (Fin n → ℝ)) :
    Measure.pi (fun _ : Fin n => unif r) B ≤ (r : ℝ≥0∞)⁻¹ ^ n * volume B := by
  have := isProbabilityMeasure_unif hr
  have hc : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simpa using hr.ne')
  have h : Measure.pi (fun _ : Fin n => unif r) = (r : ℝ≥0∞)⁻¹ ^ n •
      Measure.pi fun _ : Fin n => volume.restrict (Ioc 0 (r : ℝ)) := by
    refine Measure.pi_eq fun s hs => ?_
    simp [unif, Measure.pi_pi, Finset.prod_mul_distrib]
  have h2 := Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
    (fun _ => Ioc 0 (r : ℝ))
  rw [h, ← h2, smul_apply, smul_eq_mul, ← volume_pi]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

theorem pi_perm {μ : Measure ℝ} [IsProbabilityMeasure μ] (σ : Equiv.Perm (Fin n))
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    Measure.pi (fun _ : Fin n => μ) {x | x ∘ σ ∈ B} = Measure.pi (fun _ : Fin n => μ) B := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
  have h2 := h.measure_preimage hB.nullMeasurableSet
  rw [← h2]
  congr 1; ext x
  simp only [mem_ofPred_eq, mem_preimage]
  have : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm x = x ∘ σ := by
    ext i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ.symm x (σ i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  rw [this]

/-- Increasing sequences with a property `B` cover the samples whose ordered version has it. -/
theorem pi_cover (hr : 0 < r) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    iidLaw (unif r) n (⋃ σ : Equiv.Perm (Fin n), {x | x ∘ σ ∈ B}) ≤
      n.factorial * ((r : ℝ≥0∞)⁻¹ ^ n * volume B) := by
  have := isProbabilityMeasure_unif hr
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  simp only [iidLaw, pi_perm _ hB, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_right (pi_unif_le hr B) _

private theorem weight (hr : 0 < r) (n : ℕ) (v : ℝ≥0∞) :
    poissonMeasure r {n} * (n.factorial * ((r : ℝ≥0∞)⁻¹ ^ n * v)) =
      ENNReal.ofReal (exp (-r)) * v := by
  have h1 : (r : ℝ≥0∞) ≠ 0 := by simpa using hr.ne'
  have h2 : poissonMeasure r {n} * n.factorial = ENNReal.ofReal (exp (-r)) * (r : ℝ≥0∞) ^ n := by
    have h3 : ((n.factorial : ℕ) : ℝ≥0∞) = ENNReal.ofReal n.factorial := by simp
    have h4 : (r : ℝ≥0∞) = ENNReal.ofReal r := by simp
    rw [poissonMeasure_singleton, h3, h4, ← ENNReal.ofReal_pow r.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1; field_simp
  rw [← mul_assoc, h2, mul_assoc, ← mul_assoc (_ ^ n), ← mul_pow,
    ENNReal.mul_inv_cancel h1 ENNReal.coe_ne_top, one_pow, one_mul]

/-- **The point set of a Poisson sample.** Any property of the point set is at most as likely for
the Poisson sample as for the partial sums of exponential gaps. (Applied to the property and to its
negation this gives equality for measurable events.) -/
theorem poissonSample_le (hr : 0 < r) (p : Set ℝ → Prop) :
    poissonSample (unif r) r {x | p (range x.2)} ≤
      gapLaw {w | p (points w ∩ Ioc 0 (r : ℝ))} := by
  classical
  have := isProbabilityMeasure_unif hr
  set M := toMeasurable gapLaw {w | p (points w ∩ Ioc 0 (r : ℝ))} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hh : Measurable (M.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hMm
  -- the increasing sequences for which `M` is certain
  let φ (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ :=
    (Ord 0 r n).indicator (fresh (M.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) n 0 r)
  have hφ : ∀ n, Measurable (φ n) := fun n =>
    (measurable_fresh hh _ _ _).indicator (measurableSet_ord' _ _ _)
  let B (n : ℕ) : Set (Fin n → ℝ) := {x | 1 ≤ φ n x}
  have hB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_le measurable_const (hφ n)
  have hBmem : ∀ n, ∀ x ∈ Ord 0 (r : ℝ) n, p (range x) → x ∈ B n := fun n x hx hp => by
    change 1 ≤ φ n x
    simp only [φ]
    rw [indicator_of_mem hx, fresh]
    refine le_of_eq ?_
    rw [← measure_univ (μ := gapLaw), ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_gapLaw] with w hw
    have h : join n 0 r x w ∈ M := subset_toMeasurable gapLaw _ (by
      change p _
      rwa [points_join hw r.coe_nonneg hx])
    simp [h]
  have hvol : ∀ n, ENNReal.ofReal (exp (-r)) * volume (B n) ≤
      gapLaw (M ∩ {w | Chain 0 r n w}) := fun n => by
    have h1 := lintegral_chain (r : ℝ) n 0 r.coe_nonneg _ hh
    have h2 : gapLaw (M ∩ {w | Chain 0 r n w}) =
        ∫⁻ w, {w | Chain 0 r n w}.indicator (M.indicator 1) w ∂gapLaw := by
      rw [← lintegral_indicator_one (hMm.inter (measurableSet_chain _ _ _)), indicator_indicator,
        inter_comm]
    rw [h2, h1, sub_zero]
    refine mul_le_mul_right ?_ _
    have := mul_meas_ge_le_lintegral (μ := volume) (hφ n) 1
    rwa [one_mul] at this
  have hsum : ∑' n, gapLaw (M ∩ {w | Chain 0 r n w}) ≤ gapLaw M := by
    rw [← measure_iUnion ?_ fun n => hMm.inter (measurableSet_chain _ _ _)]
    · exact measure_mono (iUnion_subset fun n => inter_subset_left)
    · intro m n hmn
      refine Set.disjoint_left.2 fun w h1 h2 => ?_
      obtain ⟨-, h1, h1'⟩ := h1
      obtain ⟨-, h2, h2'⟩ := h2
      rcases Nat.lt_or_gt_of_ne hmn with h | h
      · exact absurd (h2 m h) (not_le.2 h1')
      · exact absurd (h1 n h) (not_le.2 h2')
  -- the cover of the samples of size `n`
  let N (n : ℕ) : Set (Fin n → ℝ) := {x | ¬Function.Injective x} ∪ {x | ¬∀ i, x i ∈ Ioc 0 (r : ℝ)}
  have hN : ∀ n, iidLaw (unif r) n (N n) = 0 := fun n => by
    refine measure_union_null (pi_ae_injective n) ?_
    change ∀ᵐ x ∂iidLaw (unif r) n, ∀ i, x i ∈ Ioc 0 (r : ℝ)
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => unif r) i).ae
      (p := fun y => y ∈ Ioc 0 (r : ℝ)) ?_
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hcover : ∀ n, draw n ⁻¹' {x | p (range x.2)} ⊆
      (⋃ σ : Equiv.Perm (Fin n), {x | x ∘ σ ∈ B n}) ∪ N n := fun n x hx => by
    by_cases h1 : Function.Injective x
    · by_cases h2 : ∀ i, x i ∈ Ioc 0 (r : ℝ)
      · refine Or.inl (mem_iUnion.2 ⟨Tuple.sort x, hBmem n _ ⟨?_, fun i => h2 _⟩ ?_⟩)
        · exact (Tuple.monotone_sort x).strictMono_of_injective
            (h1.comp (Tuple.sort x).injective)
        · rw [EquivLike.range_comp]; exact hx
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  let D (n : ℕ) : Set (Fin n → ℝ) := toMeasurable (iidLaw (unif r) n)
    ((⋃ σ : Equiv.Perm (Fin n), {x | x ∘ σ ∈ B n}) ∪ N n)
  have hD : ∀ n, MeasurableSet (D n) := fun n => measurableSet_toMeasurable _ _
  let C : Set Batch := {x | x.2 ∈ D x.1}
  have hC : MeasurableSet C := MeasurableSpace.measurableSet_iInf.mpr hD
  calc poissonSample (unif r) r {x | p (range x.2)}
      = ∑' n, poissonMeasure r {n} * (iidLaw (unif r) n).map (draw n) {x | p (range x.2)} := by
        rw [poissonSample, Measure.sum_apply_of_countable]; rfl
    _ ≤ ∑' n, gapLaw (M ∩ {w | Chain 0 r n w}) := by
        refine tsum_le_tsum fun n => ?_
        refine le_trans ?_ (hvol n)
        rw [← weight hr n]
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ (pi_cover hr (hB n))
        have h1 : {x : Batch | p (range x.2)} ⊆ C := fun x hx =>
          subset_toMeasurable _ _ (hcover x.1 hx)
        refine (measure_mono h1).trans ?_
        rw [Measure.map_apply (measurable_draw n) hC]
        change iidLaw (unif r) n (D n) ≤ _
        simp only [D, measure_toMeasurable]
        exact (measure_union_le _ _).trans_eq (by rw [hN, add_zero])
    _ ≤ gapLaw M := hsum
    _ = _ := measure_toMeasurable _

/-- Equality for an event that can be measured on both sides. -/
theorem poissonSample_eq (hr : 0 < r) {p : Set ℝ → Prop}
    (h1 : MeasurableSet {x : Batch | p (range x.2)})
    (h2 : NullMeasurableSet {w | p (points w ∩ Ioc 0 (r : ℝ))} gapLaw) :
    poissonSample (unif r) r {x | p (range x.2)} =
      gapLaw {w | p (points w ∩ Ioc 0 (r : ℝ))} := by
  have := isProbabilityMeasure_unif hr
  refine le_antisymm (poissonSample_le hr p) ?_
  have h := poissonSample_le hr fun X => ¬p X
  have e1 : {x : Batch | ¬p (range x.2)} = {x : Batch | p (range x.2)}ᶜ := rfl
  have e2 : {w | ¬p (points w ∩ Ioc 0 (r : ℝ))} = {w | p (points w ∩ Ioc 0 (r : ℝ))}ᶜ := rfl
  rw [e1, e2, prob_compl_eq_one_sub h1, prob_compl_eq_one_sub₀ h2] at h
  exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 h

/-- The time `G` maps the law `μ` of the observations to the uniform law on `(0, r]`. Then any
property of the times of the observations is at most as likely as for exponential gaps. -/
theorem poissonSample_time_le (hr : 0 < r) {μ : Measure ℝ} [IsProbabilityMeasure μ] {G : ℝ → ℝ}
    (hG : Measurable G) (hμ : μ.map G = unif r) (p : Set ℝ → Prop) :
    poissonSample μ r {x | p (G '' range x.2)} ≤
      gapLaw {w | p (points w ∩ Ioc 0 (r : ℝ))} := by
  refine le_trans ?_ (poissonSample_le hr p)
  rw [← hμ, ← CLT.mapBatch_law μ hG r]
  refine le_trans (le_of_eq ?_) (Measure.le_map_apply (CLT.measurable_mapBatch hG).aemeasurable _)
  congr 1; ext x
  simp only [mem_ofPred_eq, mem_preimage, CLT.mapBatch, ← range_comp]
  rfl

end TameBins.Greedy
