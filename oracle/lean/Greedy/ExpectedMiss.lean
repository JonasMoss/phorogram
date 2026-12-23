import Greedy.Charges
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Averaging the displacement test over a regular grid

The right support endpoint is fixed. A deterministic list may exclude sites
where the per-site probability estimate is unavailable. The list need not be
sorted, duplicate-free, or contained in the grid.
-/

open MeasureTheory Filter GreedyRounding GreedyLimits
open scoped Topology
noncomputable section
namespace GreedyRisk

section Fixed

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem sum_grid (G : ℕ) (v : ℕ → ℝ) :
    ((List.range G).map v).sum = ∑ i ∈ Finset.range G, v i := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

omit [MeasurableSpace Ω] in
private theorem far_grid (n G : ℕ) (p : Params) (a : Ω → ℕ → Site)
    (right : Ω → Site) (hright : ∀ x, (right x).e = 0) (x : Ω) :
    total n ((List.range G).map (a x) ++ [right x]) (far p) =
      (∑ i ∈ Finset.range G,
        {y | 2*p.r < (a y i).e}.indicator (1 : Ω → ℝ) x) / scale n := by
  have hend : far p (right x) = 0 := by
    unfold far
    rw [hright x, ite_eq_right (by linarith only [p.hr] : ¬ 2*p.r < 0)]
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hend, add_zero, List.map_map, sum_grid]
  simp [far, Set.indicator]

theorem far_integrable {n G : ℕ} (p : Params) (a : Ω → ℕ → Site) (right : Ω → Site)
    (hright : ∀ x, (right x).e = 0)
    (hmeas : ∀ i < G, MeasurableSet {x | 2*p.r < (a x i).e}) :
    Integrable (fun x => total n ((List.range G).map (a x) ++ [right x]) (far p)) μ := by
  simp_rw [far_grid n G p a right hright]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i hi
  exact (integrable_const (1 : ℝ)).indicator (hmeas i (Finset.mem_range.mp hi))

/-- Exact identity, before bounding exceptional probabilities. -/
theorem expected_miss_eq {n G : ℕ} (p : Params) (a : Ω → ℕ → Site) (right : Ω → Site)
    (hright : ∀ x, (right x).e = 0)
    (hmeas : ∀ i < G, MeasurableSet {x | 2*p.r < (a x i).e}) :
    (∫ x, total n ((List.range G).map (a x) ++ [right x]) (far p) ∂μ) =
      (∑ i ∈ Finset.range G, μ.real {x | 2*p.r < (a x i).e}) / scale n := by
  simp_rw [far_grid n G p a right hright]
  let f (i : ℕ) := {x | 2*p.r < (a x i).e}.indicator (1 : Ω → ℝ)
  have hf : ∀ i ∈ Finset.range G, Integrable (f i) μ :=
    fun i hi => (integrable_const (1 : ℝ)).indicator (hmeas i (Finset.mem_range.mp hi))
  rw [integral_div, integral_finsetSum (Finset.range G) hf]
  congr 1
  exact Finset.sum_congr rfl fun i hi => integral_indicator_one (hmeas i (Finset.mem_range.mp hi))

/-- A uniform probability bound away from a small deterministic set suffices.
No joint independence or measurable choice of an optimal chain is required. -/
theorem expected_miss {n G : ℕ} (hn : 0 < n) (p : Params) (a : Ω → ℕ → Site)
    (right : Ω → Site) (farSites : List ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hright : ∀ x, (right x).e = 0)
    (hmeas : ∀ i < G, MeasurableSet {x | 2*p.r < (a x i).e})
    (hprob : ∀ i < G, i ∉ farSites → μ.real {x | 2*p.r < (a x i).e} ≤ δ) :
    (∫ x, total n ((List.range G).map (a x) ++ [right x]) (far p) ∂μ) ≤
      ((farSites.length : ℝ) + G*δ) / scale n := by
  rw [expected_miss_eq p a right hright hmeas]
  apply div_le_div_of_nonneg_right _ (scale_pos hn).le
  calc
    _ ≤ ∑ i ∈ Finset.range G, ((if i ∈ farSites then (1 : ℝ) else 0) + δ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : i ∈ farSites
      · rw [ite_eq_left h]
        exact measureReal_le_one.trans (le_add_of_nonneg_right hδ)
      · rw [ite_eq_right h, zero_add]
        exact hprob i (Finset.mem_range.mp hi) h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have hsub : (Finset.range G).filter (fun i => i ∈ farSites) ⊆ farSites.toFinset :=
        fun _ hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
      exact add_le_add (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
        farSites.toFinset_card_le)) le_rfl

end Fixed

/-- The deterministic exceptional lists may depend on the desired
probability tolerance. Their fraction must vanish at each fixed tolerance. -/
theorem expected_miss_tendsto {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (G : ℕ → ℕ) (p : Params) (a : ∀ n, Ω n → ℕ → Site) (right : ∀ n, Ω n → Site)
    {B : ℝ} (hG : ∀ᶠ n in atTop, 0 < G n)
    (hB : ∀ᶠ n in atTop, (G n : ℝ) / scale n ≤ B)
    (hright : ∀ᶠ n in atTop, ∀ x, (right n x).e = 0)
    (hmeas : ∀ᶠ n in atTop, ∀ i < G n, MeasurableSet {x | 2*p.r < (a n x i).e})
    (hprob : ∀ δ : ℝ, 0 < δ → ∃ F : ℕ → List ℕ,
      Tendsto (fun n => ((F n).length : ℝ) / (G n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i < G n, i ∉ F n → (μ n).real {x | 2*p.r < (a n x i).e} ≤ δ) :
    Tendsto (fun n => ∫ x, total n ((List.range (G n)).map (a n x) ++ [right n x])
      (far p) ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun ε he => ?_⟩
  · filter_upwards [hright,hmeas,eventually_gt_atTop 0] with n hr hm hn
    rw [expected_miss_eq p (a n) (right n) hr hm]
    exact hy.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      (scale_pos hn).le)
  · let K := |B| + 1
    have hk : 0 < K := by unfold K; positivity
    let δ := ε / (3*K)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨F,hF,hfar⟩ := hprob δ hd
    filter_upwards [hG,hB,hright,hmeas,hfar,hF.eventually_lt_const hd,
      eventually_gt_atTop 0] with n hg hb hr hm hf hsmall hn
    have hg' : (0 : ℝ) < G n := by exact_mod_cast hg
    have ht := scale_pos hn
    have hb' : (G n : ℝ) / scale n ≤ K :=
      hb.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    calc
      _ ≤ (((F n).length : ℝ) + G n * δ) / scale n :=
        expected_miss hn p (a n) (right n) (F n) hd.le hr hm hf
      _ = (((F n).length : ℝ) / (G n : ℝ) + δ) * ((G n : ℝ) / scale n) := by
        field_simp
      _ ≤ (δ+δ) * K :=
        mul_le_mul (add_le_add hsmall.le le_rfl) hb' (by positivity) (by positivity)
      _ < ε := by
        have heq : δ * (3*K) = ε := div_mul_cancel₀ _ (by positivity)
        linarith only [heq,he]

#print axioms expected_miss
#print axioms expected_miss_tendsto

end GreedyRisk
