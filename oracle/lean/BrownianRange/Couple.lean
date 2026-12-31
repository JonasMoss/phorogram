module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # The worst coupling of two families of maxima

Let A_i ≥ 0 and A'_i ≥ 0 have tails at most e^{-c_i a}. The mean of the larger of min_i (A_i² + g_i) and
min_i (A'_i² + g'_i) is at most its value when A_i = -log(u)/c_i and A'_i = -log(1-u)/c_i with u uniform
on (0,1). No assumption is made on the joint law. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Finset ι}

/-- The least of A_i² + g_i. -/
def least (D : Finset ι) (hD : D.Nonempty) (A g : ι → ℝ) : ℝ := D.inf' hD fun i => A i^2 + g i

/-- The quantile -log(u)/c. -/
def quant (c : ι → ℝ) (u : ℝ) (i : ι) : ℝ := -Real.log u / c i

private def level (c g : ℝ) (y : ℝ) : ℝ := if y < g then 1 else Real.exp (-(c * √(y-g)))

private theorem level_le {c : ℝ} (hc : 0 < c) (g y : ℝ) : level c g y ≤ 1 := by
  unfold level; split_ifs
  · exact le_rfl
  · exact Real.exp_le_one_iff.2 (by have := Real.sqrt_nonneg (y-g); nlinarith)

private theorem level_tail [IsProbabilityMeasure μ] {A : Ω → ℝ} {c : ℝ} (h0 : ∀ ω, 0 ≤ A ω)
    (h : ∀ a, 0 ≤ a → μ {ω | a ≤ A ω} ≤ ENNReal.ofReal (Real.exp (-(c*a)))) (g y : ℝ) :
    μ {ω | y < A ω^2 + g} ≤ ENNReal.ofReal (level c g y) := by
  unfold level; split_ifs with hy
  · simpa using prob_le_one
  · refine (measure_mono fun ω hω => ?_).trans (h _ (Real.sqrt_nonneg _))
    change √(y-g) ≤ A ω
    rw [Real.sqrt_le_left (h0 ω)]
    have : y < A ω^2 + g := hω
    linarith

private theorem level_quant {c g y u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (h : u < level c g y) : y < (-Real.log u / c)^2 + g := by
  unfold level at h; split_ifs at h with hy
  · have : 0 ≤ (-Real.log u / c)^2 := sq_nonneg _
    linarith
  · have h2 := (Real.log_lt_iff_lt_exp hu).2 h
    have h3 : √(y-g) < -Real.log u / c := by rw [lt_div_iff₀ hc]; linarith
    have h4 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h3)).1 h3
    linarith

private theorem two_ends {s s' : ℝ} (h1 : s ≤ 1) (h1' : s' ≤ 1) :
    min 1 (ENNReal.ofReal s + ENNReal.ofReal s') ≤
      volume ((Ioo 0 s ∪ Ioo (1-s') 1) ∩ Ioo (0:ℝ) 1) := by
  have h2 : (Ioo 0 s ∪ Ioo (1-s') 1) ∩ Ioo (0:ℝ) 1 = Ioo 0 s ∪ Ioo (1-s') 1 :=
    inter_eq_left.2 (union_subset (Ioo_subset_Ioo_right h1) (Ioo_subset_Ioo_left (by linarith)))
  rw [h2]
  rcases le_or_gt (s + s') 1 with h | h
  · refine (min_le_right _ _).trans ?_
    rw [measure_union _ measurableSet_Ioo]
    · simp
    · refine Set.disjoint_left.2 fun x hx hx' => ?_
      linarith [hx.2, hx'.1]
  · refine (min_le_left _ _).trans ?_
    have : Ioo (0:ℝ) 1 ⊆ Ioo 0 s ∪ Ioo (1-s') 1 := fun x hx => by
      rcases lt_or_ge x s with h3 | h3
      · exact Or.inl ⟨hx.1, h3⟩
      · exact Or.inr ⟨by linarith, hx.2⟩
    refine le_trans ?_ (measure_mono this)
    simp

theorem least_continuous {γ : Type*} [TopologicalSpace γ] (hD : D.Nonempty) {A g : γ → ι → ℝ}
    (hA : ∀ i, Continuous fun p => A p i) (hg : ∀ i, Continuous fun p => g p i) :
    Continuous fun p => least D hD (A p) (g p) :=
  Continuous.finset_inf'_apply hD fun i _ => ((hA i).pow 2).add (hg i)

theorem least_measurable {γ : Type*} [MeasurableSpace γ] (hD : D.Nonempty) {A g : γ → ι → ℝ}
    (hA : ∀ i, Measurable fun p => A p i) (hg : ∀ i, Measurable fun p => g p i) :
    Measurable fun p => least D hD (A p) (g p) := by
  have hf (i : ι) : Measurable fun p => A p i^2 + g p i := ((hA i).pow_const 2).add (hg i)
  unfold least
  induction hD using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i
  | cons i s h hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf i).min ih

theorem least_nonneg (hD : D.Nonempty) {A g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : 0 ≤ least D hD A g :=
  (Finset.le_inf'_iff _ _).2 fun i _ => add_nonneg (sq_nonneg _) (hg i)

/-- **The worst coupling.** -/
theorem worst_coupling [IsProbabilityMeasure μ] (hD : D.Nonempty) {A A' : ι → Ω → ℝ}
    {g g' c : ι → ℝ} (hc : ∀ i ∈ D, 0 < c i) (hA : ∀ i, Measurable (A i)) (hA' : ∀ i, Measurable (A' i))
    (h0 : ∀ i ω, 0 ≤ A i ω) (h0' : ∀ i ω, 0 ≤ A' i ω) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i ∈ D, ∀ a, 0 ≤ a → μ {ω | a ≤ A i ω} ≤ ENNReal.ofReal (Real.exp (-(c i*a))))
    (h' : ∀ i ∈ D, ∀ a, 0 ≤ a → μ {ω | a ≤ A' i ω} ≤ ENNReal.ofReal (Real.exp (-(c i*a)))) :
    ∫⁻ ω, ENNReal.ofReal (max (least D hD (A · ω) g) (least D hD (A' · ω) g')) ∂μ ≤
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal
        (max (least D hD (quant c u) g) (least D hD (quant c (1-u)) g')) := by
  have hm1 : Measurable fun u : ℝ => least D hD (quant c u) g :=
    least_measurable hD (A := fun u => quant c u) (g := fun _ => g)
      (fun i => by unfold quant; fun_prop) fun _ => measurable_const
  have hm2 : Measurable fun u : ℝ => least D hD (quant c (1-u)) g' :=
    least_measurable hD (A := fun u => quant c (1-u)) (g := fun _ => g')
      (fun i => by unfold quant; fun_prop) fun _ => measurable_const
  have hm := hm1.max hm2
  have hn1 : Measurable fun ω => least D hD (A · ω) g :=
    least_measurable hD (A := fun ω i => A i ω) (g := fun _ => g) hA fun _ => measurable_const
  have hn2 : Measurable fun ω => least D hD (A' · ω) g' :=
    least_measurable hD (A := fun ω i => A' i ω) (g := fun _ => g') hA' fun _ => measurable_const
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fun ω =>
      le_max_of_le_left (least_nonneg hD hg))
      (hn1.max hn2).aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun ω =>
      le_max_of_le_left (least_nonneg hD hg)) hm.aemeasurable]
  refine lintegral_mono fun y => ?_
  dsimp only
  obtain ⟨i, hi, hs⟩ := D.exists_mem_eq_inf' hD fun i => level (c i) (g i) y
  obtain ⟨j, hj, hs'⟩ := D.exists_mem_eq_inf' hD fun i => level (c i) (g' i) y
  set s := D.inf' hD fun i => level (c i) (g i) y
  set s' := D.inf' hD fun i => level (c i) (g' i) y
  have h1 : μ {ω | y < max (least D hD (A · ω) g) (least D hD (A' · ω) g')} ≤
      min 1 (ENNReal.ofReal s + ENNReal.ofReal s') := by
    refine le_min prob_le_one ?_
    have : {ω | y < max (least D hD (A · ω) g) (least D hD (A' · ω) g')} ⊆
        {ω | y < A i ω^2 + g i} ∪ {ω | y < A' j ω^2 + g' j} := fun ω hω => by
      rcases lt_max_iff.1 (show y < max _ _ from hω) with h | h
      · exact Or.inl (h.trans_le (Finset.inf'_le _ hi))
      · exact Or.inr (h.trans_le (Finset.inf'_le _ hj))
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [hs, hs']
    exact add_le_add (level_tail (h0 i) (h i hi) _ _) (level_tail (h0' j) (h' j hj) _ _)
  refine h1.trans ((two_ends ?_ ?_).trans ?_)
  · rw [hs]; exact level_le (hc i hi) _ _
  · rw [hs']; exact level_le (hc j hj) _ _
  · rw [Measure.restrict_apply (measurableSet_lt measurable_const hm)]
    refine measure_mono fun u ⟨hu, hu1⟩ => ⟨?_, hu1⟩
    change y < max _ _
    rcases hu with hu | hu
    · refine lt_max_of_lt_left ((Finset.lt_inf'_iff _).2 fun k hk => ?_)
      exact level_quant (hc k hk) hu1.1 (hu.2.trans_le (Finset.inf'_le _ hk))
    · refine lt_max_of_lt_right ((Finset.lt_inf'_iff _).2 fun k hk => ?_)
      refine level_quant (hc k hk) (by linarith [hu1.2]) ?_
      have : s' ≤ level (c k) (g' k) y := Finset.inf'_le _ hk
      linarith [hu.1]

end OracleCount.BrownianRange
