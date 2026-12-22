module

public import Count.Bernstein
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Transfer the predictable count bound to an a.s. mesh limit, then
take a union over a deterministic family of tests. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The outer probability version avoids requiring measurability of a supremum. -/
lemma measureReal_eventually_le {A : Set Ω} (E : ℕ → Set Ω) {c : ℝ}
    (hc : 0 ≤ c) (hE : ∀ j, P.real (E j) ≤ c)
    (h : ∀ᵐ w ∂P, w ∈ A → ∀ᶠ j in atTop, w ∈ E j) : P.real A ≤ c := by
  let S (i : ℕ) := {w | ∀ j ≥ i, w ∈ E j}
  have hm : Monotone S := fun _ _ hij _ hw k hk => hw k (hij.trans hk)
  have sub : A ≤ᵐ[P] ⋃ i, S i := by
    filter_upwards [h] with w hw
    exact fun ha => Set.mem_iUnion.mpr (eventually_atTop.mp (hw ha))
  apply ENNReal.toReal_le_of_le_ofReal hc
  refine le_trans (measure_mono_ae sub) ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun i => le_trans (measure_mono (show S i ⊆ E i from fun _ hw => hw i le_rfl))
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hc).mpr (hE i))

variable {b v x : ℝ}

/-- No independence between different resolutions is needed. Strict excess
in the limit permits a closed variance constraint, even for atoms at v. -/
theorem bernstein_limit {M V : Ω → ℝ} {Y W : ℕ → Ω → ℝ}
    (hlim : ∀ᵐ w ∂P, Tendsto (fun i => Y i w) atTop (𝓝 (M w)) ∧
      Tendsto (fun i => W i w) atTop (𝓝 (V w)))
    (hbnd : ∀ i u, 0 < u →
      P.real {w | boundary b u x ≤ |Y i w| ∧ W i w ≤ u} ≤ 2 * exp (-x))
    (hv : 0 < v) :
    P.real {w | boundary b v x < |M w| ∧ V w ≤ v} ≤ 2 * exp (-x) := by
  let u (j : ℕ) := v + 1 / ((j : ℝ) + 1)
  have hu (j) : v < u j := by unfold u; exact lt_add_of_pos_right _ (by positivity)
  have htu : Tendsto u atTop (𝓝 v) := by
    simpa [u] using (tendsto_const_nhds (x := v)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun j => boundary b (u j) x) atTop (𝓝 (boundary b v x)) := by
    unfold boundary
    exact (((tendsto_const_nhds.mul htu).mul tendsto_const_nhds).sqrt).add tendsto_const_nhds
  refine measureReal_eventually_le (fun j =>
    {w | boundary b (u j) x < |M w| ∧ V w < u j}) (by positivity) (fun j => ?_) ?_
  · refine measureReal_eventually_le _ (by positivity) (fun i => hbnd i (u j) (hv.trans (hu j))) ?_
    filter_upwards [hlim] with w hw
    rintro ⟨hy, hw'⟩
    filter_upwards [hw.1.abs.eventually_const_lt hy, hw.2.eventually_lt_const hw'] with i hi hi'
    exact ⟨hi.le, hi'.le⟩
  · refine ae_of_all P fun w hw => ?_
    filter_upwards [ht.eventually_lt_const hw.1] with i hi
    exact ⟨hi, hw.2.trans_lt (hu i)⟩

theorem poisson_limit_bernstein {M V : Ω → ℝ} {r : ℕ → ℕ → ℝ≥0}
    {a : ℕ → Policy} {X : ℕ → ℕ → Ω → ℕ} {n : ℕ → ℕ}
    (hx : ∀ j i, i < n j → Measurable (X j i))
    (hlaw : ∀ j i, i < n j → P.map (X j i) = poissonMeasure (r j i))
    (hi : ∀ j, iIndepFun (fun i : Fin (n j) => X j i.val) P)
    (ha : ∀ j i, i < n j → ∀ u, |a j i u| ≤ b)
    (hlim : ∀ᵐ w ∂P,
      Tendsto (fun j => compensated (r j) (a j) (X j) (n j) w) atTop (𝓝 (M w)) ∧
      Tendsto (fun j => varianceSum (r j) (a j) (X j) (n j) w) atTop (𝓝 (V w)))
    (hb : 0 ≤ b) (hv : 0 < v) (hp : 0 < x) :
    P.real {w | boundary b v x < |M w| ∧ V w ≤ v} ≤ 2 * exp (-x) :=
  bernstein_limit (Y := fun j => compensated (r j) (a j) (X j) (n j))
    (W := fun j => varianceSum (r j) (a j) (X j) (n j)) hlim
    (fun j _ h => poisson_bernstein (hx j) (hlaw j) (hi j) (ha j) hb h hp) hv

/-- A single measurable good set for a countable deterministic catalogue.
One can choose any index after observing the outcome on this set. -/
theorem bernstein_catalogue {ι : Type*} [Countable ι]
    (M V : ι → Ω → ℝ) (b v x : ι → ℝ)
    (h : ∀ i, P.real {w | boundary (b i) (v i) (x i) < |M i w| ∧ V i w ≤ v i}
      ≤ 2 * exp (-(x i)))
    (hs : Summable (fun i => 2 * exp (-(x i)))) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ∑' i, 2 * exp (-(x i)) ∧
      ∀ w ∈ G, ∀ i, V i w ≤ v i → |M i w| ≤ boundary (b i) (v i) (x i) := by
  let E (i : ι) := {w | boundary (b i) (v i) (x i) < |M i w| ∧ V i w ≤ v i}
  refine ⟨(toMeasurable P (⋃ i, E i))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]
    have hn (i : ι) : 0 ≤ 2 * exp (-(x i)) := by positivity
    apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hn)
    rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (hn i)).mpr (h i))
  · intro w hw i hv
    exact le_of_not_gt fun hm => hw (subset_toMeasurable _ _ (Set.mem_iUnion.mpr ⟨i, hm, hv⟩))

end OracleCount
