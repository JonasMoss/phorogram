module
public import Count.FixedSample

/-! All moments of the compensated count in a fixed probability window.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean", and
oracle/lean/TautString/Plan.md, estimate (N). -/
open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- The compensated count has an envelope with moments of all orders. -/
private theorem max_envelope_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧ (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 4 8 k) ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, |preState ε (τ w) t| ≤ Q w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  refine ⟨Tube.envelope bad 8, Tube.envelope_measurable bad hm' _,
    fun w => Tube.envelope_ge_one bad (by norm_num) w,
    Tube.envelope_moment bad (by norm_num) (by norm_num) hm' hp, ?_⟩
  filter_upwards [h.interior, Tube.firstGood_success bad hp] with w hw hgood
  intro t hmem
  refine ((hs _ w (not_not.mp hgood)).global (hy _) h.small (preState_zero hw) hmem).trans ?_
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (hy _) (by norm_num)) (by norm_num)

/-- `fixed_sample_max4` for all powers. -/
theorem fixed_sample_all :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 →
      b ≤ 1/2 → 0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ x, 1 ≤ Q x) ∧
      (∀ k : ℕ, Integrable (fun x => Q x ^ k) (iidLaw linearLaw n) ∧
        (∫ x, Q x ^ k ∂iidLaw linearLaw n) ≤ M k) ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        |preState ε (windowJumps a b (sampleTimes n x)) t| ≤ Q x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨fun k => |C * Tube.momentBound 4 8 k|, fun _ => abs_nonneg _, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨Q,hQ,hQ0,hmom,hall⟩ := @max_envelope_all Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  refine ⟨fun x => Q (sampleTimes n x), (hQ.mono hle le_rfl).comp (measurable_sampleTimes _),
    fun _ => hQ0 _, fun k => ?_, ae_sampleTimes hn (ae_of_ae_trim hle hall)⟩
  have hK := hQ.pow_const k
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 4 8 k :=
    (integral_trim hle hK.stronglyMeasurable).trans_le (hmom k).2
  have hind : IndepFun (fun w => (Q w ^ k, countIn A w)) (countIn Aᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n a hb)
      (hK.prodMk (windowField_count a b)).comap_le
  obtain ⟨hi',hbnd''⟩ := (h n hn).2 (fun w => Q w ^ k) (countIn A) (countIn Aᶜ) _
    hm (integrable_of_integrable_trim hle (hmom k).1) (fun w => pow_nonneg (zero_le_one.trans (hQ0 w)) k)
    (measurable_countIn hA) (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  constructor
  · have hi'' : Integrable (fun w => Q w ^ k) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (f := fun w => Q w ^ k) (measurable_sampleTimes n).aemeasurable
        hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm.aestronglyMeasurable]
    exact hbnd''.trans ((mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC)).trans
      (le_abs_self _))

end OracleCount
