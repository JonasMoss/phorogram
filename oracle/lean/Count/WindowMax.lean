module

public import Count.FixedSample

/-! Local control of the squared compensated count, simultaneously for
all times. The dominating variable only uses the observable mesh counts. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

private theorem MeshLaws.max_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable K P ∧
      (∫ w, K w ∂P) ≤ Tube.momentBound 4 64 1 ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (preState ε (τ w) t)^2 ≤ K w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hmom := Tube.envelope_moment bad (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (0:ℝ) ≤ 64) hm' hp 1
  simp only [pow_one] at hmom
  refine ⟨Tube.envelope bad 64, Tube.envelope_measurable bad hm' _,
    fun w => zero_le_one.trans (Tube.envelope_ge_one bad (by norm_num) w), hmom.1, hmom.2, ?_⟩
  filter_upwards [h.interior, Tube.firstGood_success bad hp] with w hw hgood
  intro t hmem
  let n := Tube.firstGood bad w
  have hd := (hs n w (not_not.mp hgood)).global (hy n) h.small (preState_zero hw) hmem
  calc
    _ = |preState ε (τ w) t|^2 := (sq_abs _).symm
    _ ≤ (8*((n:ℝ)+1))^2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 64 * ((n:ℝ)+1)^2 := by ring
    _ ≤ 64 * ((n:ℝ)+1)^12 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hy n) (by norm_num)) (by norm_num)

theorem fixed_sample_max :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (iidLaw linearLaw n) ∧
      (∫ x, K x ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        (preState ε (windowJumps a b (sampleTimes n x)) t)^2 ≤ K x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨|C * Tube.momentBound 4 64 1|, abs_nonneg _, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) := (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨K,hK,hK0,hi,hbnd,hall⟩ := @MeshLaws.max_envelope Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, K w ∂P) ≤ Tube.momentBound 4 64 1 :=
    (integral_trim hle hK.stronglyMeasurable).trans_le hbnd
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hind : IndepFun (fun w => (K w, countIn A w)) (countIn Aᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n a hb)
      (hK.prodMk (windowField_count a b)).comap_le
  obtain ⟨hi',hbnd''⟩ := (h n hn).2 K (countIn A) (countIn Aᶜ) _
    hm (integrable_of_integrable_trim hle hi) hK0 (measurable_countIn hA)
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  refine ⟨fun x => K (sampleTimes n x), hm.comp (measurable_sampleTimes _), fun _ => hK0 _,
    ?_, ?_, ae_sampleTimes hn (ae_of_ae_trim hle hall)⟩
  · have hi'' : Integrable K ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm.aestronglyMeasurable]
    exact hbnd''.trans ((mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC)).trans
      (le_abs_self _))

end OracleCount
