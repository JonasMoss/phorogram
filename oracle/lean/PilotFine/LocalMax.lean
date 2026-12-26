module

public import GridH1.CellSup

/-! # All moments of the largest fluctuation in a dyadic cell

`fixed_sample_max` in `Count` bounds the mean of the squared supremum of the centered count in a
window. Here every power of it has a bounded mean. The bound is used for the short runs of bins at
the ends of long bins, whose ends the data can choose. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1
variable {f g : ℝ → ℝ}

theorem mesh_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) (p : ℕ) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable (fun w => K w ^ p) P ∧
      (∫ w, K w ^ p ∂P) ≤ Tube.momentBound 4 64 p ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (preState ε (τ w) t)^2 ≤ K w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hmom := Tube.envelope_moment bad (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (0:ℝ) ≤ 64) hm' hp p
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

/-- All moments of the squared supremum in a window, for a sample from any density. -/
theorem window_max (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b →
      a+b ≤ 1 → b ≤ 1/2 → 0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ p) (iidLaw (densLaw f) n) ∧
      (∫ X, K X ^ p ∂iidLaw (densLaw f) n) ≤ M ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ t ∈ Icc (0:ℝ) 1,
        (preState ε (windowJumps a b (times f X)) t)^2 ≤ K X := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨|C * Tube.momentBound 4 64 p|, abs_nonneg _, ?_⟩
  intro f g hf n hn a b ε ha hb hab hhalf he he' hr
  have := hf.prob
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨K,hK,hK0,hi,hbnd,hall⟩ := @mesh_max Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht p
  have hKp := hK.pow_const p
  have hm := hKp.mono hle le_rfl
  have hbnd' : (∫ w, K w ^ p ∂P) ≤ Tube.momentBound 4 64 p :=
    (integral_trim hle hKp.stronglyMeasurable).trans_le hbnd
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hind : IndepFun (fun w => (K w ^ p, countIn A w)) (countIn Aᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n a hb)
      (hKp.prodMk (windowField_count a b)).comap_le
  obtain ⟨hi',hbnd''⟩ := (h n hn).2 (fun w => K w ^ p) (countIn A) (countIn Aᶜ) _
    hm (integrable_of_integrable_trim hle hi) (fun w => pow_nonneg (hK0 w) p) (measurable_countIn hA)
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  let Q : (Fin n → ℝ) → ℝ := fun x => K (sampleTimes n x)
  have hQ : Measurable Q := (hK.mono hle le_rfl).comp (measurable_sampleTimes _)
  have hQi : Integrable (fun x => Q x ^ p) (iidLaw linearLaw n) := by
    have hi'' : Integrable (fun w => K w ^ p) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  have hQb : ∫ x, Q x ^ p ∂iidLaw linearLaw n ≤ |C * Tube.momentBound 4 64 p| := by
    change ∫ x, K (sampleTimes n x) ^ p ∂iidLaw linearLaw n ≤ _
    rw [← integral_map (f := fun w => K w ^ p) (measurable_sampleTimes n).aemeasurable
      hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm.aestronglyMeasurable]
    exact hbnd''.trans ((mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC)).trans
      (le_abs_self _))
  have hall' := ae_sampleTimes hn (ae_of_ae_trim hle hall)
  have hp := hf.recode_law n
  refine ⟨Q ∘ recode f, fun _ => hK0 _, hp.integrable_comp_of_integrable hQi, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ hQb
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hQ.pow_const p).aestronglyMeasurable]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae hall', hf.reg n] with X hX hr t ht
    rw [recode_times hr] at hX
    refine (hX t ht).trans_eq ?_
    change _ = K (sampleTimes n (recode f X))
    rw [recode_times hr]

/-- The centered count in probability time. -/
def disc (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : ℝ := before (times f X) u - (n:ℝ)*u

theorem off_time (h : Dens f g) (n : ℕ) (a : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, prim f (X i) ≠ a := by
  have := h.prob
  have h1 : ∀ᵐ t ∂(densLaw f).map (prim f), t ≠ a := by
    rw [h.map]
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h2 := ae_of_ae_map (prim_cont h.cont).measurable.aemeasurable h1
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => densLaw f)
    i).quasiMeasurePreserving.ae h2] with X hX
  exact hX

/-- The fluctuation of the centered count in one dyadic cell. -/
theorem cell_osc (p : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ n N : ℕ, 0 < n →
    width N ≤ 1/2 → 1 ≤ (n:ℝ)*width N → ∀ k < 2^N,
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ p) (iidLaw (densLaw f) n) ∧
      (∫ X, K X ^ p ∂iidLaw (densLaw f) n) ≤ M ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ x ∈ Icc (left N k) (right N k),
        (disc f X x - disc f X (left N k))^2 ≤ K X*((n:ℝ)*width N) := by
  obtain ⟨M, hM, h⟩ := window_max p
  refine ⟨M, hM, fun {f g} hf n N hn hhalf hcount k hk => ?_⟩
  have hw := width_pos N
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e := right_sub_left N k
  obtain ⟨K, h1, h2, h3, h4⟩ := h hf n hn (left N k) (width N) (1/√((n:ℝ)*width N))
    (left_nonneg _ _) hw (by linarith [right_le hk]) hhalf (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hcount))
    (by rw [div_pow, sq_sqrt (by positivity)]; field_simp)
  refine ⟨K, h1, h2, h3, ?_⟩
  filter_upwards [h4, hf.reg n, off_time hf n (left N k)] with X hX hR hoff x hx
  rcases hx.1.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_pow two_ne_zero]
    have := h1 X
    positivity
  have hx' : x ∈ Ioc (left N k) (left N k + width N) := ⟨hlt, by linarith [hx.2]⟩
  have h5 := hX ((x-left N k)/width N) ⟨div_nonneg (by linarith) hw.le,
    (div_le_one hw).mpr (by linarith [hx'.2])⟩
  have h6 := window_preState (w := times f X) hR.inj hw hcount hx'
  have h7 : (∑ i, if (times f X).2 i ≤ left N k then (1:ℝ) else 0) =
      before (times f X) (left N k) := by
    unfold before
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (times f X).2 i ≤ left N k ↔ (times f X).2 i < left N k :=
      ⟨fun h => h.lt_of_ne (hoff i), fun h => h.le⟩
    simp only [this]
  rw [h7] at h6
  change preState (1/√((n:ℝ)*width N)) _ _ =
    (disc f X x - disc f X (left N k))/√((n:ℝ)*width N) at h6
  rw [h6, div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at h5
  exact h5

end OracleCount.PilotFine
