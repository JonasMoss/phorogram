module
public import GridCounts.StableThick
import Mathlib.Tactic

/-! # Visit factors measurable within one time block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The Poisson fourth moment must hold before conditioning on sample
size. This lets the tree partition function combine disjoint blocks.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem regional_fourth {m : ℕ} {A : Set ℝ} {M : ℝ} {P : Measure Batch}
    (hA : MeasurableSet A) (s : ℕ → Finset ℕ) (K : ℕ → ℕ → Batch → ℝ) (hM : 0 ≤ M)
    (hs : ∀ j ≤ m, (s j).card ≤ 2^j)
    (hm : ∀ j ≤ m, ∀ i ∈ s j, Measurable[regionField A] (K j i))
    (hi : ∀ j ≤ m, ∀ i ∈ s j, Integrable (fun x => K j i x ^ 4) P)
    (hb : ∀ j ≤ m, ∀ i ∈ s j, (∫ x, K j i x ^ 4 ∂P) ≤ M) :
    ∃ U : Batch → ℝ, Measurable[regionField A] U ∧ (∀ x, 0 ≤ U x) ∧
      Integrable (fun x => U x ^ 4) P ∧ (∫ x, U x ^ 4 ∂P) ≤ 3*M ∧
      ∀ j ≤ m, ∀ i ∈ s j, ∀ x, K j i x ≤ (4/3:ℝ)^j * U x := by
  have hle := region_le hA
  obtain ⟨U,hu,h0,hi',hb',hs'⟩ := @visit_fourth Batch (regionField A) (P.trim hle) M
    m s K hM hs hm (fun j hj i hi' =>
      (hi j hj i hi').trim hle ((hm j hj i hi').pow_const 4).stronglyMeasurable)
    (fun j hj i hi' => (integral_trim hle
      ((hm j hj i hi').pow_const 4).stronglyMeasurable).symm.trans_le (hb j hj i hi'))
  exact ⟨U,hu,h0,integrable_of_integrable_trim hle hi',
    (integral_trim hle (hu.pow_const 4).stronglyMeasurable).trans_le hb',hs'⟩

theorem regional_tube {n d k : ℕ} (hk : k < 2^d) (hw : 1 ≤ (n:ℝ)*width d) :
    ∃ K : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] K ∧
      (∀ w, 1 ≤ K w) ∧ Integrable (fun w => K w ^ 4) (poissonSample uniformTime n) ∧
      (∫ w, K w ^ 4 ∂poissonSample uniformTime n) ≤ Tube.momentBound 12 tubeFactor 4 ∧
      ∀ᵐ X ∂iidLaw linearLaw n, VisitTube (sampleTimes n X) d k (K (sampleTimes n X)) := by
  let a := left d k
  let b := width d
  have hb := width_pos d
  have he : a+b = right d k := by unfold a b; rw [← right_sub_left,add_sub_cancel]
  have hab : a+b ≤ 1 := he.trans_le (right_le hk)
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hw) hb.le
  let P := poissonSample uniformTime n
  let ε := 1/√((n:ℝ)*b)
  have hmesh := window_mesh_laws (n:ℝ≥0) (left_nonneg d k) hb hab
    (by unfold ε b; positivity : 0 < ε)
    ((div_le_one (by unfold b; positivity)).mpr (one_le_sqrt.mpr hw))
    (by rw [NNReal.coe_natCast]; unfold ε b; rw [div_pow,sq_sqrt (by positivity)]; field_simp)
  have hle := (windowRecord_measurable hmesh).comap_le
  have : @IsProbabilityMeasure Batch (windowField a b) (P.trim hle) :=
    ⟨by rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)),measure_univ]⟩
  obtain ⟨K,hK,h1,hi,hall⟩ := @MeshLaws.tube_envelope Batch (windowField a b)
    (P.trim hle) _ ε _ (hmesh.trim hle (fun _ _ ht => windowJumps_mem hb ht)
      (windowField_cells a b))
  rw [← he]
  refine ⟨K,hK.mono (window_region a hb) le_rfl,h1,integrable_of_integrable_trim hle (hi 4).1,
    (integral_trim hle (hK.pow_const 4).stronglyMeasurable).trans_le (hi 4).2,?_⟩
  filter_upwards [ae_sampleTimes (Nat.cast_pos.mp hn) (ae_of_ae_trim hle hall)] with X hx
  unfold VisitTube
  intro _ u hu r hr
  exact (time_le_tubeMass ε (windowJumps a b (sampleTimes n X)) u r).trans (hx u hu r hr)

theorem regional_log {n : ℕ} {A : Set ℝ} (hn : 0 < n) (hA : MeasurableSet A)
    (f : Batch → ℝ≥0∞) (hf : Measurable[regionField A] f)
    (hb : (∫⁻ w, f w ∂poissonSample uniformTime n) ≤ 1) :
    ∃ Z : Batch → ℝ, Measurable[regionField A] Z ∧ (∀ w, 0 ≤ Z w) ∧
      (∀ p : ℕ, Integrable (fun w => Z w ^ p) (poissonSample uniformTime n) ∧
        (∫ w, Z w ^ p ∂poissonSample uniformTime n) ≤ (p.factorial : ℝ) * (1+1)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ t : ℝ,
        ENNReal.ofReal (exp t) ≤ f (sampleTimes n X) → t ≤ Z (sampleTimes n X) := by
  have hm : Measurable f := hf.mono (region_le hA) le_rfl
  have hfin : ∫⁻ w, f w ∂poissonSample uniformTime n ≠ ⊤ := (hb.trans_lt (by simp)).ne
  have hae := ae_lt_top hm hfin
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  let W := fun w => (f w).toReal
  have hw (w) : 0 ≤ W w := ENNReal.toReal_nonneg
  have hW : ∫ w, W w ∂poissonSample uniformTime n ≤ 1 := by
    unfold W
    rw [integral_toReal hm.aemeasurable hae]
    exact (ENNReal.toReal_mono (by simp) hb).trans_eq ENNReal.toReal_one
  let Z := fun X => log (1+W X)
  have hmZ : Measurable Z :=
    (measurable_const.add hm.ennreal_toReal).log
  have hZ (X) : 0 ≤ Z X := log_nonneg (le_add_of_nonneg_right (hw X))
  refine ⟨Z,(measurable_const.add hf.ennreal_toReal).log,hZ,?_,?_⟩
  · intro p
    let R := fun X => (p.factorial:ℝ)*(1+W X)
    have hR : Integrable R (poissonSample uniformTime n) := ((integrable_const 1).add hi).const_mul _
    have hle (X) : Z X ^ p ≤ R X := by
      have hz := Real.pow_div_factorial_le_exp _ (hZ X) p
      rw [show exp (Z X) = 1+W X from exp_log (by linarith [hw X])] at hz
      exact (div_le_iff₀' (by positivity : 0 < (p.factorial:ℝ))).mp hz
    have hZi : Integrable (fun X => Z X ^ p) (poissonSample uniformTime n) :=
      hR.mono' (hmZ.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun X => by
          rw [Real.norm_of_nonneg (pow_nonneg (hZ X) p)]
          exact hle X)
    refine ⟨hZi,(integral_mono hZi hR hle).trans ?_⟩
    unfold R
    rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) (by positivity)
  · filter_upwards [ae_sampleTimes hn hae] with X hX t ht
    have ht' : exp t ≤ W (sampleTimes n X) := (ENNReal.ofReal_le_iff_le_toReal hX.ne).mp ht
    exact (le_log_iff_exp_le (by linarith [hw (sampleTimes n X)] :
      0 < 1+W (sampleTimes n X))).mpr (ht'.trans (le_add_of_nonneg_left zero_le_one))

end OracleCount.GridCone
