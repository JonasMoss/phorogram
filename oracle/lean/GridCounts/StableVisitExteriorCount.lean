module
public import GridCounts.StableSlideBridge
public import GridCounts.StableSideSum
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # Counting contacts around an exterior prediction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Given the trace outside a bin, the predicted height may be different
at every interior lattice site. Sum the conditional Gaussian bounds
over the sites, then charge each bin with many contacts to that sum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitExteriorPoints {u : ℝ} (hu : 0 < u) (b c H : ℝ)
    (f : (ℝ → ℝ) → ℝ → ℝ) (W : ℝ → ℝ) :=
  (sampleSites_finite 0 (b+u) (c-u) hu).toFinset.filter fun z => |W z - f W z| ≤ H

private theorem measurableSet_exterior_threshold {Ω : Type*} [MeasurableSpace Ω]
    (I : Finset ℝ) (F : ℝ → Set Ω) (hF : ∀ z, MeasurableSet (F z)) (n : ℕ) :
    MeasurableSet {p | n ≤ (I.filter fun z => p ∈ F z).card} := by
  have h : (fun p => (I.filter fun z => p ∈ F z).card) =
      fun p => ∑ z ∈ I, (F z).indicator (fun _ => (1:ℕ)) p := by
    ext p
    simp [Set.indicator]
  exact measurableSet_le (measurable_const (a:=n)) (show Measurable
      (fun p => (I.filter fun z => p ∈ F z).card) by
    rw [h]
    exact Finset.measurable_sum _ fun z _ => measurable_const.indicator (hF z))

theorem measurableSet_visitExteriorPoints {u : ℝ} (hu : 0 < u) (b c H : ℝ)
    (f : (ℝ → ℝ) → ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    MeasurableSet {W | n ≤ (visitExteriorPoints hu b c H f W).card} := by
  exact measurableSet_exterior_threshold _ (fun z => {W | |W z - f W z| ≤ H})
    (fun _ => measurableSet_le (by fun_prop) measurable_const) n

private theorem exterior_count_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (G : Set Ω) (hG : MeasurableSet G)
    (I : Finset ℝ) (F : ℝ → Set Ω) (hF : ∀ z, MeasurableSet (F z)) (n : ℕ) :
    (n:ℝ) * μ.real {p | p ∈ G ∧ n ≤ (I.filter fun z => p ∈ F z).card} ≤
      ∑ z ∈ I, μ.real (G ∩ F z) := by
  let U := {p | p ∈ G ∧ n ≤ (I.filter fun z => p ∈ F z).card}
  let g (z : ℝ) := (G ∩ F z).indicator (fun _ => (1:ℝ))
  have hU : MeasurableSet U := hG.inter (measurableSet_exterior_threshold I F hF n)
  have hi (z) (_ : z ∈ I) : Integrable (g z) μ :=
    (integrable_const _).indicator (hG.inter (hF z))
  have hp (p : Ω) : U.indicator (fun _ => (n:ℝ)) p ≤ ∑ z ∈ I, g z p := by
    by_cases h : p ∈ U
    · rw [Set.indicator_of_mem h]
      simp only [g,Set.indicator,Set.mem_inter_iff,h.1,true_and,sum_boole]
      exact_mod_cast h.2
    rw [Set.indicator_of_notMem h]
    exact sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have h := integral_mono ((integrable_const _).indicator hU) (integrable_finsetSum _ hi) hp
  rw [integral_finsetSum _ hi,integral_indicator_const _ hU,smul_eq_mul,mul_comm] at h
  exact h.trans_eq (sum_congr rfl fun z _ => integral_indicator_one (μ:=μ) (hG.inter (hF z)))

private theorem exterior_site {b c z H : ℝ} (hb : 0 ≤ b) (hbz : b < z)
    (hzc : z < c) (hH : 0 ≤ H) (E : Set (ℝ → ℝ)) (hE : MeasurableSet E)
    (f : (ℝ → ℝ) → ℝ → ℝ) (hf : Measurable f) :
    lineLaw.real {p | outsideTrace b c p ∈ E ∧
      |linePath p z - linePath p 0 - f (outsideTrace b c p) z| ≤ H} ≤
      lineLaw.real {p | outsideTrace b c p ∈ E} * (2*H/√((z-b)*(c-z)/(c-b))) := by
  let v := (z-b)*(c-z)/(c-b)
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr hbz) (sub_pos.mpr hzc))
    (sub_pos.mpr (hbz.trans hzc))
  let Y := fun p => linePath p z - splitChord (linePath p) z b c
  let g := fun W => (f W z - splitChord W z b c)/v
  have hY : Measurable Y := by unfold Y splitChord linePath; fun_prop
  have hg : Measurable g := by unfold g splitChord; fun_prop
  have h := stable_slope_conditional (measurable_outsideTrace b c) hE hg hY
    (side_bridge_law hb hbz hzc).1 (outsideTrace_indep hb hbz hzc) hv (div_nonneg hH hv.le)
  rw [show 2*(H/v)*√v = 2*H/√v by field_simp; rw [sq_sqrt hv.le]] at h
  refine le_trans (measureReal_mono ?_) h
  rintro p ⟨hp,hz⟩
  refine ⟨hp,?_⟩
  unfold g Y
  rw [← sub_div,abs_div,abs_of_pos hv,div_le_div_iff_of_pos_right hv]
  convert hz using 2
  unfold splitChord
  rw [outsideTrace_of_le hb le_rfl,outsideTrace_of_ge (hbz.trans hzc) le_rfl,
    sub_sub_sub_cancel_right]
  ring

theorem visit_exterior_count {u t b c A B : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hut : u*t^5 = 1) (hA : 0 < A) (hB : 0 < B) (hb : 0 ≤ b) (hbc : b < c)
    (hw : c-b ≤ B/t^2) (E : Set (ℝ → ℝ)) (hE : MeasurableSet E)
    (f : (ℝ → ℝ) → ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    (n:ℝ)*lineLaw.real {p | outsideTrace b c p ∈ E ∧
      n ≤ (visitExteriorPoints hu b c (A/t^4) (fun _ => f (outsideTrace b c p))
        (fun z => linePath p z - linePath p 0)).card} ≤
      lineLaw.real {p | outsideTrace b c p ∈ E}*(8*A*√B) := by
  let I := (sampleSites_finite 0 (b+u) (c-u) hu).toFinset
  let G := {p | outsideTrace b c p ∈ E}
  let F (z : ℝ) := {p | |linePath p z - linePath p 0 - f (outsideTrace b c p) z| ≤ A/t^4}
  have hF (z) : MeasurableSet (F z) := by
    have := measurable_outsideTrace b c
    unfold F linePath
    exact measurableSet_le (by fun_prop) measurable_const
  have hI {z} (hz : z ∈ I) := (sampleSites_finite 0 (b+u) (c-u) hu).mem_toFinset.mp hz
  have hi (z) (hz : z ∈ I) : b < z ∧ z < c := by
    obtain ⟨_,h₁,h₂⟩ := hI hz
    constructor <;> linarith
  have h (z) (hz : z ∈ I) : lineLaw.real (G ∩ F z) ≤
      lineLaw.real G * (2*(A/t^4)/√((z-b)*(c-z)/(c-b))) :=
    exterior_site hb (hi z hz).1 (hi z hz).2 (by positivity) E hE f hf
  refine (exterior_count_le lineLaw G (hE.preimage (measurable_outsideTrace b c))
    I F hF n).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (side_sum ht hu hut hA hB hbc hw I hi
    (fun z hz v hv => lattice_sep 0 hu _ (hI hz).1 _ (hI hv).1)
    (fun z hz => by linarith only [(hI hz).2.1])
    (fun z hz => by linarith only [(hI hz).2.2])) measureReal_nonneg

end OracleCount.GridCone
