module

public import TwoNormal.OuterMain
public import CantorBins.StairMain
import TameBins.GapPieces
import Mathlib.Tactic

/-!
# The bins outside of the flat intervals are nearly normal

`Outer h J n δ R` holds for all best cores of `h`. In a core with the least number of bins there are
few bins in the flat intervals (`Stair.least_add`). So `R` is close to the least count of `h`, which
has a normal limit (`rest_normal`).

The statistic `R` does not depend on the data in the flat intervals. So `R` has the same law for all
twins of `h`. To see this, all observations in the flat intervals are moved to one place there
(`still`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Law
open TameBins CantorBins
open TameBins.FlatPiece (Outside)
open CantorBins.Stair (Stage sq_close stage_of_converges least_add noCritical)
open OracleCount (Batch draw countIn)
open OracleCount.CLT (countField field_congr countField_le)

variable {h g : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {R : Batch → ℝ} {δ ε : ℝ}

/-- The least count is square integrable. -/
theorem least_memLp (hh : Level h) (n : ℕ) :
    MemLp (fun X => (least h (Icc 0 1) X : ℝ)) 2 (samples h n) := by
  have hd := hh.shape.density
  have := hd.prob_samples n
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  refine MemLp.of_bound (hcast.comp_aemeasurable
    (aemeasurable_least hd hh.domain n)).aestronglyMeasurable n ?_
  filter_upwards [bounded_count hd hh.domain n] with X hX
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hX.1

/-- `R` is close to the least count of `h`. -/
theorem outer_least (hh : Level h) (hJ : Flats h J) (hn : 0 < n) (hR : Outer h J n δ R) :
    ∫ X, (R (draw n X) - least h (Icc 0 1) X) ^ 2 ∂samples h n ≤ 2 * (δ * n) + 2 * (9 * K) ^ 2 := by
  have hd := hh.shape.density
  have := hd.prob_samples n
  obtain ⟨-, -, h3⟩ := hR
  obtain ⟨E, e1, e2, e3⟩ := h3 h (Out.Twin.self hh)
  choose c hc using fun k => FlatPiece.ae_setup hd hh.domain (hJ.flat k) n
  have key : ∀ᵐ X ∂samples h n, (R (draw n X) - least h (Icc 0 1) X) ^ 2 ≤
      2 * E X ^ 2 + 2 * (9 * K) ^ 2 := by
    filter_upwards [e3, Rest.exists_cores hd hh.domain hn, ae_all_iff.2 hc]
      with X hX ⟨⟨s, hs, hl⟩, _⟩ hS
    have k1 := least_add hd hn hJ hS hs
    rw [hl] at k1
    have k2 : ∑ k, (Rest.inside (shut (J k)) s : ℝ) ≤ 9 * K := by
      exact_mod_cast (Nat.add_le_add_iff_left.1 k1 : _ ≤ 9 * K)
    have k3 : 0 ≤ ∑ k, (Rest.inside (shut (J k)) s : ℝ) :=
      Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
    have k4 := abs_le.1 (hX s hs)
    rw [hl] at k4
    have k5 : |R (draw n X) - least h (Icc 0 1) X| ≤ E X + 9 * K :=
      abs_le.2 ⟨by linarith [k4.2], by linarith [k4.1]⟩
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) k5 2).trans ?_
    nlinarith [sq_nonneg (E X - 9 * K)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => sq_nonneg _)
    ((e1.integrable_sq.const_mul 2).add (integrable_const _)) key).trans ?_
  refine (integral_add (e1.integrable_sq.const_mul 2) (integrable_const _)).le.trans ?_
  rw [integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **`R` is nearly normal**, for the sample from `h`. -/
theorem rest_normal (hh : Level h) (hJ : Flats h J) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ R, Outer h J n δ R →
      Stage ε ((samples h n).map fun X => (R (draw n X) - ∫ Y, R (draw n Y) ∂samples h n) / √n)
        (gaussianReal 0 (limitVar * (slopeMass h).toNNReal)) := by
  have hd := hh.shape.density
  set v := limitVar * (slopeMass h).toNNReal
  set V : ℝ := v + ε / 2
  have hV : 0 < V := by positivity
  have hlim := (hasNormalLimit hh.shape hh.domain
    (noCritical hh.shape hh.domain (Out.level_le hh)) K J hJ).1
  have hcm (n : ℕ) : MemLp (centred (least h (Icc 0 1)) h n) 2 (samples h n) := by
    have := hd.prob_samples n
    have := ((least_memLp hh n).sub (memLp_const (∫ Y, (least h (Icc 0 1) Y : ℝ) ∂samples h n)))
    exact (this.const_mul (√n)⁻¹).congr_norm (by
      have := ((this.const_mul (√(n : ℝ))⁻¹)).aestronglyMeasurable
      refine this.congr (ae_of_all _ fun X => ?_)
      simp only [centred, Pi.sub_apply]; ring) (ae_of_all _ fun X => by
        simp only [centred, Pi.sub_apply]; congr 1; ring)
  have h1 := stage_of_converges (fun n => hd.prob_samples n) hlim (fun n => (hcm n).integrable_sq)
    (gauss_sq v).1 (half_pos hε)
  set η : ℝ := min (ε ^ 2 / 4) (min 1 (ε / (2 * (2 + V))))
  have hη : 0 < η := by positivity
  have hη1 : 1 / (ε / 2) * η ≤ ε / 2 := by
    calc _ ≤ 1 / (ε / 2) * (ε ^ 2 / 4) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp; ring
  have hη2 : η * (η + 1 + V) ≤ ε / 2 := by
    have a1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have a2 : η ≤ ε / (2 * (2 + V)) := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ ε / (2 * (2 + V)) * (1 + 1 + V) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨η ^ 2 / 4, by positivity, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (9 * K) ^ 2 / η ^ 2)] with n h1 hn hn2 R hR
  have := hd.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)] at hn2
  have hQ := outer_least hh hJ hn hR
  have hRm := hR.2.1
  have hL := least_memLp hh n
  set P := samples h n
  set H : (Fin n → ℝ) → ℝ := fun X => R (draw n X)
  set L : (Fin n → ℝ) → ℝ := fun X => (least h (Icc 0 1) X : ℝ)
  have hU : MemLp (fun X => (H X - ∫ Y, H Y ∂P) / √n) 2 P := by
    have := (hRm.sub (memLp_const (∫ Y, H Y ∂P))).const_mul (√(n : ℝ))⁻¹
    refine this.congr_norm (this.aestronglyMeasurable.congr (ae_of_all _ fun X => ?_))
      (ae_of_all _ fun X => ?_)
    · simp only [Pi.sub_apply, H]; ring
    · simp only [Pi.sub_apply, H]; congr 1; ring
  have hD := hRm.sub hL
  have hdist : ∫ X, ((H X - ∫ Y, H Y ∂P) / √n - centred (least h (Icc 0 1)) h n X) ^ 2 ∂P ≤
      η ^ 2 := by
    have e (X) : ((H X - ∫ Y, H Y ∂P) / √n - centred (least h (Icc 0 1)) h n X) ^ 2 =
        ((H - L) X - ∫ Y, (H - L) Y ∂P) ^ 2 / n := by
      have : ∫ Y, (H - L) Y ∂P = ∫ Y, H Y ∂P - ∫ Y, L Y ∂P :=
        integral_sub (hRm.integrable one_le_two) (hL.integrable one_le_two)
      rw [this, centred, ← sub_div, div_pow, Real.sq_sqrt hn'.le]
      simp only [Pi.sub_apply, L]; ring
    simp only [e]
    rw [integral_div, div_le_iff₀ hn', ← variance_eq_integral hD.aestronglyMeasurable.aemeasurable]
    refine (variance_le_expectation_sq hD.aestronglyMeasurable).trans ?_
    refine (le_of_eq ?_).trans (hQ.trans (by nlinarith))
    exact integral_congr_ae (ae_of_all _ fun X => by simp [H, L])
  have hsq : ∫ X, centred (least h (Icc 0 1)) h n X ^ 2 ∂P ≤ V := by
    have := (abs_le.1 h1.second).2
    rw [integral_map (hcm n).aestronglyMeasurable.aemeasurable (by fun_prop),
      (gauss_sq v).2] at this
    simp only [V]; linarith
  obtain ⟨c1, c2⟩ := sq_close hU (hcm n) hη hdist hsq
  have h2 : Stage (ε / 2) (P.map fun X => (H X - ∫ Y, H Y ∂P) / √n)
      (P.map (centred (least h (Icc 0 1)) h n)) :=
    ⟨fun t ht => (c1 t).trans ((mul_le_mul_of_nonneg_right ht hη.le).trans hη1), c2.trans hη2⟩
  have h3 := h2.trans h1 (half_pos hε) (half_pos hε)
  rwa [add_halves] at h3

/-! ## The same law for all twins -/

/-- The flat intervals with their left ends. -/
def zone (J : Fin K → Set ℝ) : Set ℝ := ⋃ k, Ico (sInf (J k)) (sSup (J k))

open Classical in
/-- All points of the flat intervals are moved to the place `x₀`. -/
def still (J : Fin K → Set ℝ) (x₀ x : ℝ) : ℝ := if x ∈ zone J then x₀ else x

theorem zone_meas : MeasurableSet (zone J) := MeasurableSet.iUnion fun _ => measurableSet_Ico

theorem still_meas (x₀ : ℝ) : Measurable (still J x₀) :=
  Measurable.ite zone_meas measurable_const measurable_id

theorem still_law (hh : Level h) (hJ : Flats h J) (hg : Twin h J g) (x₀ : ℝ) :
    (law g).map (still J x₀) = (law h).map (still J x₀) := by
  classical
  have := hh.shape.density.prob
  have := hg.density.prob
  have hsub : (zone J)ᶜ ⊆ Out.off J := by
    refine compl_subset_compl.2 (iUnion_mono fun k => ?_)
    obtain ⟨-, -, -, e, -⟩ := (hJ.flat k).shape hh.shape.density
    conv_lhs => rw [e]
    exact Ioo_subset_Ico_self
  have hc : law g (zone J) = law h (zone J) := by
    rw [← compl_compl (zone J), prob_compl_eq_one_sub zone_meas.compl,
      prob_compl_eq_one_sub zone_meas.compl,
      Out.law_eq zone_meas.compl (Out.eqOn hg hsub)]
  ext t ht
  have hs (f : ℝ → ℝ) : law f (still J x₀ ⁻¹' t) =
      law f (t \ zone J) + if x₀ ∈ t then law f (zone J) else 0 := by
    have e : still J x₀ ⁻¹' t = (t \ zone J) ∪ if x₀ ∈ t then zone J else ∅ := by
      ext x
      by_cases hx : x ∈ zone J <;> by_cases hx₀ : x₀ ∈ t <;> simp [still, hx, hx₀]
    rw [e]
    split_ifs with hx
    · exact measure_union disjoint_sdiff_left zone_meas
    · simp
  rw [Measure.map_apply (still_meas x₀) ht, Measure.map_apply (still_meas x₀) ht, hs, hs, hc,
    Out.law_eq (ht.diff zone_meas) (Out.eqOn hg fun x hx => hsub hx.2)]

/-- **The statistic `R` for a twin.** Up to a null set it is a function `F` that does not change if
observations are moved in the flat intervals, and it has the law that it has for `h`. -/
theorem outer_twin (hh : Level h) (hJ : Flats h J) (hg : Twin h J g) (hR : Outer h J n δ R) :
    ∃ F : (Fin n → ℝ) → ℝ, Measurable F ∧
      (∀ k, Outside (Ico (sInf (J k)) (sSup (J k))) fun X => (F X : ℂ)) ∧
      (∀ᵐ X ∂samples g n, F X = R (draw n X)) ∧
      (samples g n).map F = (samples h n).map fun X => R (draw n X) := by
  classical
  have hd := hh.shape.density
  have := hd.prob
  have := hg.density.prob
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (zone J).Nonempty → x₀ ∈ ⋃ k, J k := by
    by_cases hz : (zone J).Nonempty
    · obtain ⟨x, hx⟩ := hz
      obtain ⟨k, -⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy⟩ := (hJ.flat k).nonempty
      exact ⟨y, fun _ => mem_iUnion.2 ⟨k, hy⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  have hRm : Measurable fun X : Fin n → ℝ => R (draw n X) :=
    (hR.1.mono (countField_le _) le_rfl).comp (OracleCount.measurable_draw n)
  let Ψ (X : Fin n → ℝ) (i : Fin n) : ℝ := still J x₀ (X i)
  have hΨ : Measurable Ψ :=
    Measurable.of_eval fun i => (still_meas x₀).comp (measurable_pi_apply i)
  -- the statistic does not see the points in the flat intervals
  have same (X : Fin n → ℝ) (hX : ∀ i, ∀ k, X i ≠ sInf (J k)) :
      R (draw n (Ψ X)) = R (draw n X) := by
    refine field_congr hR.1 fun S _ hS => Finset.sum_congr rfl fun i _ => ?_
    change (if still J x₀ (X i) ∈ S then 1 else 0) = if X i ∈ S then 1 else 0
    by_cases hz : X i ∈ zone J
    · have h1 : X i ∉ S := fun h1 => hS h1 (by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hz
        obtain ⟨-, -, -, e, -⟩ := (hJ.flat k).shape hd
        refine mem_iUnion.2 ⟨k, ?_⟩
        rw [e]; exact ⟨lt_of_le_of_ne hk.1 (hX i k).symm, hk.2⟩)
      have h2 : x₀ ∉ S := fun h2 => hS h2 (hx₀ ⟨_, hz⟩)
      simp [still, hz, h1, h2]
    · simp [still, hz]
  have hae (f : ℝ → ℝ) (hf : Density f) : ∀ᵐ X ∂samples f n, R (draw n (Ψ X)) = R (draw n X) := by
    filter_upwards [ae_all_iff.2 fun k => FlatPiece.samples_ne hf n (sInf (J k))] with X hX
    exact same X fun i k => hX k i
  have hmap (f : ℝ → ℝ) (hf : Density f) :
      (samples f n).map Ψ = Measure.pi fun _ => (law f).map (still J x₀) := by
    have := hf.prob
    have := (Measure.isProbabilityMeasure_map_iff (μ := law f)
      (still_meas (J := J) x₀).aemeasurable).2 inferInstance
    exact Measure.pi_map_pi fun _ => (still_meas x₀).aemeasurable
  refine ⟨fun X => R (draw n (Ψ X)), hRm.comp hΨ, fun k X Y h1 h2 => ?_, hae g hg.density, ?_⟩
  · have : Ψ X = Ψ Y := funext fun i => by
      by_cases hi : i ∈ OracleCount.inside X (Ico (sInf (J k)) (sSup (J k)))
      · have hi' := hi
        rw [h1] at hi'
        have z1 : X i ∈ zone J := mem_iUnion.2 ⟨k, OracleCount.mem_inside.1 hi⟩
        have z2 : Y i ∈ zone J := mem_iUnion.2 ⟨k, OracleCount.mem_inside.1 hi'⟩
        simp only [Ψ, still, z1, z2, ite_true]
      · simp only [Ψ, h2 i hi]
    simp only [this]
  · rw [← Measure.map_congr (hae h hd)]
    change (samples g n).map ((fun X => R (draw n X)) ∘ Ψ) =
      (samples h n).map ((fun X => R (draw n X)) ∘ Ψ)
    rw [← Measure.map_map hRm hΨ, ← Measure.map_map hRm hΨ, hmap g hg.density, hmap h hd,
      still_law hh hJ hg]

end TwoNormal.Law
