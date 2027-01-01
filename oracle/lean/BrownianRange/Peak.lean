module

public import BrownianRange.Passage
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # The joint law of the maximum and its time, as an upper bound

Let U(d) be the largest value of W_s - ds. The square falls between d and d' by at most
(d'-d) 2Uτ, where τ is the time of the maximum. `peak_mean` bounds the mean of min(·, c) of this
decrease by its mean when (U,τ) has density 2d m/√(2π s³) e^{-(m+ds)²/(2s)}. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {d d' m ε c : ℝ} {W : Path}

theorem dens_nonneg (hm : 0 ≤ m) (d s : ℝ) (hs : 0 ≤ s) : 0 ≤ dens d m s := by
  unfold dens; positivity

theorem dens_meas (d : ℝ) : Measurable fun p : ℝ × ℝ => dens d p.1 p.2 := by unfold dens; fun_prop

/-- The mean of min(2mT, c) for the passage time T of the level m. -/
def layer (d c m : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (dens d m s) * trim c (2*m*s)

theorem layer_meas (d c : ℝ) : Measurable (layer d c) := by
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
    ENNReal.ofReal (dens d p.1 p.2) * trim c (2*p.1*p.2)) ?_
  exact (ENNReal.measurable_ofReal.comp (dens_meas d)).mul ((trim_cont c).measurable.comp (by fun_prop))

theorem level_bound (hd : 0 < d) (hdd : d < d') (hm : 0 < m) (hε : 0 < ε) (hc : 0 ≤ c) :
    ∫⁻ W in {W | m < up d W ∧ up d W < m+ε}, trim c (2*m*((m - up d' W)/(d'-d))) ∂wiener ≤
      ENNReal.ofReal (2*d*ε) *
        (layer d c (m+ε) + ENNReal.ofReal (c*ε) * ENNReal.ofReal (2*d*exp (-(2*d)*m))) := by
  have hmε := add_pos hm hε
  refine (level_step hd hdd hm hε (τ := fun W => pass d (m+ε) W) ?_ (reach_meas ..) c).trans ?_
  · filter_upwards [start_zero] with W hW h using pass_spec hmε hW h
  have hθ : 1 - exp (-(2*d*ε)) ≤ 2*d*ε := by linarith [add_one_le_exp (-(2*d*ε))]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) (add_le_add (le_of_eq ?_) ?_)
  · exact pass_law hd hmε (g := fun s => trim c (2*(m+ε)*s)) ((trim_cont c).measurable.comp (by fun_prop))
  · rw [ENNReal.ofReal_mul hc, mul_assoc, ← ENNReal.ofReal_mul hε.le]
    refine mul_le_mul_right ?_ _
    have hs : Reach d (m+ε) ≤ᵐ[wiener] {W | m ≤ up d W} := by
      filter_upwards [upE_finite hd] with W hW h
      obtain ⟨s, hs⟩ := h
      exact (by linarith : m ≤ m+ε).trans (hs.trans (le_up hW s.2))
    rw [measure_diff' _ (reach_meas ..).nullMeasurableSet (measure_ne_top _ _), measure_congr (union_ae_eq_left_iff_ae_subset.2 hs),
      line_prob hd hmε.le]
    refine (tsub_le_tsub_right (up_ge hd hm.le) _).trans ?_
    rw [← ENNReal.ofReal_sub _ (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : exp (-(2*d*(m+ε))) = exp (-(2*d)*m) * exp (-(2*d*ε)) := by rw [← exp_add]; ring_nf
    rw [this, show -(2*d*m) = -(2*d)*m by ring]
    have := mul_le_mul_of_nonneg_left hθ (exp_pos (-(2*d)*m)).le
    linarith

private def lhs (d d' c ε : ℝ) (m : ℝ) (W : Path) : ℝ≥0∞ :=
  {W | m < up d W ∧ up d W < m+ε}.indicator (fun W => trim c (2*m*((m - up d' W)/(d'-d)))) W

private theorem lhs_meas (d d' c ε : ℝ) : Measurable (Function.uncurry (lhs d d' c ε)) := by
  have h1 : Measurable fun p : ℝ × Path => up d p.2 := (up_meas d).comp measurable_snd
  have h2 : Measurable fun p : ℝ × Path => up d' p.2 := (up_meas d').comp measurable_snd
  have h3 : Measurable fun p : ℝ × Path => trim c (2*p.1*((p.1 - up d' p.2)/(d'-d))) :=
    (trim_cont c).measurable.comp (by fun_prop)
  exact h3.indicator ((measurableSet_lt measurable_fst h1).inter
    (measurableSet_lt h1 (measurable_fst.add_const ε)))

private theorem lhs_ge (hdd : d < d') (h : ε < up d W) (hε : 0 < ε) :
    ENNReal.ofReal ε * trim c (2*(up d W-ε)*((up d W - ε - up d' W)/(d'-d))) ≤
      ∫⁻ m in Ioi (0:ℝ), lhs d d' c ε m W := by
  have hδ := sub_pos.2 hdd
  set U := up d W
  set V := up d' W
  have hV : 0 ≤ V := up_nonneg _ _
  calc _ = ∫⁻ m in Ioo (U-ε) U, trim c (2*(U-ε)*((U - ε - V)/(d'-d))) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel, mul_comm]
    _ ≤ ∫⁻ m in Ioo (U-ε) U, lhs d d' c ε m W := by
        refine setLIntegral_mono' measurableSet_Ioo fun m hm => ?_
        unfold lhs
        rw [indicator_of_mem (show W ∈ {W | m < up d W ∧ up d W < m+ε} from
          ⟨hm.2, by linarith [hm.1]⟩)]
        rcases le_total (U-ε) V with h1 | h1
        · have h2 : 2*(U-ε)*((U - ε - V)/(d'-d)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith)
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
          have h3 : trim c (2*(U-ε)*((U - ε - V)/(d'-d))) = 0 :=
            ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans h2)
          rw [h3]; exact zero_le
        · have hm1 := hm.1
          refine trim_mono c (mul_le_mul (by linarith) (by gcongr) ?_ (by linarith))
          exact div_nonneg (by linarith) hδ.le
    _ ≤ _ := lintegral_mono_set fun m hm => show 0 < m by linarith [hm.1]

private theorem exp_mass (hd : 0 < d) :
    ∫⁻ m in Ioi (0:ℝ), ENNReal.ofReal (2*d*exp (-(2*d)*m)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi (by linarith : -(2*d) < 0) 0).const_mul _)
    (Eventually.of_forall fun m => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -(2*d) < 0)]
  rw [mul_zero, exp_zero, show 2*d*(-1/(-(2*d))) = 1 by field_simp, ENNReal.ofReal_one]

private theorem mean_step (hd : 0 < d) (hdd : d < d') (hε : 0 < ε) (hc : 0 ≤ c) :
    ∫⁻ W, {W | ε < up d W}.indicator
        (fun W => trim c (2*(up d W-ε)*((up d W - ε - up d' W)/(d'-d)))) W ∂wiener ≤
      ENNReal.ofReal (2*d) * (∫⁻ m in Ioi (0:ℝ), layer d c m) + ENNReal.ofReal (2*d*c*ε) := by
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  rw [← ENNReal.mul_le_mul_iff_right hε' ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∫⁻ m in Ioi (0:ℝ), layer d c (m+ε) ≤ ∫⁻ m in Ioi (0:ℝ), layer d c m := by
    have := (measurePreserving_add_right volume ε).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight ε) (layer d c) (Ioi ε)
    have e : (fun x : ℝ => x + ε) ⁻¹' Ioi ε = Ioi 0 := by ext x; simp
    rw [e] at this
    rw [this]
    exact lintegral_mono_set (Ioi_subset_Ioi hε.le)
  calc _ ≤ ∫⁻ W, (∫⁻ m in Ioi (0:ℝ), lhs d d' c ε m W) ∂wiener := by
        refine lintegral_mono fun W => ?_
        by_cases h : ε < up d W
        · rw [indicator_of_mem (show W ∈ {W | ε < up d W} from h)]
          exact lhs_ge hdd h hε
        · rw [indicator_of_notMem (show W ∉ {W | ε < up d W} from h), mul_zero]; exact zero_le
    _ = ∫⁻ m in Ioi (0:ℝ), ∫⁻ W, lhs d d' c ε m W ∂wiener :=
        (lintegral_lintegral_swap (lhs_meas ..).aemeasurable).symm
    _ ≤ ∫⁻ m in Ioi (0:ℝ), ENNReal.ofReal (2*d*ε) *
        (layer d c (m+ε) + ENNReal.ofReal (c*ε) * ENNReal.ofReal (2*d*exp (-(2*d)*m))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun m hm => ?_
        have hA : MeasurableSet {W | m < up d W ∧ up d W < m+ε} :=
          (measurableSet_lt measurable_const (up_meas d)).inter
            (measurableSet_lt (up_meas d) measurable_const)
        unfold lhs
        rw [lintegral_indicator hA]
        exact level_bound hd hdd hm hε hc
    _ = ENNReal.ofReal (2*d*ε) * ((∫⁻ m in Ioi (0:ℝ), layer d c (m+ε)) + ENNReal.ofReal (c*ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (by fun_prop),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exp_mass hd, mul_one]
    _ ≤ ENNReal.ofReal (2*d*ε) * ((∫⁻ m in Ioi (0:ℝ), layer d c m) + ENNReal.ofReal (c*ε)) := by gcongr
    _ = _ := by
        have e1 : ENNReal.ofReal (2*d*ε) = ENNReal.ofReal ε * ENNReal.ofReal (2*d) := by
          rw [← ENNReal.ofReal_mul hε.le, mul_comm]
        have e2 : ENNReal.ofReal (2*d*c*ε) = ENNReal.ofReal (2*d) * ENNReal.ofReal (c*ε) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
        rw [e1, e2]; ring

/-- **The decrease of the squared maximum.** -/
theorem peak_mean (hd : 0 < d) (hdd : d < d') (hc : 0 ≤ c) :
    ∫⁻ W, trim c ((up d W^2 - up d' W^2)/(d'-d)) ∂wiener ≤
      ENNReal.ofReal (2*d) * ∫⁻ m in Ioi (0:ℝ), layer d c m := by
  have hδ := sub_pos.2 hdd
  let f (j : ℕ) : Path → ℝ≥0∞ := {W | mesh j < up d W}.indicator
    (fun W => trim c (2*(up d W-mesh j)*((up d W - mesh j - up d' W)/(d'-d))))
  have hf (j) : Measurable (f j) := by
    have h1 := up_meas d
    have h2 := up_meas d'
    exact ((trim_cont c).measurable.comp (by fun_prop)).indicator (measurableSet_lt measurable_const h1)
  have h1 : ∫⁻ W, trim c ((up d W^2 - up d' W^2)/(d'-d)) ∂wiener ≤
      ∫⁻ W, liminf (fun j => f j W) atTop ∂wiener := by
    refine lintegral_mono_ae ?_
    filter_upwards [upE_finite hd] with W hW
    have h2 := up_anti hW hdd.le
    have h3 := up_nonneg d' W
    rcases (up_nonneg d W).eq_or_lt with h | h
    · have h4 : trim c ((up d W^2 - up d' W^2)/(d'-d)) = 0 := by
        refine ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le))
        rw [← h]; nlinarith [sq_nonneg (up d' W)]
      rw [h4]; exact zero_le
    · have h5 : Tendsto (fun j => trim c (2*(up d W-mesh j)*((up d W - mesh j - up d' W)/(d'-d)))) atTop
          (𝓝 (trim c (2*up d W*((up d W - up d' W)/(d'-d))))) := by
        refine ((trim_cont c).tendsto _).comp ?_
        have h6 : Tendsto (fun j => up d W - mesh j) atTop (𝓝 (up d W)) := by
          simpa using mesh_tendsto.const_sub (up d W)
        exact (h6.const_mul 2).mul ((h6.sub_const _).div_const _)
      have h7 : (fun j => f j W) =ᶠ[atTop]
          fun j => trim c (2*(up d W-mesh j)*((up d W - mesh j - up d' W)/(d'-d))) := by
        filter_upwards [mesh_tendsto.eventually_lt_const h] with j hj
        exact indicator_of_mem (show W ∈ {W | mesh j < up d W} from hj) _
      rw [(h5.congr' h7.symm).liminf_eq]
      refine trim_mono c ?_
      rw [mul_div_assoc']
      gcongr
      nlinarith [sq_nonneg (up d W - up d' W)]
  refine h1.trans ((lintegral_liminf_le hf).trans ?_)
  have h8 : Tendsto (fun j => ENNReal.ofReal (2*d) * (∫⁻ m in Ioi (0:ℝ), layer d c m) +
      ENNReal.ofReal (2*d*c*mesh j)) atTop (𝓝 (ENNReal.ofReal (2*d) * ∫⁻ m in Ioi (0:ℝ), layer d c m)) := by
    have := (ENNReal.tendsto_ofReal (mesh_tendsto.const_mul (2*d*c))).const_add
      (ENNReal.ofReal (2*d) * ∫⁻ m in Ioi (0:ℝ), layer d c m)
    simpa using this
  rw [← h8.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j => mean_step hd hdd (mesh_pos j) hc)

end OracleCount.BrownianRange
