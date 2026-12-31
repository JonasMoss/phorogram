import StringBins.Trace
import Penalised.Fourth
import Mathlib.Tactic

/-! # Tools for the rate of the vertices

The slope at a fixed point, the slope seen from another point, and the moments of the largest move of
the path on [-1,0]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautRange GrownNoise
open OracleCount.Penalised.Local (Path wiener osc)

variable {a b c ε h t x y : ℝ} {w : Path}

/-- The slope of the majorant is nonincreasing. -/
theorem slope_anti (hw : StringShare.Tame w) (hx : ¬ Touch w x) (hy : ¬ Touch w y) (hxy : x ≤ y) :
    StringShare.slope w y ≤ StringShare.slope w x := by
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above hw hx
  obtain ⟨b1, b2, b3, b4, -⟩ := line_above hw hy
  by_contra hn
  linarith [top_mono a3 b4 (not_le.1 hn)]

/-- A fixed point is almost surely not a vertex. -/
theorem free_at (x : ℝ) : ∀ᵐ w ∂motion, ¬ Touch w x := by
  filter_upwards [(see_law x).quasiMeasurePreserving.ae zero_free] with w h
  rwa [see_touch, add_zero] at h

theorem slope_see (x : ℝ) : ∀ᵐ w ∂motion, StringShare.slope w x = StringShare.slope (see x w) 0 - 2*x := by
  filter_upwards [motion_tame, free_at x] with w h1 h2
  rw [see_slope h1 h2]; ring

theorem slope_at (x : ℝ) : MemLp (StringShare.slope · x) 3 motion ∧
    ∫ w, StringShare.slope w x ∂motion = ∫ w, StringShare.slope w 0 ∂motion - 2*x := by
  have h1 : MemLp (fun w => StringShare.slope (see x w) 0) 3 motion :=
    slope_cube.comp_measurePreserving (see_law x)
  have h2 : MemLp (fun w => StringShare.slope (see x w) 0 - 2*x) 3 motion := h1.sub (memLp_const _)
  refine ⟨(memLp_congr_ae (slope_see x)).2 h2, ?_⟩
  have h3 : AEStronglyMeasurable (StringShare.slope · 0) (motion.map (see x)) :=
    (see_law x).map_eq.symm ▸ slope_meas.aestronglyMeasurable
  have h4 : ∫ w, StringShare.slope (see x w) 0 ∂motion = ∫ w, StringShare.slope w 0 ∂motion := by
    rw [← integral_map (see_meas x).aemeasurable h3, (see_law x).map_eq]
  rw [integral_congr_ae (slope_see x), integral_sub (h1.integrable (by norm_num)) (integrable_const _),
    h4]
  simp

/-- A mean does not depend on the point from which the path is seen. -/
theorem mean_see {f : Path → ℝ} (hf : AEMeasurable f motion) (x : ℝ) :
    ∫ w, f (see x w) ∂motion = ∫ w, f w ∂motion := by
  have h3 : AEStronglyMeasurable f (motion.map (see x)) :=
    (see_law x).map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← integral_map (see_meas x).aemeasurable h3, (see_law x).map_eq]

/-! ### The largest move on [-1,0] -/

/-- The path run backwards. -/
def flip (w : Path) : Path := ⟨fun t => w (-t), by fun_prop⟩

theorem flip_meas : Measurable flip := ContinuousMap.measurable_iff_eval.2 fun t => ev (-t)

/-- The largest move of the path on [-1,0]. -/
def move (w : Path) : ℝ := osc (flip w)

theorem move_nonneg (w : Path) : 0 ≤ move w := Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_move (w : Path) (hs : -1 ≤ t) (ht : t ≤ 0) : |w t - w 0| ≤ move w := by
  have hb : BddAbove (range fun x : Icc (0:ℝ) 1 => |flip w x - flip w 0|) :=
    (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |flip w x - flip w 0|) by
      fun_prop)).bddAbove
  have := le_ciSup hb ⟨-t, by linarith, by linarith⟩
  simpa [move, osc, flip] using this

theorem move_meas : Measurable move := by
  have h : Measurable osc := by
    apply LowerSemicontinuous.measurable
    refine lowerSemicontinuous_ciSup (f := fun (x : Icc (0:ℝ) 1) (W : Path) => |W x - W 0|) ?_
      fun x => (by fun_prop : Continuous _).lowerSemicontinuous
    exact fun W => (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by
      fun_prop)).bddAbove
  exact h.comp flip_meas

theorem move_pow (k : ℕ) : Integrable (fun w => move w^k) motion := by
  have hm : AEStronglyMeasurable (fun w => move w^k) (two.map join) :=
    (move_meas.pow_const k).aestronglyMeasurable
  rw [motion, integrable_map_measure hm join_meas.aemeasurable]
  refine ((Penalised.Local.osc_pow_int k).comp_snd wiener).congr (ae_of_all _ fun p => ?_)
  have e : move (join p) = osc p.2 := by
    refine iSup_congr fun x => ?_
    change |X (-(x:ℝ)) p - X (-0) p| = _
    rw [neg_zero, X_zero, X_left (neg_nonpos.2 x.2.1), neg_neg, sub_zero, later]
    simp [Real.coe_toNNReal _ x.2.1]
  simp only [Function.comp, e]

/-- The path on [-h,0] in the units of h. -/
theorem move_scale (hh : 0 < h) (h0 : w 0 = 0) (hs : -h ≤ t) (ht : t ≤ 0) :
    |w t| ≤ √h * move (stretch h w) := by
  have h1 := le_move (t := t/h) (stretch h w) (by rw [le_div_iff₀ hh]; linarith)
    (div_nonpos_of_nonpos_of_nonneg ht hh.le)
  have e1 : stretch h w (t/h) = (√h)⁻¹ * w t := by
    change (√h)⁻¹ * w (h*(t/h)) = _
    rw [mul_div_cancel₀ _ hh.ne']
  have e2 : stretch h w 0 = 0 := by
    change (√h)⁻¹ * w (h*0) = _; rw [mul_zero, h0, mul_zero]
  rw [e1, e2, sub_zero, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg h)] at h1
  rwa [inv_mul_le_iff₀ (Real.sqrt_pos.2 hh)] at h1

theorem move_law (hh : 0 < h) (k : ℕ) : Integrable (fun w => move (stretch h w)^k) motion ∧
    ∫ w, move (stretch h w)^k ∂motion = ∫ w, move w^k ∂motion := by
  have hs := stretch_law hh
  refine ⟨hs.integrable_comp_of_integrable (move_pow k), ?_⟩
  have h3 : AEStronglyMeasurable (fun w => move w^k) (motion.map (stretch h)) :=
    (move_meas.pow_const k).aestronglyMeasurable
  rw [← integral_map (stretch_meas _).aemeasurable h3, hs.map_eq]

end OracleCount.StringBins
