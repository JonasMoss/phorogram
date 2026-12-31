import StringShare.Peak

/-! # The slope at 0 and the ends of its bin

The slope of the majorant at 0 has the law of twice the highest point (`slope_law`). The two ends of
the bin and the slope have finite third moments (`ends_cube`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.TautString TautRange GrownNoise
open OracleCount.Penalised.Local (Path)

variable {w : Path} {c x z t u : ℝ}

theorem lft_meas : AEMeasurable (lft · 0) motion :=
  (reach_meas (-1)).neg.aemeasurable.congr (motion_tame.mono fun w h => (reach_eq h).2.symm)

theorem rgt_meas : AEMeasurable (rgt · 0) motion :=
  (reach_meas 1).aemeasurable.congr (motion_tame.mono fun w h => (reach_eq h).1.symm)

theorem V_ae {f : Path → ℝ} (hf : AEMeasurable f motion) : AEMeasurable (fun w => V w (f w)) motion := by
  have h3 : AEMeasurable (fun w : Path => w (f w)) motion :=
    BrownianRange.eval_joint.comp_aemeasurable (hf.prodMk aemeasurable_id)
  exact h3.sub (hf.pow_const 2)

theorem slope_meas : AEMeasurable (slope · 0) motion :=
  ((V_ae rgt_meas).sub (V_ae lft_meas)).div (rgt_meas.sub lft_meas)

theorem hull_meas : AEMeasurable (hull · 0) motion :=
  (V_ae lft_meas).add (slope_meas.mul (aemeasurable_const.sub lft_meas))

/-- The top for the slope c is the highest point of a shifted path. -/
theorem top_shift (c : ℝ) : ∀ᵐ w ∂motion, IsTop w c (top (see (-(c/2)) w) - c/2) := by
  filter_upwards [(see_law (-(c/2))).quasiMeasurePreserving.ae top_spec] with w h s
  have := h.1 (s + c/2)
  simp only [V_see] at this
  rw [show -(c/2) + (s+c/2) = s by ring,
    show -(c/2) + top (see (-(c/2)) w) = top (see (-(c/2)) w) - c/2 by ring] at this
  linarith

/-- Two laws that agree up to the end point are equal. -/
theorem law_sandwich {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (h1 : ∀ c, F (Ioi c) ≤ G (Ioi c)) (h2 : ∀ c, G (Ioi c) ≤ F (Ici c)) : F = G := by
  refine Measure.ext_of_Iic _ _ fun c => ?_
  have h3 : F (Ioi c) = G (Ioi c) := by
    refine le_antisymm (h1 c) ?_
    have e : Ioi c = ⋃ n : ℕ, Ioi (c + 1/((n:ℝ)+1)) := by
      ext x
      simp only [mem_Ioi, mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : 0 < 1/((n:ℝ)+1) := by positivity
        linarith
    have hmono : Monotone fun n : ℕ => Ioi (c + 1/((n:ℝ)+1)) := fun m n h x (hx : _ < x) => by
      have := Nat.one_div_le_one_div (α := ℝ) h
      have hx : c + 1/((m:ℝ)+1) < x := hx
      exact mem_Ioi.2 (by linarith)
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun n => (h2 _).trans (measure_mono fun x hx => ?_)
    rw [← e]
    have : 0 < 1/((n:ℝ)+1) := by positivity
    have hx : c + 1/((n:ℝ)+1) ≤ x := hx
    exact mem_Ioi.2 (by linarith)
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h3]

theorem seen (x : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    motion {w | top (see x w) ∈ S} = motion {w | top w ∈ S} :=
  (see_law x).measure_preimage (s := {w | top w ∈ S}) (top_law.1.nullMeasurable hS)

/-- **The slope at 0 has the law of twice the highest point.** -/
theorem slope_law : motion.map (slope · 0) = motion.map fun w => 2 * top w := by
  have hm : AEMeasurable (fun w => 2 * top w) motion := top_law.1.const_mul 2
  have i1 : IsProbabilityMeasure (motion.map (slope · 0)) :=
    (Measure.isProbabilityMeasure_map_iff slope_meas).2 inferInstance
  have i2 : IsProbabilityMeasure (motion.map fun w => 2 * top w) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have e (c : ℝ) : (motion.map fun w => 2 * top w) (Ioi c) =
      motion {w | top (see (-(c/2)) w) ∈ Ioi (c/2)} := by
    rw [seen _ measurableSet_Ioi, Measure.map_apply_of_aemeasurable hm measurableSet_Ioi]
    congr 1; ext w
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  refine law_sandwich (fun c => ?_) fun c => ?_
  · rw [e, Measure.map_apply_of_aemeasurable slope_meas measurableSet_Ioi]
    refine measure_mono_ae ?_
    filter_upwards [motion_tame, zero_free, top_shift c] with w h1 h2 h3 h4
    have h4 : c < slope w 0 := h4
    obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
    have := top_mono h3 a4 h4
    change c/2 < top (see (-(c/2)) w)
    linarith
  · rw [e, Measure.map_apply_of_aemeasurable slope_meas measurableSet_Ici]
    refine measure_mono_ae ?_
    filter_upwards [motion_tame, zero_free, top_shift c] with w h1 h2 h3 h4
    have h4 : c/2 < top (see (-(c/2)) w) := h4
    obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
    change c ≤ slope w 0
    by_contra hn
    have := top_mono a3 h3 (not_le.1 hn)
    linarith

theorem slope_cube : MemLp (slope · 0) 3 motion := by
  have h : MemLp (fun w => 2 * top w) 3 motion := top_cube.const_mul 2
  have h1 := (memLp_map_measure_iff (f := fun w => 2 * top w) (g := fun x : ℝ => x)
    aestronglyMeasurable_id (top_law.1.const_mul 2)).2 h
  rw [← slope_law] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id slope_meas).1 h1

/-- The slope error at 0. -/
theorem slope_sq : ∫ w, slope w 0^2 ∂motion = 4 * ∫ w, top w^2 ∂motion := by
  have h1 := integral_map slope_meas (f := fun x : ℝ => x^2) (by fun_prop)
  have h2 := integral_map (top_law.1.const_mul 2) (f := fun x : ℝ => x^2) (by fun_prop)
  rw [slope_law] at h1
  rw [← h1, h2, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by beta_reduce; ring)

/-- A tail bound gives a third moment. -/
theorem cube_of_tail {f g : Path → ℝ} (hf : AEMeasurable f motion) (hg : MemLp g 3 motion)
    (h : ∀ t, 0 < t → motion {w | t ≤ |f w|} ≤ 2 * motion {w | t ≤ |g w|}) : MemLp f 3 motion := by
  have af : AEMeasurable (fun w => |f w|) motion := continuous_abs.measurable.comp_aemeasurable hf
  have ag : AEMeasurable (fun w => |g w|) motion :=
    continuous_abs.measurable.comp_aemeasurable hg.aestronglyMeasurable.aemeasurable
  have h1 := lintegral_rpow_eq_lintegral_meas_le_mul motion (f := fun w => |f w|)
    (ae_of_all _ fun w => abs_nonneg _) af (p := 3) (by norm_num)
  have h2 := lintegral_rpow_eq_lintegral_meas_le_mul motion (f := fun w => |g w|)
    (ae_of_all _ fun w => abs_nonneg _) ag (p := 3) (by norm_num)
  have h3 : Integrable (fun w => |g w|^(3:ℝ)) motion := by
    have := hg.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have h4 : ∫⁻ w, ENNReal.ofReal (|f w|^(3:ℝ)) ∂motion ≤
      2 * ∫⁻ w, ENNReal.ofReal (|g w|^(3:ℝ)) ∂motion := by
    rw [h1, h2, mul_left_comm, ← lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
    have h6 : ∫⁻ t in Ioi (0:ℝ), motion {w | t ≤ |f w|} * ENNReal.ofReal (t^((3:ℝ)-1)) ≤
        ∫⁻ t in Ioi (0:ℝ), 2 * (motion {w | t ≤ |g w|} * ENNReal.ofReal (t^((3:ℝ)-1))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (h t ht) _
    exact mul_le_mul_right h6 _
  have h5 : Integrable (fun w => |f w|^(3:ℝ)) motion := by
    refine (lintegral_ofReal_ne_top_iff_integrable (af.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg _) _)).1 (h4.trans_lt ?_).ne
    exact ENNReal.mul_lt_top (by norm_num) h3.lintegral_lt_top
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
  simpa using h5

/-- **The ends of the bin of 0 have finite third moments.** -/
theorem ends_cube : MemLp (lft · 0) 3 motion ∧ MemLp (rgt · 0) 3 motion := by
  have hS (t : ℝ) : MeasurableSet {x : ℝ | t ≤ |2*x|} := measurableSet_le measurable_const (by fun_prop)
  have hsl (t : ℝ) : motion {w | t ≤ |slope w 0|} = motion {w | t ≤ |2*top w|} := by
    have m : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
    have h1 := Measure.map_apply_of_aemeasurable slope_meas m
    rw [slope_law, Measure.map_apply_of_aemeasurable (top_law.1.const_mul 2) m] at h1
    exact h1.symm
  have key {f : Path → ℝ} (hf : AEMeasurable f motion) (σ : ℝ) (h : ∀ t, 0 < t → ∀ᵐ w ∂motion,
      t ≤ |f w| → t ≤ |slope w 0| ∨ t ≤ |2*top (see (-(σ*t/2)) w)|) : MemLp f 3 motion := by
    refine cube_of_tail hf (top_cube.const_mul 2) fun t ht => ?_
    have h0 : motion {w | t ≤ |f w|} ≤
        motion ({w | t ≤ |slope w 0|} ∪ {w | t ≤ |2*top (see (-(σ*t/2)) w)|}) := by
      refine measure_mono_ae ?_
      filter_upwards [h t ht] with w hw using hw
    refine h0.trans ((measure_union_le _ _).trans ?_)
    rw [hsl, two_mul]
    exact add_le_add_right (seen (-(σ*t/2)) (hS t)).le _
  constructor
  · refine key lft_meas 1 fun t ht => ?_
    filter_upwards [motion_tame, zero_free, top_shift (1*t)] with w h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
    by_cases h5 : slope w 0 < 1*t
    · right
      have := top_mono a3 h3 h5
      rw [abs_of_neg a1] at h4
      exact le_abs.2 (.inr (by linarith))
    · left; exact le_abs.2 (.inl (by linarith))
  · refine key rgt_meas (-1) fun t ht => ?_
    filter_upwards [motion_tame, zero_free, top_shift (-1*t)] with w h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
    by_cases h5 : -1*t < slope w 0
    · right
      have := top_mono h3 a4 h5
      rw [abs_of_pos a2] at h4
      exact le_abs.2 (.inl (by linarith))
    · left; exact le_abs.2 (.inr (by linarith))

end OracleCount.StringShare
