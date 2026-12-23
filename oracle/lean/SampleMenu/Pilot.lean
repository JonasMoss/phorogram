module

public import SampleMenu.Weight

/-! # The placement of the cross-validated spline

The spline and its slope converge to f and f' in L¹ in probability (`slope_l1`), so the placement
computed from it converges to that of f, and the limit of the least loss follows from
`random_menu`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral ScoreWeight
variable {f : ℝ → ℝ} {η l : ℝ} {G : ℕ → ℕ}

/-- The slope of a spline in L². -/
theorem slope_l2 {J : ℕ} (hJ : 0 < J) (c : ℕ → ℝ) :
    IntervalIntegrable (fun x => deriv (hatSum J c) x ^ 2) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, deriv (hatSum J c) x ^ 2 ≤
      12 * (J:ℝ)^2 * ∫ x in (0:ℝ)..1, hatSum J c x ^ 2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hi : IntervalIntegrable (fun x => deriv (hatSum J c) x ^ 2) volume 0 1 := by
    obtain ⟨K, hK⟩ := hatSum_lipschitz J c
    refine (intervalIntegrable_const (c := (K:ℝ)^2)).mono_fun
      ((measurable_deriv _).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [norm_pow, NNReal.norm_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hK) 2
  refine ⟨hi, ?_⟩
  have h1 : ∫ x in (0:ℝ)..1, deriv (hatSum J c) x ^ 2 =
      (∑ i ∈ Finset.range J, ((J:ℝ) * (c (i+1) - c i)) ^ 2) / J := by
    rw [← sum_cells hJ hi, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [cell_congr (G := fun _ => ((J:ℝ) * (c (i+1) - c i)) ^ 2) fun x hx => by
      rw [(hatSum_hasDerivAt (Finset.mem_range.1 hi) c hx).deriv],
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, div_le_iff₀ hJ']
  refine (sum_slope_sq_le hJ c).trans (le_of_eq ?_)
  ring

theorem slope_l1 (h : H1Density f) {J : ℕ} (hJ : 0 < J) (c : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, |deriv (hatSum J c) x - deriv f x| ≤
      (∫ x in (0:ℝ)..1, |deriv (nodal J f) x - deriv f x|) +
        √(24 * ((J:ℝ)^2 * sqDist (hatSum J c) f) + 24 * ((J:ℝ)^2 * sqDist (nodal J f) f)) := by
  have i1 : IntervalIntegrable (fun x => |deriv (nodal J f) x - deriv f x|) volume 0 1 :=
    ((hatSum_ac J _ 0 1).intervalIntegrable_deriv.sub h.ac.intervalIntegrable_deriv).abs
  have i2 : IntervalIntegrable (fun x => |deriv (hatSum J (diffCoef J f c)) x|) volume 0 1 :=
    (hatSum_ac J _ 0 1).intervalIntegrable_deriv.abs
  have i3 : IntervalIntegrable (fun x => |deriv (hatSum J c) x - deriv f x|) volume 0 1 :=
    ((hatSum_ac J _ 0 1).intervalIntegrable_deriv.sub h.ac.intervalIntegrable_deriv).abs
  have h1 : ∫ x in (0:ℝ)..1, |deriv (hatSum J c) x - deriv f x| ≤
      ∫ x in (0:ℝ)..1, (|deriv (nodal J f) x - deriv f x| +
        |deriv (hatSum J (diffCoef J f c)) x|) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one i3 (i1.add i2) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [slope_split hJ f c, hatSum_deriv_ae hJ] with x h2 h3
    rwa [cellSlope, ← (h3 (diffCoef J f c)).deriv] at h2
  rw [intervalIntegral.integral_add i1 i2] at h1
  refine h1.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_))
  have h4 := slope_l2 hJ (diffCoef J f c)
  have h5 := sq_integral_unit_le i2 (by simpa only [sq_abs] using h4.1)
  simp only [sq_abs] at h5
  have h6 := diff_sq_le (by simpa using h.ac.continuousOn) J c
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 12 * (J:ℝ)^2)
  linarith [h4.2]

/-- For large n the placement of a spline with a small scaled risk is close to that of f. -/
theorem spline_near (h : H1Density f) (hJ : 0 < scoreJ f) (h0 : 0 ≤ η) (hη : η ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ c : ℕ → ℝ,
      (n:ℝ)^(2/3:ℝ) * sqDist (hatSum (2^top n) c) f ≤ κ →
        l1 (mixOf (hatSum (2^top n) c) η) (mixOf f η) ≤ δ := by
  let J := scoreJ f
  let S := ∫ x in (0:ℝ)..1, |deriv f x|
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  let ε : ℝ := min (J/2) (δ*J/2)
  have hε : 0 < ε := by simp only [ε, J]; positivity
  let τ : ℝ := min 1 (ε/(2*(S+2)))
  have hτ : 0 < τ := by simp only [τ]; positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτ2 : τ*(S+2) ≤ ε/2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/(2*(S+2)))) (by linarith : 0 ≤ S+2)
    refine this.trans (le_of_eq ?_)
    field_simp
  let θ : ℝ := min (1/2) (ε*τ^2/8)
  have hθ : 0 < θ := by simp only [θ]; positivity
  have hθ1 : θ ≤ 1/2 := min_le_left _ _
  have hθ2 : 4*θ/τ^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [min_le_right (1/2) (ε*τ^2/8)]
  have hT : Tendsto (fun n : ℕ => 2^top n) atTop atTop :=
    spline_size top_range
  have l1' := (slope_tendsto_L1 h).comp hT
  have l2' := (nodal_error h.ac h.sq).comp hT
  refine ⟨θ^2/48, by positivity, ?_⟩
  filter_upwards [l1'.eventually_le_const hθ,
    l2'.eventually_le_const (show 0 < θ^2/48 by positivity), eventually_ge_atTop 1]
    with n h1 h2 hn c hc
  simp only [Function.comp_apply] at h1 h2
  have hD := sqDist_nonneg (hatSum (2^top n) c) f
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT2 : (((2^top n:ℕ)):ℝ)^2 ≤ (n:ℝ)^(2/3:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) (top_le hn) 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hs1 : ∫ x in (0:ℝ)..1, |deriv (hatSum (2^top n) c) x - deriv f x| ≤ 2*θ := by
    refine (slope_l1 h (by positivity) c).trans ?_
    have k1 := (mul_le_mul_of_nonneg_right hT2 hD).trans hc
    have k2 : √(24 * ((((2^top n:ℕ)):ℝ)^2 * sqDist (hatSum (2^top n) c) f) +
        24 * ((((2^top n:ℕ)):ℝ)^2 * sqDist (nodal (2^top n) f) f)) ≤ θ :=
      Real.sqrt_le_iff.2 ⟨hθ.le, by linarith⟩
    linarith
  have hs2 : ∫ x in (0:ℝ)..1, |hatSum (2^top n) c x - f x| ≤ θ := by
    have i1 : ContinuousOn (fun x => |hatSum (2^top n) c x - f x|) (uIcc 0 1) :=
      ((hatSum_cont _ c).continuousOn.sub h.ac.continuousOn).abs
    have k1 := sq_integral_unit_le i1.intervalIntegrable (i1.pow 2).intervalIntegrable
    simp only [sq_abs] at k1
    refine le_of_sq_le_sq (k1.trans ?_) hθ.le
    have k2 := mul_le_mul_of_nonneg_right (Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/3)) hD
    change sqDist _ f ≤ _
    linarith [sq_nonneg θ]
  have hw := weight_near h (hatSum_ac (2^top n) c 0 1) hτ hτ1
  have hw2 : ∫ x in (0:ℝ)..1, |weight (hatSum (2^top n) c) x - weight f x| ≤ ε := by
    refine hw.trans ?_
    have k1 : ((∫ x in (0:ℝ)..1, |hatSum (2^top n) c x - f x|) +
        ∫ x in (0:ℝ)..1, |deriv (hatSum (2^top n) c) x - deriv f x|)/τ^2 ≤ 4*θ/τ^2 := by
      gcongr; linarith
    have k2 : τ*((∫ x in (0:ℝ)..1, |deriv (hatSum (2^top n) c) x - deriv f x|) +
        (∫ x in (0:ℝ)..1, |deriv f x|) + 1) ≤ τ*(S+2) :=
      mul_le_mul_of_nonneg_left (by simp only [S]; linarith) hτ.le
    linarith
  have hε1 : ε ≤ J/2 := min_le_left _ _
  have hε2 : ε ≤ δ*J/2 := min_le_right _ _
  have hJ' : 0 < J := hJ
  refine (mixOf_near h hJ (hatSum_ac _ c 0 1) h0 hη ?_).trans ?_
  · change _ < J; linarith
  · rw [div_le_iff₀ hJ]; change _ ≤ δ * J; linarith

/-! ### Joint measurability -/

theorem hatSum_joint {Ω : Type*} [MeasurableSpace Ω] {J : ℕ} {c : Ω → ℕ → ℝ}
    (hc : ∀ i, Measurable fun ω => c ω i) :
    Measurable (Function.uncurry fun ω => hatSum J (c ω)) ∧
      Measurable (Function.uncurry fun ω => deriv (hatSum J (c ω))) := by
  have h1 : Continuous (Function.uncurry fun c : ℕ → ℝ => hatSum J c) := by
    unfold hatSum Function.uncurry
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).mul ((hat_cont J i).comp continuous_snd)
  have h2 : Measurable fun p : Ω × ℝ => (c p.1, p.2) :=
    ((Measurable.of_eval hc).comp measurable_fst).prodMk measurable_snd
  exact ⟨h1.measurable.comp h2, (measurable_deriv_with_param h1).comp h2⟩

theorem mixOf_joint {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ → ℝ}
    (h1 : Measurable (Function.uncurry u))
    (h2 : Measurable (Function.uncurry fun ω => deriv (u ω))) (η : ℝ) :
    Measurable (Function.uncurry fun ω => mixOf (u ω) η) := by
  have h3 : Measurable (Function.uncurry fun ω => weight (u ω)) :=
    ((h1.max measurable_const).pow_const _).mul ((continuous_abs.measurable.comp h2).pow_const _)
  have h4 : Measurable fun ω => ∫ x in (0:ℝ)..1, weight (u ω) x := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact h3.stronglyMeasurable.integral_prod_right.measurable
  have h5 : Measurable fun p : Ω × ℝ => ∫ x in (0:ℝ)..1, weight (u p.1) x :=
    h4.comp measurable_fst
  have h6 : MeasurableSet {p : Ω × ℝ | ∫ x in (0:ℝ)..1, weight (u p.1) x = 0} :=
    h5 (measurableSet_singleton 0)
  exact Measurable.ite h6 measurable_const (((h3.div h5).const_mul _).add_const _)

theorem cvMix_joint {n : ℕ} {s : (Fin n → ℝ) → Fin (top n + 1)}
    (hs : ∀ j, MeasurableSet {X | s X = j}) (η : ℝ) :
    Measurable (Function.uncurry fun X => mixOf (cvSpline n s X) η) := by
  have h := hatSum_joint (J := 2^top n) (fun i => cvSpline_coef hs ((i:ℝ)/(2^top n:ℕ)))
  exact mixOf_joint h.1 h.2 η

/-! ### The limit -/

theorem sample_menu (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) (hl : 0 < l)
    (h0 : 0 < η) (h1 : η < 1)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    (∀ᶠ n in atTop, Integrable (fun X =>
      knotLoss f X (placed (mixOf (cvSpline n (s n) X) η) (G n))) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed (mixOf (cvSpline n (s n) X) η) (G n)) ∂sampleLaw f n) atTop
      (𝓝 (placedConst f (deriv f) (fun x => (1-η) * scoreDens f x + η) l)) := by
  have hJ := scoreJ_pos h hne
  have hr := cvSpline_risk h hs hmin
  have hP (n) (X : Fin n → ℝ) : Placement (mixOf (cvSpline n (s n) X) η) η :=
    mixOf_placement (hatSum_ac _ _ 0 1) h1.le
  have hG0 : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [(crit_atTop hl hG).eventually_gt_atTop 0] with n h
    exact_mod_cast h
  have hq : Tendsto (fun n => ∫ X, (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) X) f
      ∂iidLaw (densLaw (ext f)) n) atTop (𝓝 0) := by
    simp only [h.law_ext, integral_const_mul]
    exact hr.lim
  have H := random_menu (G := G) (R := fun n X => mixOf (cvSpline n (s n) X) η) h.dens
    (mixOf_placement (η := η) h.ac h1.le) h0 hl hG hP
    (hG0.mono fun n hn => (knotLoss_meas (cvMix_joint (hs n) η) (hP n) h0 hn
      h.dens.cont.measurable).aestronglyMeasurable)
    (q := fun n X => (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) X) f)
    (fun n X => mul_nonneg (by positivity) (sqDist_nonneg _ _))
    (by simp only [h.law_ext]; exact hr.int.mono fun n hn => hn.const_mul _) hq
    (fun δ hδ => by
      obtain ⟨κ, hκ, hn⟩ := spline_near h hJ h0.le h1.le hδ
      exact ⟨κ, hκ, hn.mono fun n k X => k _⟩)
  simp only [h.law_ext, knotLoss_ext, ext_placedConst] at H
  refine ⟨H.1, ?_⟩
  have e : placedConst f (deriv f) (mixOf f η) l =
      placedConst f (deriv f) (fun x => (1-η) * scoreDens f x + η) l := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [mixOf_eq h hJ hx]
  rw [← e]
  exact H.2

end OracleCount.SampleMenu
