module

public import SampleMenu.Pilot

/-! # The histogram computed from one sample

`MenuRule`: the spline chosen by cross-validation gives the menu, and the histogram is the best fit
to the same spline on this menu, all from one sample. The rule exists (`exists_menuRule`), and its
risk has the same limit as the best histogram for f on the menu (`menuRule_risk`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral ScoreWeight
variable {f : ℝ → ℝ} {η l : ℝ}

/-- The histogram B is computed from the sample. The index s of the spline minimizes the
cross-validation score. For large n the knots are among the ⌊l n^(1/3)⌋-quantiles of `mixOf` of this
spline, and no other histogram with knots there fits the spline better. Nothing here depends on the
density. -/
structure MenuRule (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (l η : ℝ)
    (B : ∀ n : ℕ, (Fin n → ℝ) → Bins) : Prop where
  index : ∀ n j, MeasurableSet {X | s n X = j}
  score : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X
  free : ∀ n X, FreePartition (B n X)
  fit : ∀ (n : ℕ) (X : Fin n → ℝ), 1 ≤ ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ → KnotFit (cvSpline n (s n) X) X
    (placed (mixOf (cvSpline n (s n) X) η) ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) 0 (B n X)
  loss : ∀ f : ℝ → ℝ, H1Density f → ∀ n, Measurable fun X => histLoss f X (B n X)

/-- The rule exists. The index s does not depend on l and η. -/
theorem exists_menuRule : ∃ s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1),
    ∀ l η : ℝ, 0 < η → η < 1 → ∃ B, MenuRule s l η B := by
  choose s hs hmin using fun n : ℕ => exists_cv_index (K := cand n)
    (fun j => (hatKernel_cont (2^(j:ℕ))).measurable) n
  refine ⟨s, fun l η h0 h1 => ?_⟩
  have key (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) ∧
      (1 ≤ ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ → ∀ X, KnotFit (cvSpline n (s n) X) X
        (placed (mixOf (cvSpline n (s n) X) η) ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) 0 (B X)) ∧
      ∀ f : ℝ → ℝ, H1Density f → Measurable fun X => histLoss f X (B X) := by
    have hf (f : ℝ → ℝ) (h : H1Density f) :
        Measurable (Function.uncurry fun (_ : Fin n → ℝ) x => ext f x) :=
      h.dens.cont.measurable.comp measurable_snd
    by_cases hG : 1 ≤ ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊
    · obtain ⟨B, h2, h3⟩ := menu_fit (cvMix_joint (hs n) η)
        (fun X => mixOf_placement (hatSum_ac _ _ 0 1) h1.le) h0 hG
        (hatSum_joint (J := 2^top n) fun i => cvSpline_coef (hs n) ((i:ℝ)/(2^top n:ℕ))).1
      refine ⟨B, fun X => (h2 X).1.free, fun _ => h2, fun f h => ?_⟩
      have := h3 _ (hf f h)
      simpa only [histLoss_ext] using this
    · obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Bins, FreePartition B₀ :=
        ⟨_, (unit_partition (G := 1) (by decide)).free⟩
      refine ⟨fun _ => B₀, fun _ => hB₀, fun h => absurd h hG, fun f h => ?_⟩
      simpa only [histLoss_ext] using measurable_histLoss (hf f h) B₀
  choose B h2 h3 h4 using key
  exact ⟨B, hs, hmin, h2, fun n X hn => h3 n hn X, fun f h n => h4 n f h⟩

theorem floor_size (hl : 0 < l) :
    Tendsto (fun n : ℕ => (⌊l * (n:ℝ)^(1/3:ℝ)⌋₊:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) :=
  (tendsto_nat_floor_mul_div_atTop hl.le).comp
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

/-- The loss of the fit to a pilot g against the least loss on the same menu. -/
theorem fit_loss (h : H1Density f) {n : ℕ} {X : Fin n → ℝ} {g : ℝ → ℝ} {S : Set ℝ} {B : Bins}
    (hg : MemLp g 2 unitVol) (hB : KnotFit g X S 0 B) {θ : ℝ} (hθ : 0 < θ) :
    histLoss f X B ≤ (1+θ) * knotLoss f X S + 8*(1+1/θ) * sqDist g f := by
  have hA := knotLoss_nonneg f X S
  have hD := sqDist_nonneg g f
  have h1 := hB.attain le_rfl (h1_memLp h) hg le_rfl
  rw [add_zero] at h1
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (histLoss_nonneg _ _ _)] at h2
  set x := √(knotLoss f X S)
  set y := √(2 * sqDist g f)
  have hx : x^2 = knotLoss f X S := Real.sq_sqrt hA
  have hy : y^2 = 2 * sqDist g f := Real.sq_sqrt (by positivity)
  have h3 : (1+θ)*x^2 + 4*(1+1/θ)*y^2 - (x + 2*y)^2 = (θ*x - 2*y)^2/θ := by field_simp; ring
  have h4 : 0 ≤ (θ*x - 2*y)^2/θ := by positivity
  rw [← hx]
  have h5 : 8*(1+1/θ) * sqDist g f = 4*(1+1/θ)*y^2 := by rw [hy]; ring
  linarith

/-- **The histogram computed from one sample is as good as the best one for f on its menu.** -/
theorem menuRule_risk (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hl : 0 < l) (h0 : 0 < η) (h1 : η < 1) (hB : MenuRule s l η B) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (placedConst f (deriv f) (fun x => (1-η) * scoreDens f x + η) l)) := by
  have hr := cvSpline_risk h hB.index hB.score
  obtain ⟨hAi, hA⟩ := sample_menu h hne hB.index hB.score hl h0 h1 (floor_size hl)
  set L := placedConst f (deriv f) (fun x => (1-η) * scoreDens f x + η) l
  let S (n : ℕ) (X : Fin n → ℝ) : Set ℝ :=
    placed (mixOf (cvSpline n (s n) X) η) ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊
  have hG : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ := by
    filter_upwards [(crit_atTop hl (floor_size hl)).eventually_gt_atTop 0] with n h
    exact_mod_cast h
  have hup {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ n in atTop, ∀ X, histLoss f X (B n X) ≤
      (1+θ) * knotLoss f X (S n X) + 8*(1+1/θ) * sqDist (cvSpline n (s n) X) f := by
    filter_upwards [hG] with n hn X
    exact fit_loss h ((hr.l2 n).memLp X) (hB.fit n X hn) hθ
  have hHi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
    filter_upwards [hup one_pos, hAi, hr.int] with n h2 h3 h4
    refine ((h3.const_mul (1+1)).add (h4.const_mul (8*(1+1/1)))).mono'
      (hB.loss f h n).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
    exact h2 X
  refine ⟨hHi, tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
  · filter_upwards [hA.eventually_const_lt hv, hAi, hHi, hG] with n h2 h3 h4 hn
    refine h2.trans_le (mul_le_mul_of_nonneg_left (integral_mono h3 h4 fun X => ?_)
      (by positivity))
    exact knotLoss_le f X (hB.fit n X hn).1
  · have hc : Tendsto (fun θ : ℝ => (1+θ)*L) (𝓝[>] 0) (𝓝 L) := by
      have h2 : Tendsto (fun θ : ℝ => (1+θ)*L) (𝓝 0) (𝓝 ((1+0)*L)) :=
        (tendsto_const_nhds.add tendsto_id).mul_const L
      rw [add_zero, one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨θ, h2, hθ⟩ := ((hc.eventually_lt_const hv).and self_mem_nhdsWithin).exists
    have hlim := (hA.const_mul (1+θ)).add (hr.lim.const_mul (8*(1+1/θ)))
    rw [mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually_lt_const h2, hup hθ, hAi, hr.int, hHi] with n h3 h4 h5 h6 h7
    refine lt_of_le_of_lt ?_ h3
    have h8 := integral_mono h7 ((h5.const_mul (1+θ)).add (h6.const_mul (8*(1+1/θ)))) h4
    have h9 := integral_add (h5.const_mul (1+θ)) (h6.const_mul (8*(1+1/θ)))
    simp only [Pi.add_apply] at h8
    rw [h9, integral_const_mul, integral_const_mul] at h8
    have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
    linarith

end OracleCount.SampleMenu
