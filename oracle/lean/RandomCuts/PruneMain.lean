import RandomCuts.PruneLimit

/-! # The best pruning of a grown tree is strictly worse than the best partition

For every number M of random candidates the mean cost per unit of length converges, and the limit is
strictly larger than the constant of the best partition. See oracle/entries/fitted-trees.md, section
4, and Theorems 2 and 3 of oracle/notes/grow-and-prune.md. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open SharpRisk BrownianC
variable {m M : ℕ} {l : ℝ}

theorem pruneCost_eq (hl : 0 < l) : pruneCost (m+1) l = ((pruneRule m).total l).toReal := ((pruneRule m).mean_ok hl).1

theorem pruneCost_le (hl : 0 < l) : pruneCost (m+1) l ≤ l^3/12+1 := by
  rw [pruneCost_eq hl]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((pruneRule m).mean_ok hl).2

/-- The renewal equation, up to an error that tends to zero. -/
theorem prune_renew (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ l, 1 ≤ l →
    |pruneCost (m+1) l - 2 * ∫ y in Ioo 0 1, pruneCost (m+1) (y*l) * midDens m y| ≤ D*l^(-(1/32):ℝ) := by
  obtain ⟨D, h0, hD⟩ := prune_error m
  exact ⟨D, h0, fun l hl => (pruneRule m).mean_step (by linarith) (by positivity) (hD l hl)⟩

theorem prune_converges (m : ℕ) : ∃ C, 0 ≤ C ∧ Tendsto (fun l => pruneCost (m+1) l / l) atTop (𝓝 C) := by
  obtain ⟨D, h0, hD⟩ := prune_renew m
  obtain ⟨C, hC, h⟩ := ratio_limit (mid_shape m) (F := fun l => ((pruneRule m).total l).toReal)
    (pruneRule m).total_meas.ennreal_toReal (fun _ _ => ENNReal.toReal_nonneg)
    (fun X => ⟨X^3/12+1, fun l hl hX => by rw [← pruneCost_eq hl]; exact (pruneCost_le hl).trans (by gcongr)⟩) (D := D) fun l hl => by
      have l0 : (0:ℝ) < l := by linarith
      have h1 := hD l hl
      have e : ∫ y in Ioo 0 1, pruneCost (m+1) (y*l) * midDens m y =
          ∫ y in Ioo 0 1, ((pruneRule m).total (y*l)).toReal * midDens m y :=
        setIntegral_congr_fun measurableSet_Ioo fun y hy => by
          rw [pruneCost_eq (mul_pos hy.1 l0)]
      rw [e, pruneCost_eq l0] at h1
      refine h1.trans ?_
      have : l^(-(1/32):ℝ) ≤ l^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      gcongr
  refine ⟨C, hC, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [pruneCost_eq hl]

theorem best_le_prune (hl : 0 < l) : bestMean l ≤ pruneCost (m+1) l := by
  have good : ∀ᵐ p : Path × Tree (Fin (m+1) → ℝ) ∂wiener.prod (cutLaw (m+1)), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have fm : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => pruned p.1 p.2 0 l :=
    pruned_meas measurable_fst measurable_snd measurable_const measurable_const
  have i2 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => pruned p.1 p.2 0 l) (wiener.prod (cutLaw (m+1))) := by
    refine ⟨fm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (good.mono fun p hp => pruned_nonneg hp hl),
      lintegral_prod_symm _ fm.ennreal_ofReal.aemeasurable]
    exact (pruneRule m).total_lt hl
  have e := integral_fun_fst (μ := wiener) (ν := cutLaw (m+1)) (fun W : Path => pinOpt l W)
  rw [probReal_univ, one_smul] at e
  rw [bestMean, ← e, pruneCost]
  exact integral_mono_ae ((pinOpt_int l).comp_fst _) i2 (good.mono fun p hp => opt_le_pruned hp hl)

/-- A constant excess in every bin adds up to an excess proportional to the length. -/
theorem prune_excess (m : ℕ) : ∃ γ : ℝ, 0 < γ ∧ ∀ l, 2 ≤ l → sharpC*l + γ*l ≤ pruneCost (m+1) l := by
  obtain ⟨q, hq, hex⟩ := best_excess
  obtain ⟨D, hD0, hD⟩ := prune_renew m
  have v0 {l : ℝ} (hl : 0 < l) : 0 ≤ pruneCost (m+1) l - sharpC*l := by
    linarith [sharpC_le_best hl, best_le_prune (m := m) hl]
  have vq {l : ℝ} (hl : 2 ≤ l) : q ≤ pruneCost (m+1) l - sharpC*l := by
    linarith [hex l (by linarith), best_le_prune (m := m) (l := l) (by linarith)]
  -- beyond R all errors are small
  have hlim : Tendsto (fun l : ℝ => D*l^(-(1/32):ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/32 by norm_num)).const_mul D
    rwa [mul_zero] at this
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually_le_const (show 0 < q/16 by positivity))
  set R := max R₁ (144*(m+1))
  have hR : 144*((m:ℝ)+1) ≤ R := le_max_right _ _
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have R1 : 1 ≤ R := by linarith
  set γ₀ := q/(2*R)
  have hγ₀ : 0 < γ₀ := by positivity
  have hγq : γ₀ ≤ q := div_le_self hq.le (by linarith)
  have hγR : γ₀*R = q/2 := by simp only [γ₀]; field_simp
  refine ⟨γ₀, hγ₀, fun X hX => ?_⟩
  have X0 : 0 < X := by linarith
  let P (γ : ℝ) : Prop := ∀ l, 2 ≤ l → l ≤ X → γ*l + q/4 ≤ pruneCost (m+1) l - sharpC*l
  have kd := (midDens_cont m).measurable
  have step {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ γ₀) (hP : P γ) : P (min γ₀ (γ+q/(8*X))) := by
    intro l h1 h2
    have l0 : 0 < l := by linarith
    rcases le_total l R with h3 | h3
    · have : min γ₀ (γ+q/(8*X))*l ≤ γ₀*R := mul_le_mul (min_le_left _ _) h3 l0.le hγ₀.le
      linarith [vq h1]
    set b := 2*γ + q/4
    have hb : 0 ≤ b := by positivity
    have hb2 : b ≤ 9/4*q := by simp only [b]; linarith
    set J : Set ℝ := Iio (2/l)
    -- the lower bound inside the integral
    have low : ∀ y ∈ Ioo (0:ℝ) 1, ((sharpC+γ)*l)*(y*midDens m y) + q/4*midDens m y - b*J.indicator (midDens m) y ≤
        pruneCost (m+1) (y*l) * midDens m y := by
      intro y hy
      have hk := (midDens_nonneg (m := m) hy).le
      have hyl := mul_pos hy.1 l0
      by_cases h4 : y < 2/l
      · rw [indicator_of_mem (show y ∈ J from h4)]
        have h5 : y*l < 2 := (lt_div_iff₀ l0).mp h4
        have h6 : (sharpC+γ)*l*y + q/4 - b ≤ pruneCost (m+1) (y*l) := by
          have := v0 hyl
          simp only [b]; nlinarith
        have := mul_le_mul_of_nonneg_right h6 hk
        linarith
      · rw [indicator_of_notMem (show y ∉ J from h4), mul_zero, sub_zero]
        have h5 : 2 ≤ y*l := (div_le_iff₀ l0).mp (not_lt.mp h4)
        have h6 := hP (y*l) h5 ((mul_le_of_le_one_left l0.le hy.2.le).trans h2)
        have h7 : (sharpC+γ)*l*y + q/4 ≤ pruneCost (m+1) (y*l) := by linarith
        have := mul_le_mul_of_nonneg_right h7 hk
        linarith
    have i1 : IntegrableOn (fun y => y*midDens m y) (Ioo 0 1) :=
      (continuous_id.mul (midDens_cont m)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have i2 := midDens_int m
    have i3 : IntegrableOn (J.indicator (midDens m)) (Ioo 0 1) := i2.indicator measurableSet_Iio
    have i4 : IntegrableOn (fun y => pruneCost (m+1) (y*l) * midDens m y) (Ioo 0 1) := by
      have ma : AEStronglyMeasurable (fun y => pruneCost (m+1) (y*l) * midDens m y) (volume.restrict (Ioo 0 1)) := by
        have : Measurable fun y : ℝ => ((pruneRule m).total (y*l)).toReal * midDens m y := by
          have := (pruneRule m).total_meas; fun_prop
        refine this.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_))
        change _ * _ = _ * _
        rw [pruneCost_eq (mul_pos hy.1 l0)]
      refine (i2.const_mul (l^3/12+1)).mono' ma ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_))
      have hyl := mul_pos hy.1 l0
      have hk := (midDens_nonneg (m := m) hy).le
      have h5 : 0 ≤ pruneCost (m+1) (y*l) := by rw [pruneCost_eq hyl]; exact ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg h5 hk)]
      have h6 : (y*l)^3 ≤ l^3 := pow_le_pow_left₀ hyl.le (mul_le_of_le_one_left l0.le hy.2.le) 3
      exact mul_le_mul_of_nonneg_right ((pruneCost_le hyl).trans (by linarith)) hk
    have j1 : IntegrableOn (fun y => ((sharpC+γ)*l)*(y*midDens m y) + q/4*midDens m y) (Ioo 0 1) :=
      (i1.const_mul _).add (i2.const_mul _)
    have j2 : IntegrableOn (fun y => ((sharpC+γ)*l)*(y*midDens m y) + q/4*midDens m y - b*J.indicator (midDens m) y) (Ioo 0 1) :=
      j1.sub (i3.const_mul _)
    have hI := setIntegral_mono_on j2 i4 measurableSet_Ioo low
    have half : ∫ y in Ioo 0 1, y*midDens m y = 1/2 := by
      have h := (mid_shape m).one
      simp only [mul_assoc] at h
      rw [integral_const_mul] at h; linarith
    have small : ∫ y in Ioo 0 1, J.indicator (midDens m) y ≤ (m+1)*(2/l) := by
      have h4 : ∫ y in Ioo 0 1, J.indicator (midDens m) y ≤ ∫ y in Ioo 0 1, J.indicator (fun _ => (m:ℝ)+1) y := by
        refine setIntegral_mono_on i3 ((integrableOn_const (by simp)).indicator measurableSet_Iio) measurableSet_Ioo fun y hy => ?_
        by_cases h5 : y ∈ J
        · rw [indicator_of_mem h5, indicator_of_mem h5]; exact midDens_le hy
        · rw [indicator_of_notMem h5, indicator_of_notMem h5]
      refine h4.trans ?_
      rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
      gcongr
      have h5 : Ioo (0:ℝ) 1 ∩ J ⊆ Ioo 0 (2/l) := fun y hy => ⟨hy.1.1, hy.2⟩
      refine (measureReal_mono h5).trans_eq ?_
      rw [Real.volume_real_Ioo_of_le (by positivity)]; ring
    rw [integral_sub j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, half, midDens_one] at hI
    have hr := (abs_le.mp (hD l (by linarith))).1
    have e1 := hR₁ l ((le_max_left _ _).trans h3)
    have e2 : b*((m+1)*(2/l)) ≤ q/32 := by
      have h4 : (m+1)*(2/l) ≤ 1/72 := by
        rw [mul_div_assoc', div_le_iff₀ l0]; linarith
      have : b*((m+1)*(2/l)) ≤ 9/4*q*(1/72) := by gcongr
      linarith
    have e3 := mul_le_mul_of_nonneg_left small hb
    have e4 : min γ₀ (γ+q/(8*X))*l ≤ γ*l + q/8 := by
      have h4 : q/(8*X)*l ≤ q/8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h5 : min γ₀ (γ+q/(8*X))*l ≤ (γ+q/(8*X))*l := by gcongr; exact min_le_right _ _
      linarith
    linarith
  have it (k : ℕ) : P (min γ₀ (k*(q/(8*X)))) := by
    induction k with
    | zero =>
      intro l h1 _
      have : min γ₀ (((0:ℕ):ℝ)*(q/(8*X))) = 0 := by rw [Nat.cast_zero, zero_mul]; exact min_eq_right hγ₀.le
      rw [this]; linarith [vq h1]
    | succ k ih =>
      have h1 := step (le_min hγ₀.le (by positivity)) (min_le_left _ _) ih
      have e : min γ₀ (min γ₀ (k*(q/(8*X))) + q/(8*X)) = min γ₀ (((k+1:ℕ):ℝ)*(q/(8*X))) := by
        have p : 0 < q/(8*X) := by positivity
        push_cast
        rcases le_total γ₀ (k*(q/(8*X))) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [min_eq_right h]; congr 1; ring
      rwa [e] at h1
  obtain ⟨k, hk⟩ := exists_nat_ge (γ₀/(q/(8*X)))
  have h := it k X hX le_rfl
  rw [min_eq_left ((div_le_iff₀ (by positivity)).mp hk)] at h
  linarith

/-- **CART with random candidates and the best pruning is strictly worse than the best partition.**
In the Brownian model with slope one, every bin gets M independent uniform candidate cuts and is cut
at the one with the largest gain in the data. The tree is grown without end, and then pruned so that
the true cost is least. The mean cost on [0,l], divided by l, converges as l → ∞, and the limit is
strictly larger than the constant of the best partition. -/
theorem prune_constant (hM : 1 ≤ M) :
    ∃ C, sharpC < C ∧ Tendsto (fun l => pruneCost M l / l) atTop (𝓝 C) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  obtain ⟨C, _, h⟩ := prune_converges m
  obtain ⟨γ, hγ, hex⟩ := prune_excess m
  refine ⟨C, lt_of_lt_of_le (lt_add_of_pos_right _ hγ) (ge_of_tendsto h ?_), h⟩
  filter_upwards [eventually_ge_atTop 2] with l hl
  rw [le_div_iff₀ (by linarith)]
  linarith [hex l hl]

end OracleCount.RandomCuts
