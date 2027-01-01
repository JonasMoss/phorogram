import RuleFails.Build
import RoughRisk.Final

/-! # No rule at the border

`rule_fails`: for every sequence of estimators there is one density with condition (A) at which n^(2/3) times the mean loss
is not bounded. Its slope is 0 almost everywhere. So the best bins after the data have a mean loss of smaller order than
n^(-2/3). -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.RuleFails
open LocalMinimax RoughRisk LogNeeded JumpRisk

variable {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

/-- Near almost every point f and f - g have the same slope, if g is a step function. -/
theorem slope_steps {u : ℝ → ℝ} (hu : Steps u) (c : ℝ) : ∀ᵐ x : ℝ, RoughRisk.slope (fun y => f y - u y + c) x = RoughRisk.slope f x := by
  filter_upwards [hu] with x hx
  have e : SlopeAt (fun y => f y - u y + c) x = SlopeAt f x := funext fun d => propext <| tendsto_congr' <| by
    obtain ⟨r₀, hr, h⟩ := Metric.eventually_nhds_iff.mp hx
    filter_upwards [Ioo_mem_nhdsGT hr] with r hr'
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith [hr'.1])] at hy
    have h1 : u y = u x := h (by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_lt hr'.2)
    simp only [h1]; ring
  have aux : ∀ P Q : ℝ → Prop, P = Q → (open Classical in if h : ∃ d, P d then h.choose else (0:ℝ)) =
      open Classical in if h : ∃ d, Q d then h.choose else (0:ℝ) := by rintro _ _ rfl; rfl
  exact aux _ _ e

/-- **The slope is 0 almost everywhere**, as f is a limit of step functions in the sense of the sums of b(I)^(2/3). -/
theorem slope_zero (hf : Measurable f) (f1 : ∀ x, |f x - 1| ≤ 1/2) (mf : ∫ x, f x ∂unif = 1) (hA : NoGather f)
    (hS : ∀ m, Stage m (g m)) (hd : ∀ m F, Family F → rough (fun x => f x - g m x) F ≤ 3*(1/4)^m) :
    ∀ᵐ x ∂GeneralPilot.unitVol, RoughRisk.slope f x = 0 ∧ SlopeAt f x 0 := by
  have b {u : ℝ → ℝ} (hu : Measurable u) (u1 : ∀ x, |u x - 1| ≤ 1) (mu : ∫ x, u x ∂unif = 1) : BDens u 2 :=
    ⟨hu, fun x => by linarith [(abs_le.mp (u1 x)).1], fun x => by linarith [(abs_le.mp (u1 x)).2], by
      rw [intervalIntegral.integral_of_le zero_le_one]; exact mu⟩
  have fB : Bdd f := ⟨hf, 2, fun x => by
    have := abs_le.mp (f1 x)
    rw [abs_le]; constructor <;> linarith⟩
  have bi {u : ℝ → ℝ} (hu : Bdd u) : Integrable u unif :=
    let ⟨_, hC⟩ := hu.2
    (integrable_const _).mono' hu.1.aestronglyMeasurable (ae_of_all _ hC)
  have hs := slopeExists f 2 (b hf (fun x => (f1 x).trans (by norm_num)) mf) hA
  have key (m : ℕ) : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal ((RoughRisk.slope f x ^ 2 / 12) ^ (1/3:ℝ)) ≤ ENNReal.ofReal (3*(1/4)^m) := by
    have hB := (hS m).bdd
    have hsub := fB.sub hB
    have b1 : BDens (fun x => f x - g m x + 1) 2 := b (hsub.1.add_const 1) (fun x => by
        have a1 := abs_sub_le (f x) 1 (g m x)
        have a2 := (hS m).near x
        have a3 := f1 x
        have a4 : (0:ℝ) < (1/8)^m := by positivity
        rw [abs_sub_comm] at a2
        rw [add_sub_cancel_right]; linarith) (by
      rw [integral_add (bi hsub) (integrable_const _), integral_sub (bi fB) (bi hB), mf, (hS m).mass]; simp)
    have h := slope_bound b1 le_rfl zero_lt_one le_rfl fun F hF _ => (rough_shift hsub hF 1).trans (hd m F hF)
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [ae_restrict_of_ae (slope_steps (f := f) (hS m).steps 1)] with x hx
    rw [hx]
  have lim : Tendsto (fun m : ℕ => ENNReal.ofReal (3*(1/4:ℝ)^m)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).const_mul 3
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have h0 := le_antisymm (ge_of_tendsto lim (Eventually.of_forall key)) bot_le
  rw [restrict_Ioo_eq_restrict_Ioc] at h0
  have hme : AEMeasurable (RoughRisk.slope f) GeneralPilot.unitVol := hs.2.1.aemeasurable
  have h1 := (lintegral_eq_zero_iff' ((((hme.pow_const 2).div_const 12).pow_const (1/3:ℝ)).ennreal_ofReal)).mp h0
  filter_upwards [h1, hs.1] with x hx hx'
  have h2 : RoughRisk.slope f x = 0 := by
    have h3 : (RoughRisk.slope f x ^ 2 / 12) ^ (1/3:ℝ) ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    have h4 : 0 ≤ RoughRisk.slope f x ^ 2 / 12 := by positivity
    have h5 := (Real.rpow_eq_zero h4 (by norm_num)).mp (le_antisymm h3 (Real.rpow_nonneg h4 _))
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  exact ⟨h2, h2 ▸ hx'⟩

/-- **No rule at the border.** -/
theorem rule_fails {est : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hm : ∀ n, Measurable (uncurry (est n))) :
    ∃ f, Measurable f ∧ (∀ x, 1/2 ≤ f x ∧ f x ≤ 3/2) ∧ ∫ x in (0:ℝ)..1, f x = 1 ∧ NoGather f ∧
      NoGather (fun x => f x ^ 2) ∧ (∀ᵐ x ∂GeneralPilot.unitVol, SlopeAt f x 0) ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) f) atTop = ⊤ ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, GeneralPilot.oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨f, g, fm, f1, mf, hS, hd, hr⟩ := exists_hard (fun n => clip_meas (hm n)) fun n => clip_mem (est n)
  have f2 (x) : 1/2 ≤ f x ∧ f x ≤ 3/2 := by
    have := abs_le.mp (f1 x)
    constructor <;> linarith
  have f3 (x) : 0 ≤ f x ∧ f x ≤ 2 := ⟨by linarith [(f2 x).1], by linarith [(f2 x).2]⟩
  have fB : Bdd f := ⟨fm, 2, fun x => by rw [abs_of_nonneg (f3 x).1]; exact (f3 x).2⟩
  have mf' : ∫ x in (0:ℝ)..1, f x = 1 := by rw [intervalIntegral.integral_of_le zero_le_one]; exact mf
  have p4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).const_mul 3
  rw [mul_zero] at p4
  have hA : NoGather f := noGather_lim fB fun ε hε => by
    obtain ⟨m, h⟩ := (p4.eventually_lt_const hε).exists
    exact ⟨g m, (hS m).bdd, (hS m).gather, fun F hF => (hd m F hF).trans h.le⟩
  have hs := slope_zero fm f1 mf hA hS hd
  refine ⟨f, fm, f2, mf', hA, noGather_sq fB f3 hA, hs.mono fun x h => h.2, ?_, ?_⟩
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N => ?_)
    obtain ⟨k, hk⟩ := exists_nat_ge (max (r:ℝ) N)
    obtain ⟨n, n1, -, h⟩ := hr k
    refine ⟨n, le_trans (by exact_mod_cast (le_max_right _ _).trans hk) n1, ?_⟩
    calc (r:ℝ≥0∞) = ENNReal.ofReal r := by simp
      _ ≤ ENNReal.ofReal k := ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hk)
      _ ≤ _ := h.trans (mul_le_mul_right (clip_risk (est n) f3) _)
  · have h := bestBins (f := f) (M := 2) ⟨fm, fun x => (f3 x).1, fun x => (f3 x).2, mf'⟩ hA
    have e : roughLimit f = 0 := by
      have : ∫ x in (0:ℝ)..1, roughRate f x = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hs] with x hx
        rw [roughRate, hx.1]; simp
      rw [roughLimit, this, mul_zero]
    rwa [e] at h

end OracleCount.RuleFails
