module

public import PseudoRegular.RunDens
import Mathlib.Tactic

/-! The integrated price of regular runs and its budget dual.
The regular histogram ceiling bounds the price uniformly at every density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t l x : ℝ}

/-- The slope of the extended density. -/
abbrev runSlope (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv f)

theorem runG_unit (f : ℝ → ℝ) (t : ℝ) :
    runG f t = ∫ x, runD (ext f) (runSlope f) t x ∂unitVol := by
  rw [← runG_ext, run_unit_integral]

/-! ### One point x -/

theorem runD_mono (hD : Dens f g) (x : ℝ) : MonotoneOn (fun t => runD f g t x) (Ici 0) := by
  intro s hs t ht h
  have hb := hD.nonneg x
  refine mul_le_mul_of_nonneg_left (priceU_mono (div_nonneg hs hb) (div_nonneg ht hb)
    (div_le_div_of_nonneg_right h hb)) (Real.rpow_nonneg (mul_nonneg hb (abs_nonneg _)) _)

theorem runD_concave (hD : Dens f g) (x : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun t => runD f g t x) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq h => ?_⟩
  have hb := hD.nonneg x
  have hw : 0 ≤ (f x * |g x|)^(2/3:ℝ) := Real.rpow_nonneg (mul_nonneg hb (abs_nonneg _)) _
  have h1 := priceU_concave.2 (div_nonneg hs hb : (0:ℝ) ≤ s / f x)
    (div_nonneg ht hb : (0:ℝ) ≤ t / f x) hp hq h
  have h2 := mul_le_mul_of_nonneg_left h1 hw
  simp only [smul_eq_mul] at h2 ⊢
  rw [show p * (s / f x) + q * (t / f x) = (p*s + q*t) / f x by ring] at h2
  simp only [runD]
  linarith

theorem runD_cont (hD : Dens f g) (x : ℝ) : ContinuousOn (fun t => runD f g t x) (Ici 0) :=
  continuousOn_const.mul (priceU_cont.comp (continuousOn_id.div_const _)
    fun _ ht => div_nonneg ht (hD.nonneg x))

/-! ### The integral -/

theorem runG_nonneg (h : H1Density f) (ht : 0 ≤ t) : 0 ≤ runG f t := by
  rw [runG_unit]; exact integral_nonneg (runD_nonneg h.dens ht)

theorem runG_mono (h : H1Density f) : MonotoneOn (runG f) (Ici 0) := by
  intro s hs t ht hst
  rw [runG_unit, runG_unit]
  exact integral_mono (runD_integrable h.dens hs) (runD_integrable h.dens ht)
    fun x => runD_mono h.dens x hs ht hst

theorem runG_concave (h : H1Density f) : ConcaveOn ℝ (Ici 0) (runG f) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq hpq => ?_⟩
  have hi := runD_integrable h.dens (t := s) hs
  have hj := runD_integrable h.dens (t := t) ht
  have h0 : (0:ℝ) ≤ p*s + q*t := add_nonneg (mul_nonneg hp hs) (mul_nonneg hq ht)
  simp only [runG_unit, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul p) (hj.const_mul q)]
  exact integral_mono ((hi.const_mul p).add (hj.const_mul q)) (runD_integrable h.dens h0)
    fun x => (runD_concave h.dens x).2 hs ht hp hq hpq

theorem runG_cont (h : H1Density f) : ContinuousOn (runG f) (Ici 0) := by
  intro s hs
  simp only [funext (runG_unit f)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => runSlope f x ^ 2 / 12 + ext f x + (s+1)) ?_ ?_ (run_major h.dens _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (runD_integrable h.dens ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one s))]
      with t ht hts
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (runD_nonneg h.dens ht x)]
    have h1 := runD_le h.dens ht x
    have h2 : t < s+1 := hts
    linarith
  · exact ae_of_all _ fun x => runD_cont h.dens x s hs

theorem runG_free (f : ℝ → ℝ) : runG f 0 =
    SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  simp only [runG, zero_div, priceU_zero]
  rw [intervalIntegral.integral_mul_const, mul_comm]

/-- The cost at x is integrable on [0,1]. -/
theorem run_integrable (h : H1Density f) (ht : 0 ≤ t) : IntervalIntegrable
    (fun x => (f x * |deriv f x|)^(2/3:ℝ) * priceU (t / f x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.congr_fun (runD_integrable h.dens ht) (fun x hx => ?_) measurableSet_Ioc
  simp only [runD, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]


theorem runG_le (h : H1Density f) (ht : 0 ≤ t) : runG f t ≤ limitingC f := by
  rw [← localCost_eq h]
  refine intervalIntegral.integral_mono_on zero_le_one (run_integrable h ht)
    (int_localCost h) fun x hx => ?_
  have hp := h.nonneg x hx
  unfold localCost energy
  rw [regional_at _ hp,mul_comm regularK]
  exact mul_le_mul_of_nonneg_left (priceU_le_regularK (div_nonneg ht hp))
    (Real.rpow_nonneg (mul_nonneg hp (abs_nonneg _)) _)

/-! ### The maximizer -/

/-- G*(t) - l t has a maximum on [0,∞). -/
theorem runG_max (h : H1Density f) (hl : 0 < l) : ∃ t₀, 0 ≤ t₀ ∧ ∀ t, 0 ≤ t →
    runG f t - l*t ≤ runG f t₀ - l*t₀ := by
  let C := limitingC f
  have h0 := runG_nonneg h le_rfl
  have hC : 0 ≤ C := h0.trans (runG_le h le_rfl)
  have h1 (t : ℝ) (ht : 0 ≤ t) : runG f t - l*t ≤ C - l/2*t := by
    unfold C
    linarith [runG_le h ht,mul_nonneg hl.le ht]
  have hR : 0 ≤ 2*C/l := by positivity
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (((runG_cont h).sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self :
      ContinuousOn (fun t => runG f t - l*t) (Icc 0 (2*C/l)))
  refine ⟨t₀, ht₀.1, fun t ht => ?_⟩
  rcases le_total t (2*C/l) with h2 | h2
  · exact hm ⟨ht, h2⟩
  · have h3 : runG f 0 - l*0 ≤ runG f t₀ - l*t₀ := hm ⟨le_rfl, hR⟩
    have h4 : C ≤ l/2*t := by
      rw [div_le_iff₀ hl] at h2; linarith
    linarith [h1 t ht]

theorem capG_bdd (h : H1Density f) (hl : 0 < l) :
    BddAbove (range fun t : {t : ℝ // 0 ≤ t} => runG f t - l*t) := by
  obtain ⟨t₀, -, hm⟩ := runG_max h hl
  exact ⟨_, forall_mem_range.2 fun t => hm t.1 t.2⟩

theorem capG_ge (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    runG f t - l*t ≤ capG f l := le_ciSup (capG_bdd h hl) ⟨t, ht⟩

local instance : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩

theorem capG_eq {t₀ : ℝ} (h0 : 0 ≤ t₀)
    (hm : ∀ t, 0 ≤ t → runG f t - l*t ≤ runG f t₀ - l*t₀) :
    capG f l = runG f t₀ - l*t₀ :=
  le_antisymm (ciSup_le fun t => hm t.1 t.2)
    (le_ciSup (f := fun t : {t : ℝ // 0 ≤ t} => runG f t - l*t)
      ⟨_, forall_mem_range.2 fun t => hm t.1 t.2⟩ ⟨t₀, h0⟩)

/-- G is at least G*(0), the constant of the oracle without a limit for the bins. -/
theorem capG_ge_zero (h : H1Density f) (hl : 0 < l) : runG f 0 ≤ capG f l := by
  simpa using capG_ge h hl le_rfl

theorem capG_anti (h : H1Density f) : AntitoneOn (capG f) (Ioi 0) := by
  intro a ha b _ hab
  refine ciSup_le fun t => le_trans ?_ (capG_ge h ha t.2)
  linarith [mul_le_mul_of_nonneg_right hab t.2]

theorem capG_convex (h : H1Density f) : ConvexOn ℝ (Ioi 0) (capG f) := by
  refine ⟨convex_Ioi 0, fun a ha b hb p q hp hq hpq => ciSup_le fun t => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (capG_ge h ha t.2) hp
  have h2 := mul_le_mul_of_nonneg_left (capG_ge h hb t.2) hq
  simp only [smul_eq_mul]
  have h3 : runG f t - (p*a + q*b)*t = p*(runG f t - a*t) + q*(runG f t - b*t) := by
    linear_combination (-runG f t) * hpq
  linarith

theorem capG_cont (h : H1Density f) : ContinuousOn (capG f) (Ioi 0) :=
  (capG_convex h).continuousOn isOpen_Ioi

/-- The gain of the price t is an integral over x. -/
theorem runG_gain (h : H1Density f) (ht : 0 ≤ t) : runG f t - runG f 0 =
    ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) * (priceU (t / f x) - SharpRisk.sharpC) := by
  rw [runG, runG, ← intervalIntegral.integral_sub (run_integrable h ht)
    (run_integrable h le_rfl)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [zero_div, priceU_zero, mul_sub]

theorem capG_gain_ge (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    runG f t - runG f 0 - l*t ≤ capG f l -
      SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [← runG_free]
  linarith [capG_ge h hl ht]

theorem capG_gain_le {M : ℝ} (hM : ∀ t, 0 ≤ t → runG f t - runG f 0 - l*t ≤ M) :
    capG f l - SharpRisk.sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤ M := by
  rw [← runG_free, sub_le_iff_le_add]
  exact ciSup_le fun t => by linarith [hM t.1 t.2]

/-- The common boundary value for diverging prices and vanishing positive budgets. -/
def runTop (f : ℝ → ℝ) := ⨆ t : {t : ℝ // 0 ≤ t}, runG f t

theorem runTop_le (h : H1Density f) : runTop f ≤ limitingC f :=
  ciSup_le fun t => runG_le h t.2

theorem runG_le_top (h : H1Density f) (ht : 0 ≤ t) : runG f t ≤ runTop f :=
  le_ciSup (f := fun u : {t : ℝ // 0 ≤ t} => runG f u)
    ⟨_,forall_mem_range.mpr fun u => runG_le h u.2⟩ ⟨t,ht⟩

theorem capG_le_top (h : H1Density f) (hl : 0 < l) : capG f l ≤ runTop f :=
  ciSup_le fun t => (sub_le_self _ (mul_nonneg hl.le t.2)).trans (runG_le_top h t.2)

private theorem near_top {y : ℝ} (hy : y < runTop f) : ∃ t, 0 ≤ t ∧ y < runG f t := by
  by_contra! h
  exact hy.not_ge (ciSup_le fun t => h t t.2)

theorem runG_tendsto_atTop (h : H1Density f) :
    Tendsto (runG f) atTop (𝓝 (runTop f)) := by
  refine tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨t,ht,hyt⟩ := near_top hy
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hyt.trans_le (runG_mono h ht (ht.trans hu) hu)
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact (runG_le_top h hu).trans_lt hy

theorem capG_tendsto_zero (h : H1Density f) :
    Tendsto (capG f) (𝓝[>] 0) (𝓝 (runTop f)) := by
  refine tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨t,ht,hyt⟩ := near_top hy
    have hl : Tendsto (fun l : ℝ => runG f t - l*t) (𝓝[>] 0) (𝓝 (runG f t)) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := runG f t)).sub
        (hi.mul_const t)
    filter_upwards [self_mem_nhdsWithin,hl.eventually_const_lt hyt] with l hl' hy'
    exact hy'.trans_le (capG_ge h hl' ht)
  · filter_upwards [self_mem_nhdsWithin] with l hl
    exact (capG_le_top h hl).trans_lt hy

theorem capG_tendsto_atTop (h : H1Density f) :
    Tendsto (capG f) atTop (𝓝 (runG f 0)) := by
  refine tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with l hl
    exact hy.trans_le (capG_ge_zero h hl)
  · have hc : Tendsto (runG f) (𝓝[>] 0) (𝓝 (runG f 0)) :=
      (runG_cont h 0 le_rfl).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hd⟩ := (hpos.and (hc.eventually_lt_const hy)).exists
    change 0 < δ at hδ
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (limitingC f/δ)] with l hl hu
    obtain ⟨t,ht,hmax⟩ := runG_max h hl
    rw [capG_eq ht hmax]
    rcases le_total t δ with h1|h1
    · exact ((sub_le_self _ (mul_nonneg hl.le ht)).trans (runG_mono h ht hδ.le h1)).trans_lt hd
    · linarith [runG_le h ht,runG_nonneg h le_rfl,(div_lt_iff₀ hδ).mp hu,
        mul_le_mul_of_nonneg_left h1 hl.le]

end OracleCount.PseudoRegular
