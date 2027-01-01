module

public import TameRisk.Fixed.Upper
public import TameRisk.Fixed.Lower

/-! # The best bins fixed before the data

The lower bound integrates `bin_low` over x, by dominated convergence: no blocks and no randomness are
needed. The upper bound is `square_costs`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block
namespace Fixed

variable {f : ℝ → ℝ} {n : ℕ} {B : Bins} {ε : ℝ}

/-- The variance of the mass of a bin. -/
theorem mass_var_eq (h : LDens f) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ X, massErr f X l r ^ 2 ∂GeneralPilot.sampleLaw f n =
      (prim f r - prim f l) * (1 - (prim f r - prim f l)) / n := by
  have hu := h.unif n
  have h1 := SharpRisk.mass_var_eq uniDens hn (h.prim_mem ⟨hl, hlr.trans hr⟩).1 (h.mono hlr)
    (h.prim_mem ⟨hl.trans hlr, hr⟩).2
  simp only [prim_uni] at h1
  rw [← h1, ← hu.map_eq, integral_map hu.measurable.aemeasurable
    ((measurable_massErr_left _ n _ _).pow_const 2).aestronglyMeasurable]
  exact integral_congr_ae ((h.ae_massErr n).mono fun X hX => by simp only [hX l r])

/-- **The mean loss of a fixed partition** is the sum of the mean losses of its bins. -/
theorem mean_loss (h : LDens f) (hB : FreePartition B) (hn : 0 < n) :
    ∫ X, histLoss f X B ∂GeneralPilot.sampleLaw f n = ∑ I ∈ B, meanBin f n I.1 I.2 := by
  have := h.prob
  have hi : ∀ I ∈ B, Integrable (fun X : Fin n → ℝ => massErr f X I.1 I.2 ^ 2 / (I.2 - I.1))
      (GeneralPilot.sampleLaw f n) := fun I hI => by
    obtain ⟨a, b, c⟩ := hB.proper I hI
    exact (h.mass_var hn a b.le c).1.div_const _
  simp only [h.histLoss_eq hB, lossOf]
  have e (X : Fin n → ℝ) : ∑ I ∈ B, binLossOf f X I.1 I.2 =
      ∑ I ∈ B, (bias f I.1 I.2 + massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) :=
    Finset.sum_congr rfl fun I hI => h.binLoss X (hB.proper I hI).2.1
  simp only [e]
  have hi' : ∀ I ∈ B, Integrable (fun X : Fin n → ℝ => bias f I.1 I.2 +
      massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) (GeneralPilot.sampleLaw f n) :=
    fun I hI => (integrable_const _).add (hi I hI)
  rw [integral_finsetSum _ hi']
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨a, b, c⟩ := hB.proper I hI
  rw [integral_add (integrable_const _) (hi I hI), integral_const, probReal_univ, one_smul,
    integral_div, mass_var_eq h hn a b.le c, meanBin]

theorem fixedLoss_le (hB : FreePartition B) :
    fixedLoss f n ≤ ∫ X, histLoss f X B ∂GeneralPilot.sampleLaw f n :=
  ciInf_le (f := fun B : {B : Bins // FreePartition B} =>
      ∫ X, histLoss f X B.val ∂GeneralPilot.sampleLaw f n)
    ⟨0, by rintro _ ⟨B, rfl⟩; exact integral_nonneg fun X => histLoss_nonneg f X _⟩ ⟨B, hB⟩

/-- The mean loss per unit length, as a function of the point. -/
def spread (f : ℝ → ℝ) (n : ℕ) (B : Bins) (x : ℝ) : ℝ :=
  ∑ I ∈ B, (Ico I.1 I.2).indicator (fun _ => (n:ℝ)^(2/3:ℝ) * (meanBin f n I.1 I.2 / (I.2-I.1))) x

theorem spread_int (B : Bins) : Integrable (spread f n B) unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  exact integrable_finsetSum _ fun I _ => (integrable_const _).indicator measurableSet_Ico

theorem spread_integral (hB : FreePartition B) :
    ∫ x, spread f n B x ∂unitVol = (n:ℝ)^(2/3:ℝ) * ∑ I ∈ B, meanBin f n I.1 I.2 := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  unfold spread
  rw [integral_finsetSum _ fun I _ => (integrable_const _).indicator measurableSet_Ico,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨a, b, c⟩ := hB.proper I hI
  have h1 : unitVol.real (Ico I.1 I.2) = I.2 - I.1 := by
    rw [unitVol, measureReal_restrict_apply measurableSet_Ico]
    have : (Ico I.1 I.2 ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ico I.1 I.2 := by
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
      exact ⟨fun h => h.1, fun h =>
        ⟨h, (a.trans h.1).lt_of_ne hx.symm, h.2.le.trans c⟩⟩
    rw [measureReal_congr this, Real.volume_real_Ico_of_le b.le]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, h1, smul_eq_mul]
  have := (sub_pos.mpr b).ne'
  field_simp

/-- **The lower bound** for any choice of partitions. -/
theorem lower (h : LDens f) (hd : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x))
    (hi : Integrable (roughRate f) unitVol) {B : ℕ → Bins} (hB : ∀ n, FreePartition (B n))
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      fixedLimit f - ε ≤ (n:ℝ)^(2/3:ℝ) * ∑ I ∈ B n, meanBin f n I.1 I.2 := by
  let g (x : ℝ) : ℝ := fixedC * roughRate f x
  have hg (x : ℝ) : 0 ≤ g x := mul_nonneg fixedC_nonneg
    (Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _)
  have hgi : Integrable g unitVol := hi.const_mul _
  have hlim : ∫ x, g x ∂unitVol = fixedLimit f := by
    rw [integral_const_mul, fixedLimit, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hval (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ∃ I ∈ B n, x ∈ Ico I.1 I.2 ∧
      spread f n (B n) x = (n:ℝ)^(2/3:ℝ) * (meanBin f n I.1 I.2 / (I.2-I.1)) := by
    obtain ⟨I, hI, hxI⟩ := (hB n).covers x ⟨hx.1.le, hx.2⟩
    refine ⟨I, hI, hxI, ?_⟩
    rw [spread, Finset.sum_eq_single_of_mem I hI fun J hJ hJI => ?_, indicator_of_mem hxI]
    exact indicator_of_notMem
      (fun hxJ => disjoint_left.mp ((hB n).disjoint hJ hI hJI) hxJ hxI) _
  have h1 : Tendsto (fun n => ∫ x, min (spread f n (B n) x) (g x) ∂unitVol) atTop
      (𝓝 (fixedLimit f)) := by
    rw [← hlim]
    refine tendsto_integral_of_dominated_convergence g
      (fun n => ((spread_int (B n)).inf hgi).aestronglyMeasurable) hgi (fun n => ?_) ?_
    · filter_upwards [ae_Ioo] with x hx
      obtain ⟨I, hI, hxI, e⟩ := hval n hx
      obtain ⟨a, b, c⟩ := (hB n).proper I hI
      have h2 := meanBin_nonneg h (n := n) a b.le c
      have h3 : 0 < I.2 - I.1 := sub_pos.mpr b
      rw [Real.norm_of_nonneg (le_min (by rw [e]; positivity) (hg x))]
      exact min_le_right _ _
    · filter_upwards [ae_Ioo, hd] with x hx hd
      refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha =>
        Eventually.of_forall fun n => (min_le_right _ _).trans_lt ha⟩
      rcases (h.nonneg x).eq_or_lt with h0 | h0
      · have e0 : g x = 0 := by
          simp only [g, roughRate, ← h0, zero_mul]
          rw [Real.zero_rpow (by norm_num), mul_zero]
        refine Eventually.of_forall fun n => ha.trans_le (le_min ?_ le_rfl)
        obtain ⟨I, hI, hxI, e⟩ := hval n hx
        obtain ⟨a, b, c⟩ := (hB n).proper I hI
        have h2 := meanBin_nonneg h (n := n) a b.le c
        have h3 : 0 < I.2 - I.1 := sub_pos.mpr b
        rw [e, e0]; positivity
      · filter_upwards [bin_low h (hd h0) (half_pos (sub_pos.mpr ha))] with n h2
        obtain ⟨I, hI, hxI, e⟩ := hval n hx
        obtain ⟨a, b, c⟩ := (hB n).proper I hI
        refine lt_min ?_ ha
        have h3 := h2 _ _ a hxI.1 hxI.2 c
        rw [e]
        simp only [g, roughRate] at ha h3 ⊢
        linarith
  filter_upwards [h1.eventually_const_le (sub_lt_self _ hε)] with n h2
  rw [← spread_integral (hB n)]
  exact h2.trans (integral_mono ((spread_int (B n)).inf hgi) (spread_int (B n))
    fun x => min_le_left _ _)

/-- The limit for a density that is set to 0 outside of (0,1]. -/
theorem fixed_limit (h : LDens f) (hA : NoGather (sq f))
    (hd : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x))
    (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol)
    (hi : Integrable (roughRate f) unitVol) (hz : ∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop (𝓝 (fixedLimit f)) := by
  have hne : Nonempty {B : Bins // FreePartition B} :=
    ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  have key (n : ℕ) : ∃ B : {B : Bins // FreePartition B},
      ∫ X, histLoss f X B.val ∂GeneralPilot.sampleLaw f n < fixedLoss f n + 1/((n:ℝ)+1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose B hB using key
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(2/3:ℝ) * (1/n) := by gcongr; linarith
      _ = _ := by
        rw [Function.comp, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn']; norm_num
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hδ := half_pos (sub_pos.mpr ha)
    filter_upwards [lower h hd hi (fun n => (B n).2) hδ, hr.eventually_lt_const hδ,
      eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h3 := mul_lt_mul_of_pos_left (hB n) (by positivity : 0 < (n:ℝ)^(2/3:ℝ))
    rw [mean_loss h (B n).2 hn, mul_add] at h3
    linarith
  · have hδ := half_pos (sub_pos.mpr ha)
    filter_upwards [square_costs h hA hd hs hi hz hδ, eventually_gt_atTop 0] with n ⟨C, c1, c2⟩ hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hC : FreePartition C := ⟨c1.proper, c1.knots, c1.sep, c1.covers⟩
    refine (scaled_le hn (le_trans ?_ c2)).trans_lt (by linarith)
    refine (mul_le_mul_of_nonneg_left (fixedLoss_le hC) hn'.le).trans ?_
    rw [mean_loss h hC hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨a, b, c⟩ := hC.proper I hI
    have h1 := mass_mem h a b.le c
    have h2 := sub_pos.mpr b
    have h3 : (prim f I.2 - prim f I.1) * (1 - (prim f I.2 - prim f I.1)) ≤
        prim f I.2 - prim f I.1 := by nlinarith [h1.1]
    rw [meanBin, cost, mul_add, Block.height]
    refine add_le_add le_rfl ?_
    calc _ ≤ (n:ℝ) * ((prim f I.2 - prim f I.1)/n/(I.2-I.1)) := by gcongr
      _ = _ := by field_simp

theorem fixedLoss_cut (f : ℝ → ℝ) (n : ℕ) : fixedLoss (cut f) n = fixedLoss f n := by
  simp only [fixedLoss, GeneralPilot.sampleLaw, cut_law, histLoss_congr_ae cut_ae]

end Fixed

/-- **The best bins fixed before the data.** If f⁴ is integrable and f² has condition (A), then n^(2/3) times
the least mean loss of a fixed partition tends to (3/4)^(2/3) ∫ (f |slope|)^(2/3). -/
theorem squareFixed : SquareFixed := by
  intro f hf hA
  obtain ⟨hS, hz⟩ := squareSlope f hf hA
  have e1 : RoughRisk.slope (cut f) =ᵐ[unitVol] RoughRisk.slope f :=
    ae_Ioo.mono fun x hx => cut_slope hx
  have e2 : roughRate (cut f) =ᵐ[unitVol] roughRate f := by
    filter_upwards [e1, cut_ae (f := f)] with x h1 h2
    simp only [roughRate, h1, h2]
  have e3 : ∫ x in (0:ℝ)..1, roughRate (cut f) x = ∫ x in (0:ℝ)..1, roughRate f x := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae e2
  have e4 : SquareRisk.sq (cut f) = cut (SquareRisk.sq f) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [SquareRisk.sq, cut, hx]
  have hA' : NoGather (SquareRisk.sq (cut f)) := fun δ hδ => by
    obtain ⟨η, h1, h2⟩ := hA δ hδ
    refine ⟨η, h1, fun S hS hl => le_of_eq_of_le ?_ (h2 S hS hl)⟩
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨a, b, c⟩ := hS.sub I hI
    rw [e4, cut_bias a b.le c]
  have hd' : ∀ᵐ x ∂unitVol, 0 < cut f x → SlopeAt (cut f) x (RoughRisk.slope (cut f) x) := by
    filter_upwards [ae_Ioo, hS.at_pos] with x hx h1 h2
    rw [cut_slope hx, cut_slopeAt hx]
    exact h1 (by rwa [cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  have hz' : ∀ᵐ x ∂unitVol, cut f x = 0 → SlopeAt (SquareRisk.sq (cut f)) x 0 := by
    filter_upwards [ae_Ioo, hz] with x hx h1 h2
    rw [e4, cut_slopeAt hx]
    exact h1 (by rwa [cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  have h1 := Fixed.fixed_limit hf.cut hA' hd' (hS.meas.congr e1.symm) (hS.int.congr e2.symm) hz'
  simpa only [Fixed.fixedLoss_cut, Fixed.fixedLimit, e3] using h1

/-- An example with a pole: f(x) = (4/5) x^(-1/5) on (0,1]. -/
theorem Fixed.pole_fixed : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss Facts.pole n) atTop
    (𝓝 (fixedC * ∫ x in (0:ℝ)..1, roughRate Facts.pole x)) :=
  squareFixed _ Facts.pole_dens (Facts.pole_rough.graded (by norm_num)).noGather

end OracleCount.TameRisk
