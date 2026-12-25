module

public import Information.Threshold
public import SharpRisk.BlockLimit

@[expose] public section

/-! From a pointwise bound on expected clipped bin losses to a uniform lower
bound over all deterministic partitions. The cutoff and the onset of the
pointwise estimate may depend on the point. No uniform regularity or lower
bound on lengths of the selected bins is required. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

/-- Mean clipped loss per unit length of a single bin. -/
def binMean (f : ℝ → ℝ) (n : ℕ) (M l r : ℝ) : ℝ :=
  (∫ X, min (widthScale n ^ 2 * binLossOf f X l r) (M * (r-l)) ∂sampleLaw f n) / (r-l)

/-- Local lower bound at a.e. point, uniform over the one bin containing it. -/
def CellFloor (f g : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
      g x - ε ≤ binMean f n M l r

variable {f g : ℝ → ℝ} {n : ℕ} {M N l r : ℝ} {B : Bins}

theorem clipped_bin_integrable (hf : H1Density f) (n : ℕ)
    (hM : 0 ≤ M) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    Integrable (fun X => min (widthScale n ^ 2 * binLossOf f X l r) (M * (r-l)))
      (sampleLaw f n) := by
  have := sampleLaw_prob hf n
  have he (X : Fin n → ℝ) : binLossOf f X l r = binLossOf (ext f) X l r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlr.le]
    intro x hx
    dsimp only
    rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]
  refine Integrable.of_bound ?_ (M * (r-l)) ?_
  · apply Measurable.aestronglyMeasurable
    simp_rw [he, binLossOf_bias hf.dens.cont _ hlr, massErr]
    exact (measurable_const.mul (measurable_const.add
      (((measurable_sampleMass n _ _).sub measurable_const).pow_const (2:ℕ) |>.div_const _))).min
      measurable_const
  · refine ae_of_all _ fun X => ?_
    rw [Real.norm_of_nonneg (le_min (mul_nonneg (sq_nonneg _) (binLossOf_nonneg hlr.le))
      (mul_nonneg hM (sub_nonneg.mpr hlr.le)))]
    exact min_le_right _ _

theorem binMean_nonneg (f : ℝ → ℝ) (n : ℕ) (hM : 0 ≤ M) (hlr : l ≤ r) :
    0 ≤ binMean f n M l r := by
  have hw := sub_nonneg.mpr hlr
  exact div_nonneg (integral_nonneg fun X => le_min
    (mul_nonneg (sq_nonneg _) (binLossOf_nonneg hlr)) (mul_nonneg hM hw)) hw

theorem binMean_mono (hf : H1Density f) (n : ℕ) (hM : 0 ≤ M) (hMN : M ≤ N)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    binMean f n M l r ≤ binMean f n N l r := by
  have hw := sub_nonneg.mpr hlr.le
  refine div_le_div_of_nonneg_right (integral_mono
    (clipped_bin_integrable hf n hM hl hlr hr)
    (clipped_bin_integrable hf n (hM.trans hMN) hl hlr hr) ?_) hw
  exact fun _ => min_le_min le_rfl (mul_le_mul_of_nonneg_right hMN hw)

private def fieldCost (c : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (M : ℝ) (B : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => c n M e.1 e.2) x

variable {c : ℕ → ℝ → ℝ → ℝ → ℝ}

private theorem fieldCost_eq (c : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (M : ℝ)
    (hb : PartitionOn (fun _ => True) B) (e : ℝ × ℝ) (he : e ∈ B) :
    EqOn (fieldCost c n M B) (fun _ => c n M e.1 e.2) (Ico e.1 e.2) := by
  intro x hx
  rw [fieldCost, Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  intro a ha hne
  exact indicator_of_notMem (fun h => disjoint_left.mp (hb.disjoint ha he hne) h hx) _

private theorem fieldCost_int (c : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (M : ℝ)
    (hb : PartitionOn (fun _ => True) B) :
    IntegrableOn (fieldCost c n M B) (Ico 0 1) := by
  rw [← hb.union_eq, integrableOn_finset_iUnion]
  intro e he
  rw [integrableOn_congr_fun (fieldCost_eq c n M hb e he) measurableSet_Ico]
  exact integrableOn_const

private theorem fieldCost_mean (c : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (M : ℝ)
    (hb : PartitionOn (fun _ => True) B) :
    (∫ x in Ico (0:ℝ) 1, fieldCost c n M B x) = ∑ e ∈ B, (e.2-e.1) * c n M e.1 e.2 := by
  have hi := fieldCost_int c n M hb
  rw [← hb.union_eq, integrableOn_finset_iUnion] at hi
  rw [← hb.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hb.disjoint hi]
  apply Finset.sum_congr rfl
  intro e he
  have hw := (hb.proper e he).2.1
  rw [setIntegral_congr_fun measurableSet_Ico (fieldCost_eq c n M hb e he),
    setIntegral_const, Real.volume_real_Ico_of_le hw.le, smul_eq_mul]

/-- A pointwise lower bound for any nonnegative cost per unit length, monotone in the cutoff,
gives a lower bound that is uniform over all deterministic partitions. -/
theorem floor_of_cells (hg : IntervalIntegrable g volume 0 1)
    (hgn : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), 0 ≤ g x)
    (h0 : ∀ n M l r, 0 ≤ M → l ≤ r → 0 ≤ c n M l r)
    (hmono : ∀ n M N l r, 0 ≤ M → M ≤ N → 0 ≤ l → l < r → r ≤ 1 → c n M l r ≤ c n N l r)
    (hc : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
        g x - ε ≤ c n M l r) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ B : Bins, PartitionOn (fun _ => True) B →
      (∫ x in (0:ℝ)..1, g x) - ε ≤ ∑ e ∈ B, (e.2-e.1) * c n M e.1 e.2 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    ← integrableOn_congr_set_ae Ico_ae_eq_Ioc] at hg
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  by_contra h
  have bad (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ ∃ B : Bins, PartitionOn (fun _ => True) B ∧
      (∑ e ∈ B, (e.2-e.1) * c n (k+1) e.1 e.2) < (∫ x in Ico (0:ℝ) 1, g x) - ε := by
    by_contra! hh
    exact h ⟨k+1, by positivity, eventually_atTop.mpr ⟨k,hh⟩⟩
  choose n hn B hB hbad using bad
  let U (k : ℕ) := fieldCost c (n k) (k+1) (B k)
  have ui (k : ℕ) : IntegrableOn (U k) (Ico 0 1) := fieldCost_int c _ _ (hB k)
  have un (k : ℕ) : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), 0 ≤ U k x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    obtain ⟨e, he, hxe⟩ := (hB k).covers x hx
    unfold U
    rw [fieldCost_eq c _ _ (hB k) e he hxe]
    exact h0 _ _ _ _ (by positivity) ((hB k).proper e he).2.1.le
  let F (k : ℕ) (x : ℝ) := min (g x) (U k x)
  have lim : Tendsto (fun k => ∫ x in Ico (0:ℝ) 1, F k x) atTop
      (𝓝 (∫ x in Ico (0:ℝ) 1, g x)) := by
    refine tendsto_integral_of_dominated_convergence (F := F) g ?_ hg ?_ ?_
    · intro k
      exact (hg.aemeasurable.min (ui k).aemeasurable).aestronglyMeasurable
    · intro k
      filter_upwards [hgn, un k] with x hx hu
      exact (Real.norm_of_nonneg (le_min hx hu)).trans_le (min_le_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ico, hc] with x hx hcx
      apply tendsto_order.mpr
      constructor
      · intro a ha
        obtain ⟨M,hM,hcell⟩ := hcx ((g x - a)/2) (by linarith)
        have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
        have ht' : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        filter_upwards [ht.eventually hcell, ht'.eventually (eventually_ge_atTop M)] with k hk hmk
        obtain ⟨e,he,hxe⟩ := (hB k).covers x hx
        obtain ⟨hl,hlr,hr⟩ := (hB k).proper e he
        apply lt_min ha
        unfold U
        rw [fieldCost_eq c _ _ (hB k) e he hxe]
        refine lt_of_lt_of_le ?_ (hmono _ _ _ _ _ hM.le (by linarith : M ≤ (k:ℝ)+1) hl hlr hr)
        exact lt_of_lt_of_le (by linarith) (hk _ _ hl hxe.1 hxe.2 hr)
      · intro a ha
        exact Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left _ _) ha
  obtain ⟨k,hk⟩ := (lim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  have hle : (∫ x in Ico (0:ℝ) 1, F k x) ≤ ∫ x in Ico (0:ℝ) 1, U k x := by
    refine integral_mono_of_nonneg ?_ (ui k) (ae_of_all _ fun _ => min_le_right _ _)
    filter_upwards [hgn, un k] with x hx hu
    exact le_min hx hu
  unfold U at hle
  rw [fieldCost_mean c _ _ (hB k)] at hle
  exact (not_lt.mpr hle) ((hbad k).trans hk)

/-- A single shrinking-point estimate suffices, despite the common cutoff
and common onset required in the deterministic partition bound. -/
theorem fixedFloor_of_cells (hf : H1Density f) (hg : IntervalIntegrable g volume 0 1)
    (hgn : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), 0 ≤ g x) (hc : CellFloor f g) :
    FixedFloor f (∫ x in (0:ℝ)..1, g x) := by
  intro ε hε
  obtain ⟨M,hM,h⟩ := floor_of_cells (c := binMean f) hg hgn
    (fun n _ _ _ hM hlr => binMean_nonneg f n hM hlr)
    (fun n _ _ _ _ hM hMN hl hlr hr => binMean_mono hf n hM hMN hl hlr hr) hc ε hε
  refine ⟨M,hM,h.mono fun n hn B hb => (hn B hb).trans_eq ?_⟩
  unfold score
  rw [integral_finsetSum B (fun e he => clipped_bin_integrable hf n hM.le
    (hb.proper e he).1 (hb.proper e he).2.1 (hb.proper e he).2.2)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binMean, mul_div_cancel₀ _ (sub_pos.mpr (hb.proper e he).2.1).ne']

/-- The representative used by the cell estimates has derivative equal to
the original Sobolev derivative in the interior, almost everywhere. -/
theorem ext_ae_deriv (hf : H1Density f) :
    ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), HasDerivAt (ext f) (deriv f x) x := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  filter_upwards [ae_hasDeriv hf.dens, ae_restrict_mem measurableSet_Ioc] with x hx h
  simpa only [indicator_of_mem h] using hx.2.1

-- The integrability estimate from SharpRisk.mesh_ge, factored out here.
private theorem riskDensity_int_dens (hD : Dens f g) :
    IntervalIntegrable (fun x => (f x * |g x|)^(2/3:ℝ)) volume 0 1 := by
  have hg : AEMeasurable g (volume.restrict (uIoc (0:ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; exact (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hsq : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hD.cont.pow 2).intervalIntegrable _ _
  refine ((intervalIntegrable_const (c := (1:ℝ))).add (hsq.add (hD.sq 0 1))).mono_fun
    ((hD.cont.measurable.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
      hg)).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
  have h2 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
    rcases le_total (f x * |g x|) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]

theorem riskDensity_integrable (hf : H1Density f) :
    IntervalIntegrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (riskDensity_int_dens hf.dens).1.congr_fun ?_ measurableSet_Ioc
  intro x hx
  simp only [ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

end OracleCount.Information
