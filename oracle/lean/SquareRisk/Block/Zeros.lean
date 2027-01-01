module

public import SquareRisk.Block.Mix

/-! # Blocks at zeros

`flat f θ k` is the closed set of the points of [0,1] where the integral of f⁴ over (x-s,x+s] is at
most θ³ s³ for all s ≤ 1/(k+1). If f² is flat at almost every zero of f, then the zeros outside of
this set have a small measure for large k (`flat_zeros`). Short bins that meet the set have a small
bias of f² (`flat_bias`). The other bins in the blocks that meet it have a small total length,
since the set is compact (`near_len`, `near_small`). -/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {θ l r x w η : ℝ} {k : ℕ}

/-- The points where f² is flat down from the scale 1/(k+1). -/
def flat (f : ℝ → ℝ) (θ : ℝ) (k : ℕ) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧
  ∀ s, 0 < s → s ≤ 1/((k:ℝ)+1) → ∫ y in (x-s)..(x+s), f y^4 ≤ θ^3 * s^3}

/-- The zeros of f outside of `flat f θ k`. -/
def rest (f : ℝ → ℝ) (θ : ℝ) (k : ℕ) : Set ℝ := {x | f x = 0} \ flat f θ k

namespace LDens
variable (h : LDens f)
include h

theorem flat_compact (θ : ℝ) (k : ℕ) : IsCompact (flat f θ k) := by
  have h4 (a b : ℝ) : IntervalIntegrable (fun x => f x^4) volume a b := h.four.intervalIntegrable
  have h1 : Continuous (prim fun x => f x^4) := intervalIntegral.continuous_primitive h4 0
  have e : flat f θ k = Icc (0:ℝ) 1 ∩ ⋂ s : ℝ, ⋂ (_ : 0 < s), ⋂ (_ : s ≤ 1/((k:ℝ)+1)),
      {x | prim (fun x => f x^4) (x+s) - prim (fun x => f x^4) (x-s) ≤ θ^3 * s^3} := by
    ext x
    simp only [flat, prim, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    simp only [intervalIntegral.integral_interval_sub_left (h4 _ _) (h4 _ _)]
  rw [e]
  refine isCompact_Icc.inter_right (isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
  fun_prop

theorem rest_meas (θ : ℝ) (k : ℕ) : MeasurableSet (rest f θ k) :=
  (h.meas (measurableSet_singleton 0)).diff (h.flat_compact θ k).measurableSet

/-- **Almost all zeros are in the flat set** for a large k. -/
theorem flat_zeros (hz : ∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ k, unitVol.real (rest f θ k) ≤ η := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have hm : Antitone (rest f θ) := fun i j hij x hx => ⟨hx.1, fun h1 => hx.2 ⟨h1.1,
    fun s hs hsj => h1.2 s hs (hsj.trans (by gcongr))⟩⟩
  have h1 := tendsto_measure_iInter_atTop (μ := unitVol)
    (fun k => (h.rest_meas θ k).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  have h2 : unitVol (⋂ k, rest f θ k) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hz, ae_Ioo] with x hx h01 hmem
    have hmem := mem_iInter.mp hmem
    have h3 := ((hx (hmem 0).1).eventually_lt_const (by positivity : 0 < θ^3)).and
      self_mem_nhdsWithin
    obtain ⟨ρ, hρ, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h3
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (mem_Ioi.mp hρ)
    refine (hmem k).2 ⟨Ioo_subset_Icc_self h01, fun s hs hsk => ?_⟩
    have h5 := (h4 ⟨hs, hsk.trans_lt hk⟩).1
    rw [div_lt_iff₀ (by positivity)] at h5
    refine le_of_eq_of_le ?_ h5.le
    refine intervalIntegral.integral_congr fun y _ => ?_
    have h0 : f x = 0 := (hmem 0).1
    simp only [sq, h0]; ring
  rw [h2] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)).exists
  exact ⟨k, ENNReal.toReal_le_of_le_ofReal hη.le hk.le⟩

/-- A short bin that meets the flat set has a small bias of f². -/
theorem flat_bias (hlr : l < r) (hx : x ∈ flat f θ k) (hlx : x ∈ Icc l r) (hθ : 0 < θ)
    (hw : r - l ≤ 1/((k:ℝ)+1)) : bias (sq f) l r ^ (1/3:ℝ) ≤ θ * (r-l) := by
  have hw0 := sub_pos.mpr hlr
  have h1 : bias (sq f) l r ≤ ∫ y in l..r, f y^4 := by
    have e : (fun y => sq f y ^ 2) = fun y => f y^4 := by funext y; simp only [sq]; ring
    have h4 : IntervalIntegrable (fun y => sq f y ^ 2) volume l r := by
      rw [e]; exact h.four.intervalIntegrable
    have h2 : IntervalIntegrable (sq f) volume l r := h.two.intervalIntegrable
    have h3 : prim (sq f) r - prim (sq f) l = ∫ y in l..r, sq f y :=
      intervalIntegral.integral_interval_sub_left h.two.intervalIntegrable
        h.two.intervalIntegrable
    rw [bias, (int_sub_sq h2 h4 _).2, ← h3, e]
    have h5 : 0 ≤ (prim (sq f) r - prim (sq f) l)^2/(r-l) := by positivity
    refine le_of_eq_of_le (b := (∫ y in l..r, f y^4) -
      (prim (sq f) r - prim (sq f) l)^2/(r-l)) ?_ (sub_le_self _ h5)
    field_simp; ring
  have h2 : bias (sq f) l r ≤ (θ * (r-l))^3 := by
    rw [mul_pow]
    refine h1.trans (le_trans ?_ (hx.2 _ hw0 hw))
    exact intervalIntegral.integral_mono_interval (by linarith [hlx.2]) hlr.le
      (by linarith [hlx.1]) (ae_of_all _ fun y => pow_nonneg (h.nonneg y) 4)
      h.four.intervalIntegrable
  refine (Real.rpow_le_rpow (bias_nonneg hlr.le) h2 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

end LDens

/-- The bins near a set that do not meet it. -/
theorem near_len {C : Set ℝ} (hC : IsCompact C) {S : Finset (ℝ × ℝ)} (hS : Family S)
    (h1 : ∀ I ∈ S, Disjoint (Icc I.1 I.2) C)
    (h2 : ∀ I ∈ S, ∃ a b, a ≤ I.1 ∧ I.2 ≤ b ∧ b - a ≤ w ∧ (Icc a b ∩ C).Nonempty) :
    len S ≤ volume.real (cthickening w C \ C) := by
  have h3 : ∑ I ∈ S, volume.real (Ioc I.1 I.2) = len S := Finset.sum_congr rfl fun I hI => by
    rw [Real.volume_real_Ioc_of_le (hS.sub I hI).2.1.le]
  rw [← h3, ← measureReal_biUnion_finset hS.disj fun _ _ => measurableSet_Ioc]
  have h4 : volume (cthickening w C) ≠ ⊤ := hC.isBounded.cthickening.measure_lt_top.ne
  refine measureReal_mono (iUnion₂_subset fun I hI x hx => ⟨?_, fun hxC => ?_⟩)
    (ne_top_of_le_ne_top h4 (measure_mono sdiff_subset))
  · obtain ⟨a, b, ha, hb, hab, y, hy, hyC⟩ := h2 I hI
    refine mem_cthickening_of_dist_le x y w C hyC ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · exact disjoint_left.mp (h1 I hI) (Ioc_subset_Icc_self hx) hxC

/-- A small neighbourhood of a compact set adds little length. -/
theorem near_small {C : Set ℝ} (hC : IsCompact C) (hη : 0 < η) :
    ∀ᶠ w : ℝ in 𝓝 0, volume.real (cthickening w C \ C) ≤ η := by
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hC
  have h0 : volume C ≠ ⊤ := hC.measure_lt_top.ne
  have h2 := (ENNReal.tendsto_toReal h0).comp h1
  filter_upwards [h2.eventually_lt_const (lt_add_of_pos_right _ hη)] with w hw
  rw [measureReal_sdiff (self_subset_cthickening C) hC.measurableSet
    hC.isBounded.cthickening.measure_lt_top.ne]
  simp only [Function.comp] at hw
  simp only [measureReal_def]; linarith

end OracleCount.SquareRisk.Block
