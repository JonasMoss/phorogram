module

public import SharpCount.ThinTree
public import SharpCount.Regions
public import SharpCount.RegionLoss
public import Mathlib.Topology.MetricSpace.Thickening

/-! # A fixed neighbourhood of a thin region

For large n every root cell that meets the complement of K lies in one closed set W. The set W has
little more of {f > 0} than the complement of K. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g h : ℝ → ℝ} {K W : Set ℝ} {T : ℝ}

/-- The boundary of a cover consists of ends. -/
theorem cover_frontier (s : Finset (ℝ × ℝ)) : volume (frontier (cover s)) = 0 := by
  classical
  refine measure_mono_null (t := ↑(s.image Prod.fst ∪ s.image Prod.snd)) (fun x hx => ?_)
    ((Finset.finite_toSet _).measure_zero _)
  rw [(cover_closed s).frontier_eq] at hx
  obtain ⟨p, hp, h1⟩ := mem_cover.mp hx.1
  by_contra h2
  have h3 : x ≠ p.1 := fun h => h2 (by
    rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have h4 : x ≠ p.2 := fun h => h2 (by
    rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  refine hx.2 (mem_interior.mpr ⟨Ioo p.1 p.2, fun y hy => mem_cover.mpr
    ⟨p, hp, Ioo_subset_Icc_self hy⟩, isOpen_Ioo, h1.1.lt_of_ne h3.symm, h1.2.lt_of_ne h4⟩)

/-- The points whose time is close to a time outside K. -/
def nearSet (f : ℝ → ℝ) (K : Set ℝ) (δ : ℝ) : Set ℝ :=
  Icc 0 1 ∩ prim f ⁻¹' Metric.cthickening δ (prim f '' closure (Kᶜ ∩ Ioo 0 1))

theorem nearSet_closed (hD : Dens f g) (K : Set ℝ) (δ : ℝ) : IsClosed (nearSet f K δ) :=
  isClosed_Icc.inter (Metric.isClosed_cthickening.preimage (prim_cont hD.cont))

theorem nearSet_near {δ : ℝ} (h : 1/T ≤ δ) : Near f T Kᶜ (nearSet f K δ) :=
  fun x hx y hy hxy => ⟨Ioc_subset_Icc_self hy, Metric.mem_cthickening_of_dist_le _ (prim f x) _ _
    (mem_image_of_mem _ (subset_closure hx)) (by
      rw [Real.dist_eq, abs_sub_comm]; exact hxy.trans h)⟩

/-- The neighbourhood is almost as small as the complement of K, where f is positive. -/
theorem nearSet_small (hD : Dens f g) (hK : IsClosed K) (hK0 : volume (frontier K) = 0) {η : ℝ}
    (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ volume.real (Ioc 0 1 ∩ Pos f (nearSet f K δ)) ≤
      volume.real (posSet f \ K) + η := by
  let C := prim f '' closure (Kᶜ ∩ Ioo 0 1)
  have hCs : closure (Kᶜ ∩ Ioo 0 1) ⊆ Icc (0:ℝ) 1 :=
    closure_minimal (inter_subset_right.trans Ioo_subset_Icc_self) isClosed_Icc
  have hC : IsCompact C := (isCompact_Icc.of_isClosed_subset isClosed_closure hCs).image
    (prim_cont hD.cont)
  let S (m : ℕ) := Ioc 0 1 ∩ Pos f (nearSet f K (1/((m:ℝ)+1)))
  have hSm (m) : MeasurableSet (S m) :=
    measurableSet_Ioc.inter (pos_meas hD.cont (nearSet_closed hD K _).measurableSet)
  have hSf (m) : volume (S m) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (by simp)
  have hanti : Antitone S := by
    intro m m' hm x hx
    refine ⟨hx.1, ⟨hx.2.1.1, Metric.cthickening_mono ?_ _ hx.2.1.2⟩, hx.2.2⟩
    gcongr
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun m => (hSm m).nullMeasurableSet)
    hanti ⟨0, hSf 0⟩
  have hsub : (⋂ m, S m) ⊆ (posSet f \ K) ∪ frontier K := by
    intro x hx
    rw [mem_iInter] at hx
    have h0 := hx 0
    have hxC : prim f x ∈ C := by
      rw [← hC.isClosed.closure_eq, Metric.closure_eq_iInter_cthickening]
      refine mem_iInter₂.mpr fun δ hδ => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact Metric.cthickening_mono hm.le _ (hx m).2.1.2
    obtain ⟨z, hz, hzx⟩ := hxC
    have hzx' : z = x := by
      rcases lt_trichotomy z x with h1 | h1 | h1
      · exact ((hD.prim_lt h1 (.inr h0.2.2)).ne hzx).elim
      · exact h1
      · exact ((hD.prim_lt h1 (.inl h0.2.2)).ne hzx.symm).elim
    subst hzx'
    by_cases hxK : z ∈ K
    · refine .inr ?_
      rw [hK.frontier_eq]
      refine ⟨hxK, fun hint => ?_⟩
      have h1 := closure_mono (inter_subset_left : Kᶜ ∩ Ioo 0 1 ⊆ Kᶜ) hz
      rw [closure_compl] at h1
      exact h1 hint
    · exact .inl ⟨⟨Ioc_subset_Icc_self h0.1, h0.2.2⟩, hxK⟩
  have hfin : volume (posSet f \ K) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans (sep_subset _ _)) (by simp)
  have hle : volume (⋂ m, S m) ≤ volume (posSet f \ K) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hK0, add_zero]))
  have hlt : volume (⋂ m, S m) < volume (posSet f \ K) + ENNReal.ofReal η :=
    hle.trans_lt (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hη).ne')
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hlt).exists
  refine ⟨1/((m:ℝ)+1), by positivity, ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hm.le
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h1

/-- Small sets have small integrals. -/
theorem integral_small (hh : IntegrableOn h (Ioc 0 1)) (h0 : ∀ x, 0 ≤ h x) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ⊆ Ioc (0:ℝ) 1, volume.real s ≤ δ → ∫ x in s, h x ≤ κ := by
  obtain ⟨δ, hδ, h1⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := fun x => ENNReal.ofReal (h x))
    (Integrable.lintegral_lt_top hh).ne (ENNReal.ofReal_pos.mpr hκ).ne'
  obtain ⟨d, hd, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hd0 : 0 < d := ENNReal.ofReal_pos.mp hdδ.1
  refine ⟨d, hd0, fun s hs hv => ?_⟩
  have hsf : volume s ≠ ⊤ := measure_ne_top_of_subset hs (by simp)
  have h2 := h1 s ((Measure.restrict_apply_le _ _).trans_lt
    (((ENNReal.le_ofReal_iff_toReal_le hsf hd0.le).mpr hv).trans_lt hdδ.2))
  rw [Measure.restrict_restrict_of_subset hs] at h2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0)
    (hh.mono_set hs).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hκ.le h2.le

/-- Only the part where f is positive matters for a function that vanishes with f. -/
theorem integral_pos_part (hf0 : ∀ x, 0 ≤ f x) (hW : MeasurableSet W)
    (h0 : ∀ x, f x = 0 → h x = 0) :
    ∫ x in Ioc 0 1 ∩ W, h x = ∫ x in Ioc 0 1 ∩ Pos f W, h x := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.inter hW)
    (inter_subset_inter_right _ inter_subset_left) fun x hx => h0 x ?_
  by_contra h1
  exact hx.2 ⟨hx.1.1, hx.1.2, (hf0 x).lt_of_ne' h1⟩

end OracleCount.SharpCount
