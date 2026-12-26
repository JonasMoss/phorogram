module
public import HaarRisk.UniformQuantile
import Mathlib.Tactic

/-! The conditional distribution on one tile, obtained by an affine
change of the uniform variable before the global rightmost quantile.
The count identity also holds at levels of flat pieces of the CDF. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanQuant
open MeasureTheory Set Filter GeneralPilot HaarRisk

variable {f : ℝ → ℝ} {x y z p u : ℝ}

def quant (f : ℝ → ℝ) (y p u : ℝ) :=
  rightQuant f (prim (ext f) y + p*u)

theorem quant_meas (f : ℝ → ℝ) (y p : ℝ) : Measurable (quant f y p) :=
  (rightQuant_mono f).measurable.comp (measurable_const.add (measurable_const.mul measurable_id))

theorem quant_lt (hf : H1Density f) (hy : 0 ≤ y) (hz : z ≤ 1) (hp : 0 < p)
    (hu : 0 ≤ u) (hx : x ∈ Icc y z) :
    quant f y p u < x ↔ u < (prim (ext f) x - prim (ext f) y) / p := by
  have h₀ : 0 ≤ prim (ext f) y := prim_zero.symm.trans_le (hf.dens.mono hy)
  rw [quant,rightQuant_lt hf (add_nonneg h₀ (mul_nonneg hp.le hu))
    (Icc_subset_Icc hy hz hx),lt_div_iff₀ hp,mul_comm u,lt_sub_iff_add_lt']

theorem affine_law (a : ℝ) (hp : 0 < p) :
    ENNReal.ofReal p • uniformTime.map (fun u => a + p*u) =
      volume.restrict (Ioc a (a+p)) := by
  let F := fun u : ℝ => a + p*u
  have hm : Measurable F := by unfold F;fun_prop
  have he : ENNReal.ofReal p • volume.map F = volume := by
    have h := Real.smul_map_volume_mul_left hp.ne'
    rw [abs_of_pos hp] at h
    change ENNReal.ofReal p • volume.map ((fun x => a+x) ∘ (fun x => p*x)) = volume
    rw [← Measure.map_map (by fun_prop) (by fun_prop),← Measure.map_smul _ (by fun_prop),
      h,map_add_left_eq_self]
  have hpre : F ⁻¹' Ioc a (a+p) = Ioc 0 1 := by
    ext v
    simp only [F,mem_preimage,mem_Ioc,lt_add_iff_pos_right,add_le_add_iff_left]
    rw [mul_pos_iff_of_pos_left hp, mul_le_iff_le_one_right hp]
  have h := congrArg (fun ν : Measure ℝ => ν.restrict (Ioc a (a+p))) he
  simp only [Measure.restrict_smul,Measure.restrict_map hm measurableSet_Ioc,hpre] at h
  exact h

theorem preimage_tile (hf : H1Density f) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    (rightQuant f ⁻¹' Ico y z) =ᵐ[uniformTime] Ico (prim (ext f) y) (prim (ext f) z) := by
  have hu : ∀ᵐ u ∂uniformTime, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu] with u h
  simp only [mem_preimage,mem_Ico,← not_lt (a := rightQuant f u) (b := y),
    rightQuant_lt hf h.1.le ⟨hy,hyz.trans hz⟩,rightQuant_lt hf h.1.le ⟨hy.trans hyz,hz⟩,not_lt]

theorem tile_law (hf : H1Density f) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 < p) (he : p = prim (ext f) z - prim (ext f) y) :
    ENNReal.ofReal p • (uniformTime.map (quant f y p)) = (densLaw f).restrict (Ico y z) := by
  have h₀ : 0 ≤ prim (ext f) y := prim_zero.symm.trans_le (hf.dens.mono hy)
  have h₁ : prim (ext f) z ≤ 1 := (hf.dens.mono hz).trans_eq hf.dens.prim_one
  have hq := rightQuant_law hf
  have hu : uniformTime.restrict (Ico (prim (ext f) y) (prim (ext f) z)) =
      volume.restrict (Ioc (prim (ext f) y) (prim (ext f) y+p)) := by
    have hi : Ico (prim (ext f) y) (prim (ext f) z) =ᵐ[volume]
        Ioc (prim (ext f) y) (prim (ext f) z) := Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
    rw [uniformTime,he,add_sub_cancel,Measure.restrict_congr_set
      (ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) 1) hi)]
    exact Measure.restrict_restrict_of_subset (Ioc_subset_Ioc h₀ h₁)
  change ENNReal.ofReal p • uniformTime.map
    (rightQuant f ∘ (fun u => prim (ext f) y + p*u)) = _
  rw [← hq.map_eq,Measure.restrict_map hq.measurable measurableSet_Ico,
    Measure.restrict_congr_set (preimage_tile hf hy hyz hz),hu,
    ← Measure.map_map hq.measurable (by fun_prop),← Measure.map_smul _ hq.measurable.aemeasurable,
    affine_law _ hp]

theorem tile_mass (hf : H1Density f) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 < p) (he : p = prim (ext f) z - prim (ext f) y) :
    densLaw f (Ico y z) = ENNReal.ofReal p := by
  have h := congrArg (fun ν : Measure ℝ => ν univ) (tile_law hf hy hyz hz hp he)
  simpa only [Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
    Measure.map_apply (quant_meas ..) MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
    using h.symm

theorem quant_mem (hf : H1Density f) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 < p) (he : p = prim (ext f) z - prim (ext f) y) (hu : u ∈ Ico 0 1) :
    quant f y p u ∈ Ico y z := by
  constructor
  · apply not_lt.mp
    rw [quant_lt hf hy hz hp hu.1 (left_mem_Icc.mpr hyz),sub_self,zero_div]
    exact not_lt.mpr hu.1
  rw [quant_lt hf hy hz hp hu.1 (right_mem_Icc.mpr hyz),← he,div_self hp.ne']
  exact hu.2

end OracleCount.Penalised.Extreme.Fast.ScanQuant
