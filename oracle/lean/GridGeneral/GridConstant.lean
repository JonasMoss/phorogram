module

public import GridGeneral.Basic
public import Mathlib.Analysis.Subadditive

/-! # The grid constant

`gridC a b δ` is the mean cost per unit length of the best partition on a lattice of mesh δ.
Lemma A1 of the note: the risk is subadditive in the number of cells, so the cost per unit length
converges, and for a, b > 0 the constant is a scaled version of `gridC 1 1`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {a b δ : ℝ}

theorem modelRisk_subadd (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Subadditive (modelRisk a b δ) := modelRisk_add a b hδ hb

theorem unit_cost_nonneg (a : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (m : ℕ) :
    0 ≤ modelRisk a b δ m / (m * δ) := div_nonneg (modelRisk_nonneg a hb hδ m) (by positivity)

/-- The constant is at most the cost per unit length on m cells. -/
theorem gridC_le (a : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) {m : ℕ} (hm : 0 < m) :
    gridC a b δ ≤ modelRisk a b δ m / (m * δ) :=
  ciInf_le (f := fun m : {m : ℕ // 0 < m} => modelRisk a b δ m.1 / (m.1 * δ))
    ⟨0, by rintro _ ⟨m, rfl⟩; exact unit_cost_nonneg a hb hδ m.1⟩ ⟨m, hm⟩

theorem gridC_nonneg (a : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) : 0 ≤ gridC a b δ :=
  Real.iInf_nonneg fun m => unit_cost_nonneg a hb hδ m.1

/-- The cost per unit length converges (Fekete). -/
theorem gridC_tendsto (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => modelRisk a b δ m / (m * δ)) atTop (𝓝 (gridC a b δ)) := by
  have hs := modelRisk_subadd a hb hδ.le
  have hB : BddBelow (range fun m : ℕ => modelRisk a b δ m / m) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact div_nonneg (modelRisk_nonneg a hb hδ.le m) m.cast_nonneg⟩
  have h1 := (hs.tendsto_lim hB).div_const δ
  simp only [div_div] at h1
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  have h2 : hs.lim / δ = gridC a b δ := by
    refine le_antisymm (le_ciInf fun m => ?_)
      (ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun m hm => gridC_le a hb hδ.le hm))
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hs.lim_le_div hB m.2.ne') hδ.le
  rwa [h2] at h1

theorem gridC_scale {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    gridC a b δ = (a * b)^(2/3:ℝ) * gridC 1 1 (δ * (a^2 / b)^(1/3:ℝ)) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_scale ha hb
  have h3 : (a^2 / b)^(1/3:ℝ) = t := by
    rw [← h1, mul_div_cancel_left₀ _ hb.ne', ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  rw [h3]
  refine tendsto_nhds_unique (gridC_tendsto a hb.le hδ) (((gridC_tendsto 1 zero_le_one
    (mul_pos hδ ht)).const_mul ((a*b)^(2/3:ℝ))).congr fun m => ?_)
  rw [modelRisk_scale hb.le h1, ← h2, mul_comm t δ]
  field_simp

/-- One cell per bin. -/
theorem unit_cost_le (a : ℝ) (hb : 0 ≤ b) (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    modelRisk a b δ m / (m * δ) ≤ a^2 * δ^2 / 12 + b / δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := modelRisk_mul a b hδ.le hb m 1
  have h2 := mul_le_mul_of_nonneg_left (modelRisk_one_step a b δ one_pos) hm'.le
  rw [mul_one] at h1
  rw [div_le_iff₀ (by positivity)]
  refine (h1.trans h2).trans_eq ?_
  push_cast; field_simp

/-! ### Along a density -/

/-- The mean cost per unit length, integrated over [0,1], converges. -/
theorem gridC_integral (hD : Dens f g) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => ∫ x in (0:ℝ)..1, modelRisk |g x| (f x) δ m / (m * δ)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |g x| (f x) δ)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => g x ^ 2 * δ^2 / 12 + f x / δ)
    (Eventually.of_forall fun m => ((aemeasurable_risk hD _ _).div_const _).aestronglyMeasurable) ?_
    (((hD.sq 0 1).mul_const _ |>.div_const _).add ((hD.cont.intervalIntegrable _ _).div_const _))
    (ae_of_all _ fun x _ => gridC_tendsto _ (hD.nonneg x) hδ)
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine ae_of_all _ fun x _ => ?_
  rw [Real.norm_of_nonneg (unit_cost_nonneg _ (hD.nonneg x) hδ.le m), ← sq_abs (g x)]
  exact unit_cost_le _ (hD.nonneg x) hδ hm

theorem gridC_integrable (hD : Dens f g) (hδ : 0 < δ) :
    IntervalIntegrable (fun x => gridC |g x| (f x) δ) volume 0 1 := by
  refine (((hD.sq 0 1).mul_const (δ^2) |>.div_const 12).add
    ((hD.cont.intervalIntegrable _ _).div_const δ)).mono_fun
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m : ℕ => ((aemeasurable_risk hD δ m).div_const (m*δ)).aestronglyMeasurable)
      (ae_of_all _ fun x => gridC_tendsto _ (hD.nonneg x) hδ)) (ae_of_all _ fun x => ?_)
  have h0 := gridC_nonneg |g x| (hD.nonneg x) hδ.le
  have h1 := (gridC_le |g x| (hD.nonneg x) hδ.le one_pos).trans
    (unit_cost_le |g x| (hD.nonneg x) hδ one_pos)
  rw [sq_abs] at h1
  dsimp only
  rw [Real.norm_of_nonneg h0]
  exact h1.trans (le_abs_self _)

/-- The limit is at most the integral for a fixed number of cells. -/
theorem gridC_integral_le (hD : Dens f g) (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    ∫ x in (0:ℝ)..1, gridC |g x| (f x) δ ≤
      ∫ x in (0:ℝ)..1, modelRisk |g x| (f x) δ m / (m * δ) := by
  refine intervalIntegral.integral_mono_on zero_le_one (gridC_integrable hD hδ) ?_
    fun x _ => gridC_le _ (hD.nonneg x) hδ.le hm
  refine (((hD.sq 0 1).mul_const (δ^2) |>.div_const 12).add
    ((hD.cont.intervalIntegrable _ _).div_const δ)).mono_fun
    ((aemeasurable_risk hD _ _).div_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (unit_cost_nonneg _ (hD.nonneg x) hδ.le m)]
  refine (unit_cost_le _ (hD.nonneg x) hδ hm).trans ?_
  rw [sq_abs]
  exact le_abs_self _

end OracleCount.GridGeneral
