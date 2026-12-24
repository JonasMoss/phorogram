module

public import GeneralPilot.Spline
public import Mathlib.MeasureTheory.Function.Floor

/-! # Regular histograms as linear pilots

For integration we use cells (i/J,(i+1)/J]. The tag at 0 is 0.
Changing the tags at grid endpoints has probability zero under a density.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {J i : ℕ}

/-- Multiplying a cell's empirical frequency by J gives its density. -/
def regular (J : ℕ) (x t : ℝ) : ℝ := if meshTag J x = meshTag J t then J else 0

theorem tag_meas (J : ℕ) : Measurable (meshTag J) :=
  (measurable_of_countable (fun k : ℕ => k - 1)).comp (measurable_id.mul_const (J:ℝ)).nat_ceil

theorem regular_meas (J : ℕ) : Measurable (Function.uncurry (regular J)) :=
  Measurable.ite (measurableSet_eq_fun ((tag_meas J).comp measurable_fst)
    ((tag_meas J).comp measurable_snd)) measurable_const measurable_const

theorem regular_col (J : ℕ) (t : ℝ) : MemLp (fun x => regular J x t) 2 unitVol := by
  have hm : Measurable fun x => regular J x t :=
    (regular_meas J).comp (measurable_id.prodMk measurable_const)
  refine MemLp.of_bound hm.aestronglyMeasurable (J:ℝ) (Eventually.of_forall fun x => ?_)
  unfold regular
  split <;> simp

theorem regular_eq (hJ : 0 < J) (hi : i < J) {x : ℝ} (hx : meshTag J x = i)
    (u : ℝ → ℝ) :
    kerOp (regular J) u x = J * ∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), u t := by
  let S := Ioc ((i:ℝ)/J) (((i:ℝ)+1)/J)
  have sub : S ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (by positivity)
    ((div_le_one (by positivity : (0:ℝ) < J)).mpr (by exact_mod_cast hi))
  rw [kerOp, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (cell_le J i), ← integral_const_mul]
  calc
    _ = ∫ t in Ioc (0:ℝ) 1, S.indicator (fun t => J * u t) t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have he : i = meshTag J t ↔ t ∈ S := by
        constructor
        · intro h
          unfold S
          rw [h]
          exact (meshTag_spec hJ ht).2
        · exact fun h => (meshTag_eq hJ h).symm
      simp only [regular, hx, he, Set.indicator, ite_mul, zero_mul]
    _ = _ := by rw [setIntegral_indicator (show MeasurableSet S from measurableSet_Ioc),
      inter_eq_self_of_subset_right sub]

/-- A function of the tag has only finitely many values on the unit interval. -/
theorem tag_memLp (hJ : 0 < J) (c : ℕ → ℝ) : MemLp (fun x => c (meshTag J x)) 2 unitVol := by
  have hm := (measurable_of_countable c).comp (tag_meas J)
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ i ∈ Finset.range J, ‖c i‖) ?_
  filter_upwards [unit_ae] with x hx
  exact Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (meshTag_spec hJ hx).1)

/-- Averaging on each cell is an L² contraction. -/
theorem regular_contract (hJ : 0 < J) {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) :
    (∫ x in (0:ℝ)..1, kerOp (regular J) u x ^ 2) ≤ ∫ x in (0:ℝ)..1, u x ^ 2 := by
  have hj : (0:ℝ) < J := by positivity
  let c (i : ℕ) := (J:ℝ) * ∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), u t
  have hc : MemLp (kerOp (regular J) u) 2 unitVol := by
    refine (tag_memLp hJ c).ae_eq ?_
    filter_upwards [unit_ae] with x hx
    exact (regular_eq hJ (meshTag_spec hJ hx).1 rfl u).symm
  have iu : IntervalIntegrable (fun x => u x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hu.integrable_sq
  have ic : IntervalIntegrable (fun x => kerOp (regular J) u x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hc.integrable_sq
  rw [← sum_cells hJ ic]
  refine sum_cells_le hJ iu fun i hi => ?_
  have e : ∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), kerOp (regular J) u x ^ 2 =
      ∫ _x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), c i ^ 2 := by
    refine cell_congr fun x hx => ?_
    rw [regular_eq hJ hi (meshTag_eq hJ ⟨hx.1,hx.2.le⟩)]
  have hlen : ((i:ℝ)+1)/J - (i:ℝ)/J = 1 / J := by ring
  have hlt : (i:ℝ)/J < ((i:ℝ)+1)/J := by gcongr; linarith
  have h := integral_cauchy hlt (cell_integrable (memLp_ii hu) hi) (cell_integrable iu hi)
  rw [e, intervalIntegral.integral_const, smul_eq_mul, hlen]
  rw [hlen] at h
  unfold c
  calc
    _ = J * (∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), u x)^2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hj.le).trans_eq (by field_simp)

theorem regular_good (hJ : 0 < J) : GoodKernel 1 J (regular J) where
  meas := regular_meas J
  op _ hu := by rw [one_mul]; exact regular_contract hJ hu
  adj _ hu := by
    have h : (fun x t => regular J t x) = regular J := by
      funext x t
      simp only [regular, eq_comm]
    rw [h, one_mul]
    exact regular_contract hJ hu
  col_memLp t _ := regular_col J t
  col t ht := by
    have hj : (0:ℝ) < J := by positivity
    let i := meshTag J t
    have hi : i < J := (meshTag_spec hJ ht).1
    have e : (∫ x in (0:ℝ)..1, regular J x t ^ 2) =
        kerOp (regular J) (fun x => regular J x t) t := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [regular, eq_comm, sq]
    rw [e, regular_eq hJ hi rfl]
    have he : ∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), regular J x t =
        ∫ _x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), (J:ℝ) := by
      refine cell_congr fun x hx => ?_
      exact ite_eq_left (meshTag_eq hJ ⟨hx.1, hx.2.le⟩)
    rw [he, intervalIntegral.integral_const, smul_eq_mul,
      show ((i:ℝ)+1)/J - (i:ℝ)/J = 1 / J by ring]
    exact le_of_eq (by field_simp)

end OracleCount.GeneralPilot
