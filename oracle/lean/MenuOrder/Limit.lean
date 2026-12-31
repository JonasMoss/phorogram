import GeneralPilot.Rule
import SharpRisk.GridRisk

/-! # The loss on a fine grid tends to the loss with free knots -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.MenuOrder
open GeneralPilot SharpRisk

variable {f f' : ℝ → ℝ} {n : ℕ}

/-- The loss of one bin with both ends rounded down to the grid. -/
theorem edge_tendsto {X : Fin n → ℝ} (hf : Continuous f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Tendsto (fun G => binLossOf f X (GridApprox.left G x) (GridApprox.left G y)) atTop
      (𝓝 (binLossOf f X x y)) := by
  have hy := hx.trans hxy.le
  have hl := GridApprox.left_tendsto hx
  have hr := GridApprox.left_tendsto hy
  have hw := hr.sub hl
  have hF := prim_cont hf
  have hS : Continuous (prim fun x => f x ^ 2) := prim_cont (hf.pow 2)
  have form {l r : ℝ} (hlr : l < r) : binLossOf f X l r =
      (prim (fun x => f x ^ 2) r - prim (fun x => f x ^ 2) l) -
        2*(leftCDF X r - leftCDF X l)*((prim f r - prim f l)/(r-l)) +
        (leftCDF X r - leftCDF X l)^2/(r-l) := by
    have hw := (sub_pos.mpr hlr).ne'
    have h1 := loss_centered (X := X) hf hlr 0
    simp only [sub_zero, zero_mul] at h1
    rw [h1, prim_sub (f := fun x => f x ^ 2) (hf.pow 2), massErr, sampleMass_eq X hlr.le]
    field_simp; ring
  rw [form hxy]
  have hc := (((hS.continuousAt.tendsto.comp hr).sub (hS.continuousAt.tendsto.comp hl)).sub
    ((((hF.continuousAt.tendsto.comp hr).sub (hF.continuousAt.tendsto.comp hl)).div hw
      (sub_ne_zero.mpr hxy.ne')).const_mul (2*(leftCDF X y - leftCDF X x)))).add
    ((tendsto_const_nhds (x := (leftCDF X y - leftCDF X x)^2)).div hw (sub_ne_zero.mpr hxy.ne'))
  refine Tendsto.congr' ?_ hc
  filter_upwards [hl.eventually_lt hr hxy, GridApprox.leftCDF_eventually X hx,
    GridApprox.leftCDF_eventually X hy] with G h1 h2 h3
  rw [form h1, h2, h3]; rfl

theorem grid_to_free (hf : Continuous f) (X : Fin n → ℝ) :
    Tendsto (fun G => gridLoss f X G) atTop (𝓝 (oracleLoss f X)) := by
  have hne : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with G hG
    exact hv.trans_le (oracleLoss_le_grid f X hG)
  · obtain ⟨⟨B, h⟩, hB⟩ := exists_lt_of_ciInf_lt hv
    change histLoss f X B < v at hB
    rw [h.histLoss_cont X hf] at hB
    have hc : Tendsto (fun G => ∑ e ∈ B, binLossOf f X (GridApprox.left G e.1) (GridApprox.left G e.2))
        atTop (𝓝 (lossOf f X B)) :=
      tendsto_finsetSum _ fun e he => edge_tendsto hf (h.proper _ he).1 (h.proper _ he).2.1
    have hs : ∀ᶠ G : ℕ in atTop, ∀ e ∈ B, GridApprox.left G e.1 < GridApprox.left G e.2 := by
      apply (eventually_all_finset B).mpr
      intro e he
      obtain ⟨hl, hlr, -⟩ := h.proper e he
      exact (GridApprox.left_tendsto hl).eventually_lt (GridApprox.left_tendsto (hl.trans hlr.le)) hlr
    filter_upwards [hs, GridApprox.rounded_eventually h X, hc.eventually_lt_const hB] with G h1 h2 h3
    have hinj : InjOn (GridApprox.edge G) (↑B : Set (ℝ × ℝ)) := by
      intro e he e' he' hee
      have hee' : GridApprox.left G e.1 = GridApprox.left G e'.1 := congrArg Prod.fst hee
      rcases h.sep e he e' he' with h' | h' | h'
      · exact h'
      · exact ((h1 e he).not_ge ((GridApprox.mono G h').trans_eq hee'.symm)).elim
      · exact ((h1 e' he').not_ge ((GridApprox.mono G h').trans_eq hee')).elim
    refine (gridLoss_le f X h2.1).trans_lt ?_
    rw [h2.1.histLoss_cont X hf, lossOf, GridApprox.rounded, Finset.sum_image hinj]
    exact h3

theorem gridLoss_one (f : ℝ → ℝ) (X : Fin n → ℝ) {G : ℕ} (hG : 0 < G) :
    gridLoss f X G ≤ gridLoss f X 1 := by
  have : Nonempty ↥(gridPartitions 1) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition one_pos)⟩⟩
  refine le_ciInf fun C => gridLoss_le f X ?_
  have h := mem_gridPartitions.mp C.2
  have hG' : (G:ℝ) ≠ 0 := by positivity
  have key : ∀ x, OnGrid 1 x → OnGrid G x := by
    rintro x ⟨j, hj, rfl⟩
    exact ⟨j*G, by nlinarith, by push_cast; field_simp⟩
  exact ⟨h.proper, fun e he => ⟨key _ (h.knots e he).1, key _ (h.knots e he).2⟩, h.sep, h.covers⟩

/-- The mean loss on finer and finer grids. -/
theorem mean_to_free (hD : Dens f f') (hn : 0 < n) {G : ℕ → ℕ} (hG : Tendsto G atTop atTop)
    (h0 : ∀ j, 0 < G j) : Tendsto (fun j => ∫ X, gridLoss f X (G j) ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ X, oracleLoss f X ∂iidLaw (densLaw f) n)) :=
  tendsto_integral_of_dominated_convergence (fun X => gridLoss f X 1)
    (fun j => (integrable_gridLoss hD hn (h0 j)).aestronglyMeasurable) (integrable_gridLoss hD hn one_pos)
    (fun j => ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (gridLoss_nonneg _ _ _)]; exact gridLoss_one f X (h0 j))
    (ae_of_all _ fun X => (grid_to_free hD.cont X).comp hG)

end OracleCount.MenuOrder
