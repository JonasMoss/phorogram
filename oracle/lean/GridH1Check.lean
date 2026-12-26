import GridH1
open OracleCount.GridH1
#print axioms curve_cells_near
#print axioms curve_cells_all_near
#print axioms grid_near_nodes
#print axioms certified_transfer_dyadic
#print axioms grid_count_order
#print axioms grid_lower_probability
#print axioms grid_upper_mean
#print axioms grid_upper_zero
#print axioms grid_upper_power
#print axioms grid_lower_probability_all
#print axioms grid_lower_mean
#print axioms grid_count_order_zero
#print axioms clip_cell
#print axioms clip_grid
#print axioms strip_transfer
#print axioms grid_site_supply
#print axioms SiteSupply.critical
#check grid_site_supply
#check SiteSupply.critical
#print axioms strip_transfer_local
#print axioms bin_strip
#print axioms slope_transfer
#print axioms grid_slope_supply
#print axioms SlopeSupply.critical
#print axioms excess_safe
#print axioms SlopeSupply.excess
#print axioms grid_min_or_excess
#check grid_min_or_excess
#print ExcessAlternative
#print axioms height_witness
#print axioms slopeExcess_le_height

#print axioms spot_rewarded_sq
#print axioms wide_scale
#print axioms wide_path
#print axioms grid_wide_probability
#print axioms grid_wide_mean
#check grid_wide_probability
#check grid_wide_mean

open OracleCount OracleCount.GridGeneral MeasureTheory Filter Set

-- At the quadratic grid the constant still precedes the failure probability.
example {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real {X | gridMinOf f (n^2) X <
        k*((n:ℝ)^(5/12:ℝ)/(1+Real.log n))} ≤ δ := by
  obtain ⟨k,hk,h⟩ := grid_wide_probability hf hne
  refine ⟨k,hk,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ,eventually_ge_atTop 1] with n hn hn1
  exact hn (n^2) (by rw [← pow_mul]; exact pow_le_pow_right₀ hn1 (by decide)) le_rfl

#print axioms RobustSupply.pack
#print axioms grid_fine_probability
#print axioms grid_fine_mean
#print axioms grid_quadratic_probability
#print axioms grid_quadratic_mean

-- The sharp conjectured lower exponent at G = n², with arbitrary zeros.
example {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real {X | gridMinOf f (n^2) X <
        k*(n:ℝ)^(2/3:ℝ)} ≤ δ := by
  obtain ⟨k,hk,h⟩ := grid_quadratic_probability hf hne (D := 1) one_pos
  refine ⟨k,hk,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  exact hn (n^2) (by simp)

#print axioms common_loss
#print axioms grid_sup_upper
#print axioms grid_sup_probability
#print axioms grid_quadratic_order

example {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, gridMinOf f (n^2) X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMaxOf f (n^2) X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := grid_quadratic_order hf hne (D := 1) one_pos
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨lo,_,up⟩ := hn (n^2) (by simp)
  exact ⟨lo,up⟩

#print axioms lattice_weight
#print axioms strict_total
#print axioms min_strict
#print axioms strict_level_bound
#print axioms separated_mean
#print axioms Unmergeable.occupiedPairs
#print axioms occupied_visits
#print axioms pair_scales
#print axioms pair_level_sum
#print axioms strict_visits
#print axioms strict_scales
#print axioms grid_min_upper_positive
#print axioms grid_min_upper_all
#print axioms grid_min_upper_tail

-- The intermediate scale at G = n^(4/3), expressed without rounding.
example {f : ℝ → ℝ} (hf : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, 0 < n → (G:ℝ) ≤ (n:ℝ)^(4/3:ℝ) →
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(8/15:ℝ) := by
  obtain ⟨C,hc,h⟩ := grid_min_upper_all hf h0
  refine ⟨C,hc,fun n G hn hg => (h n G).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (min_le_of_right_le (min_le_left (gridOrder n G) _)).trans ?_
  calc gridOrder n G ≤ (n:ℝ)^(4/15:ℝ)*((n:ℝ)^(4/3:ℝ))^(1/5:ℝ) := by
          unfold gridOrder
          gcongr
    _ = _ := by rw [← Real.rpow_mul hn'.le,← Real.rpow_add hn']; norm_num

#print axioms fast_hits
#print axioms pair_bound_adaptive
#print axioms grid_edge_probability
#print axioms grid_edge_mean

-- The lower side at the same exponent, including the rounded-up grid.
open Real in
example {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(4/3:ℝ) ≤ G → G ≤ n^2 →
      c*√n/√(1+log n) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c,C,hc,_,h⟩ := grid_edge_mean hf hne
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually_ge_atTop C,h,eventually_ge_atTop 1] with n hC hn hn1 G hg hs
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn1)
  have hlog := log_nonneg (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
  have hG : C*n ≤ G := calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*n := by gcongr
    _ = (n:ℝ)^(4/3:ℝ) := by rw [show (4/3:ℝ) = 1/3+1 by norm_num,rpow_add hn0,rpow_one]
    _ ≤ _ := hg
  have hg0 : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  refine le_trans ?_ (hn G hG hs)
  have he : √((n:ℝ)/√((n:ℝ)^(4/3:ℝ))) = (n:ℝ)^(1/6:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hn0.le,div_rpow hn0.le (by positivity),
      ← rpow_mul hn0.le,← rpow_sub hn0]; norm_num
  have e : (n:ℝ)^(2/3:ℝ) = √n*(n:ℝ)^(1/6:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add hn0]; norm_num
  calc
    _ = c*(n:ℝ)^(2/3:ℝ)/(√(1+log n)*√((n:ℝ)/√((n:ℝ)^(4/3:ℝ)))) := by
      rw [he,e]; field_simp
    _ ≤ _ := by gcongr

#print axioms merge_contraction
#print axioms RunPoints.oscillation
#print axioms RunPoints.count
#print axioms band_run_count
#print axioms band_card_cube
#print axioms bandUnion_card
#print axioms crossing_profile
#print axioms CrossingProfile.middle
#print axioms grid_middle_alternative

-- At D = 1 the threshold is gridOrder with no logarithmic loss.
example {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c α β L K C : ℝ, 0 < c ∧ 0 < α ∧ 0 < β ∧ 0 < L ∧ 0 < K ∧ 0 < C ∧
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G ∧
        ¬ MiddleSupply (OracleCount.ext f) ((Ioc (0:ℝ) 1).indicator (deriv f))
          X G α β L K 1} ≤ δ := by
  obtain ⟨c,α,β,L,K,C,hc,hα,hβ,hl,hk,hC,p⟩ := grid_middle_alternative h hne
  refine ⟨c,α,β,L,K,C,hc,hα,hβ,hl,hk,hC,fun δ hδ => ?_⟩
  filter_upwards [p δ hδ] with n hn G hg up
  simpa only [div_one] using hn G hg up 1 le_rfl

#print axioms clock_avoid_points
#print axioms arithmetic_reward
#print axioms visits_tail
#print axioms arithmetic_slack
#print axioms arithmetic_visits
#print axioms FewVisits.slope
#print axioms FewVisits.critical
#print axioms bad_band
#print axioms arithmetic_scale
#print axioms variation_band_count
#print axioms resonant_count
#print axioms resonant_sites_le
#print axioms resonanceCost_floor
#print axioms run_chord_error
#print axioms run_edge_count
#print axioms run_edges_probability
#print axioms RunEdges.band
#print axioms RunEdges.blocks
#print axioms block_edges_probability
#print axioms run_mean_gap
#print axioms run_mean_osc
#print axioms run_side
#print axioms run_improvement
#print axioms run_interior
#print axioms equal_run_exclusion
#print axioms equal_run_one_sided
#print axioms equal_run_log_likelihood
#print axioms equal_width_dvd
#print axioms equal_lattice_weight
#print axioms equal_total
#print axioms unequal_total
#print axioms subdivision_total
#print axioms subdivisionStep_bounded
#print axioms subdivision_chain
#print axioms subdivision_level_bound
#print axioms subdivisionScale_sq
#print axioms LargeTies.occupiedPairs
#print axioms subdivision_upper_dens
#print axioms grid_subdivision_upper
#check grid_subdivision_upper
#print axioms RunSwing.contact
#print axioms RunSwing.edge
#print axioms swing_selection
#print axioms RunPoints.band_swing_selection
#print axioms clockSwing_chance
#print axioms swing_tests_probability
#print axioms swing_path
#print axioms chord_approx
#print axioms SwingTests.interior
#print axioms interior_probability
#print axioms tracks_pair
#print axioms FewInterior.selection
#print axioms run_interiors_probability
#print axioms RunSelection.split_edges
#print axioms RunInteriors.visits
#print axioms run_visits_probability
#print axioms reversal_bucket
#print axioms calm_variation
#print axioms runSlots_card
#print axioms label_span
#print axioms BandGeometry.span
#print axioms BandGeometry.group
#print axioms band_run_cover
#print axioms RunVisits.band_sites
#print axioms extraRuns_zero
#print axioms band_visits_probability
#print axioms IncrementBound.of_bv
#print axioms IncrementBound.of_power
#print axioms IncrementBound.reversal_le
#print axioms extraRuns_increment
#print axioms extraRuns_bv
#print axioms BandVisits.increment
#print axioms extraRuns_lower
#print axioms packRank_spec
#print axioms packRank_le
#print axioms BandGeometry.group_of_span
#print axioms RunVisits.fitted_sites
#print axioms BandVisits.fitted_sites
#print axioms fittedCharge_le
#print axioms FittedExcursion.turns
#print axioms packRank_shrink
#print axioms fittedCharge_le_turns
#print axioms turnCount_zero
#print axioms reverse_isolated
#print axioms off_center_width
#print axioms FittedExcursion.reverse
#print axioms FittedExcursion.hole
#print axioms cell_excursion_bound
#print axioms fittedCharge_le_holes
#print axioms visited_sparse
#print axioms holeCells_subset
#print axioms SparseBandVisits.sites
#print axioms sparse_band_probability
#print axioms HoleNet.card
#print axioms HoleNet.share
#print axioms sparse_exponents
#print axioms coverLength_step
#print axioms FittedExcursion.short_cost
#print axioms jumpCells_card
#print axioms fittedCharge_split
#print axioms JumpVisits.sites
#print axioms jump_visits_probability
#print axioms jump_exponents
#print axioms marked_leaves
#print axioms prefix_geometric

#print axioms tubeTime_rescale
#print axioms local_occupation_mean
#print axioms local_occupation_exp
#print axioms occupation_tree
#print axioms nodes_near_le
#print axioms occupation_near_knots
#print axioms SeparatedTimes.retain
#print axioms SeparatedTimes.volume_bound
#print axioms gridTime_separated
#print axioms fitted_drift_curve
#print axioms grid_tube_near_knots
#print axioms RunSelection.anchors
#print axioms RunInteriors.tube_visits
#print axioms grid_tube_runs
#print axioms fitted_run_cover
#print axioms holes_vanish
#print axioms band_ratios
#print axioms few_band_runs
#print axioms LargestScale.geometry
#print axioms LargestScale.ready
#print axioms tree_cut
#print axioms site_cost
#print axioms largest_scale_probability
#print axioms largest_band_probability

#print axioms lift_denominator
#print axioms three_bands
#print axioms three_band_sites

#print axioms SeparatedTimes.refined_volume_bound
#print axioms grid_tube_near_knots_refined
#print axioms grid_tube_runs_refined
#print axioms certified_height
#print axioms certified_transfer
#print axioms certified_supply_dens
#print axioms CertifiedSupply.apply_width
#print axioms certified_split
#print axioms strict_phase_envelope
#print axioms strict_rewarded_bound
#print axioms strict_phase_tail
#print axioms strict_nonresonant_probability
#print axioms window_cut
#print axioms refinement_depth
#print axioms window_cost
#print axioms window_probability
#print axioms triple_probability
#print axioms critical_powers
#print axioms critical_supply_costs
#print axioms critical_floor
#print axioms grid_critical_probability
#print axioms grid_critical_order
#print axioms powers_at
#print axioms supply_costs_at
#print axioms drift_budget
#print axioms moving_comparison
#print axioms moving_floor
#print axioms grid_moving_probability
#print axioms grid_moving_order
#print axioms window_ready
#print axioms adaptive_cover
#print axioms three_band_sites_of_cover
#print axioms certified_split_of_cover
#print axioms variable_probability
#print axioms adaptive_scale
#print axioms adaptive_spacing
#print axioms adaptive_supply
#print axioms adaptive_cap
#print axioms adaptive_floor
#print axioms grid_adaptive_probability
#print axioms grid_adaptive_order
#print axioms witness_cover
#print axioms witness_probability
#print axioms witness_mesh
#print axioms witness_spacing
#print axioms endpoint_cap
#print axioms sub_endpoint
#print axioms endpoint_floor
#print axioms grid_endpoint_probability
#print axioms grid_endpoint_order
#print axioms grid_subendpoint_probability
#print axioms grid_small_all_probability
#print axioms grid_coarse_probability
#print axioms grid_coarse_order
#print axioms fineGridLower_iff
#print axioms grid_min_order_all
#print axioms grid_min_order_probability_all
#print axioms grid_cell_budget
#print axioms occupation_recursive
#print axioms recursive_sites
#print axioms grid_sparse_tree
#print axioms grid_sparse_cells
#print axioms grid_sparse_limit
#print axioms SparseCells.runs
#print axioms dyadic_supply_dens
#print axioms DyadicSupply.apply_width
#print axioms localScan_tail
#print axioms scanCount_cover
#print axioms local_swing_marks
#print axioms bad_height_cells
#print axioms small_denom_cells
#print axioms capped_cells_log
#print axioms RunSelection.local_offset
#print axioms OracleCount.HasEnergyOn.failing_card_at
#print axioms OracleCount.HasEnergyOn.failing_descendants_card
#print axioms InteriorSite.cells
#print axioms interior_cells
#print axioms grid_probe_budget
#print axioms grid_two_radius_runs
#print axioms grid_band_two_radius
#print axioms run_ratio
#print axioms choose_run_scales
#print axioms physical_band
#print axioms capped_sites_probability
#print axioms capped_three_bands
#print axioms uncapped_three_bands
#print axioms certified_split_of_capped_cover
#print axioms fine_count_at
#print axioms fine_count_probability
#print axioms supply_depth
#print axioms width_choice
#print axioms width_scale
#print axioms width_band
#print axioms fine_grid_lower_dens
#print axioms fine_grid_lower
#print axioms grid_count_full
#print axioms grid_count_full_probability
