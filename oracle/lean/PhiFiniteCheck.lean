import PhiFinite

/-! Axioms of the main results. Run `lake env lean oracle/lean/PhiFiniteCheck.lean`. -/

open OracleCount.PhiFinite

#print axioms rotation
#print axioms mean_min
#print axioms stay_side
#print axioms stay_end
#print axioms increase_rare
#print axioms flag_left
#print axioms wall_avoid
#print axioms knot_shape
#print axioms one_side
#print axioms mean_price
#print axioms long_bin
#print axioms flatCount_mono
#print axioms flatCount_measurable
#print axioms flat_clusters_site
#print axioms flat_clusters_rare
#print axioms bin_ge_left
#print axioms bin_ge_right
#print axioms exchange
#print axioms peak_of_cluster
#print axioms twin_of_cluster
#print axioms twin_of_run_left
#print axioms twin_of_run_right
#print axioms kink_steep
#print axioms kink_short
#print axioms twin_rare
#print axioms calm_rare
#print axioms flat_step
#print axioms short_len_rare
#print axioms start_rare
#print axioms finish_rare
#print axioms run_left
#print axioms run_right
#print axioms clusters_rare
#print axioms shortKink_mono
#print axioms shortKink_measurable
#print axioms short_kinks_rare
#print axioms chain_part
#print axioms spread_part
#print axioms spread_kink
#print axioms spread_short
#print axioms spread_cost
#print axioms beta_group
#print axioms chain_kink_le
#print axioms beta_bound
#print axioms chain_kink_measurable
#print axioms cells_le_kink
#print axioms kink_le_cells
#print axioms cellVar_near
#print axioms pin_replace
#print axioms pin_all
#print axioms excess_sum
#print axioms good_cells
#print axioms long_blocks
#print axioms rest_cells
#print axioms slopes_agree
#print axioms best_integrable
#print axioms best_mean_ge
#print axioms chain_integrable
#print axioms chain_mean
#print axioms kinks_agree
#print axioms phi_sum
#print axioms law_of_gap
#print axioms law_pos
#print axioms dgap_ratio
#print axioms dgap_limit
#print axioms phi_law_of
#print axioms score_lower_of
#print axioms score_attains_of
#print axioms score_unique_of
#print axioms sample_menu_sharp_of

/-- `LocalLaw` is the only hypothesis left. -/
example (h : LocalLaw) : ∃ c : ℝ, 0 < c ∧ OracleCount.ScoreWeight.PhiLaw c :=
  phi_law_of h kinks_agree
