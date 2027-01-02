import GridMiddle

open OracleCount OracleCount.GridMiddle Filter MeasureTheory

#print axioms room_of_power
#print axioms gap_lower
#print axioms level_count
#print axioms grid_min_lower_log
#print axioms grid_order_log
#print axioms grid_min_lower_below
#print axioms grid_order_below
#check grid_order_log
#check grid_min_lower_below
#print axioms middle_scale
#print axioms active_path
#print axioms grid_min_lower_of_active
#print axioms grid_order_of_active
#print axioms tube_drift
#print axioms boundary_tube
#print axioms grid_hit
#print axioms no_upcrossing
#print axioms center_gap
#print axioms hit_tail
#print axioms poisson_occupation
#print axioms affine_high_prob
#print axioms live_tail
#print axioms swing_chance
#print axioms swing_high_prob
#print axioms interior_visits
#print axioms run_visits
#print axioms bin_visits
#print axioms band_visits
#print axioms band_high_prob
#print axioms block_margins
#print axioms fewVisits_of_cover
#print axioms residual_dyadic
#check band_high_prob
#check fewVisits_of_cover
#print axioms block_variation
#print axioms scale_margins
#print axioms middle_powers
#print axioms window_bound
#print axioms transfer_sites
#print axioms harmonic_cover
#print axioms strip_sites
#print axioms cover_parameters
#print axioms transfer_parameters
#print axioms site_supply
#print axioms grid_min_lower_of_small_fit
#print axioms supply_of_visits
#print axioms grid_min_lower_of_visits
#print axioms grid_mean_lower_of_visits
#print axioms excursion_end
#print axioms grid_min_lower_overlap
#print axioms grid_order_overlap
#print axioms bin_density
#print axioms Frame.cuts
#print axioms frame_of_grid
#print axioms level_of_cut
#print axioms make_block
#print axioms band_cost
#print axioms dyadic_cover
#print axioms middle_visits
#print axioms grid_min_lower_middle
#print axioms grid_order_middle
#print axioms grid_min_lower_four_thirds
#print axioms grid_order_four_thirds
#print axioms grid_min_lower_powers
#print axioms grid_order_powers
#print axioms grid_min_lower_three_halves
#print axioms grid_order_three_halves
#check grid_min_lower_three_halves
#check grid_order_three_halves
#check grid_min_lower_middle
#check grid_order_middle
#check grid_min_lower_four_thirds
#check grid_order_four_thirds

-- Exercise the conditional probability estimate on exact integer powers.
private def AtPowers (a b : ℕ) : Prop :=
  ∀ {l κ δ : ℝ}, 6 ≤ l → 0 < κ → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ActiveSupply (k^a) (k^b) l κ (δ/2) →
      (iidLaw linearLaw (k^a)).real
        {X | gridMinCount (k^b) X < c*gridOrder (k^a) (k^b)} ≤ δ

private theorem atPowers {a b : ℕ} (ha : a ≠ 0) (lo : a*3 ≤ b*4) (hi : b*10 ≤ a*19) :
    AtPowers a b := by
  intro l κ δ hl hκ hδ
  obtain ⟨c,hc,h⟩ := grid_min_lower_of_active hl hκ hδ
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun k : ℕ => k^a) atTop atTop := tendsto_pow_atTop ha
  filter_upwards [ht.eventually h,ht.eventually room_old,eventually_ge_atTop 1] with k hk room hk1
  refine hk (k^b) ?_ ?_
  · simp only [← pow_mul]
    exact pow_le_pow_right₀ hk1 lo
  · apply room
    simp only [← pow_mul]
    exact pow_le_pow_right₀ hk1 hi

example : AtPowers 9 8 := atPowers (by decide) (by decide) (by decide)
example : AtPowers 40 53 := atPowers (by decide) (by decide) (by decide)
example : AtPowers 3 4 := atPowers (by decide) (by decide) (by decide)
example : AtPowers 2 3 := atPowers (by decide) (by decide) (by decide)
example : AtPowers 10 19 := atPowers (by decide) (by decide) (by decide)

-- Exercise the visit reduction at n = k³, G = k⁴, including the order k^(8/5).
example : ∃ κ K L : ℝ, 0 < κ ∧ 1 ≤ K ∧ 1 ≤ L ∧ ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, FewVisits (k^3) (k^4) 32 κ K L (δ/4) →
      (iidLaw linearLaw (k^3)).real
        {X | gridMinCount (k^4) X < c*(k:ℝ)^(8/5:ℝ)} ≤ δ := by
  obtain ⟨κ,K,L,hκ,hK,hL,h⟩ := grid_min_lower_of_visits
  refine ⟨κ,K,L,hκ,hK,hL,?_⟩
  intro δ hδ
  obtain ⟨c,hc,hc'⟩ := h 32 le_rfl δ hδ
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun k : ℕ => k^3) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually hc',ht.eventually room_old,eventually_ge_atTop 1] with k hk room hk1 hv
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have eq : gridOrder (k^3) (k^4) = (k:ℝ)^(8/5:ℝ) := by
    unfold gridOrder
    push_cast
    rw [← Real.rpow_natCast_mul hk0.le,← Real.rpow_natCast_mul hk0.le,← Real.rpow_add hk0]
    norm_num
  rw [← eq]
  exact hk (k^4) (by simp only [← pow_mul]; exact pow_le_pow_right₀ hk1 (by decide))
    (room _ (by simp only [← pow_mul]; exact pow_le_pow_right₀ hk1 (by decide))) hv

#print axioms crossings_per_bin
#print axioms uniform_crossing_bound
#print axioms occupied_quadratic
#print axioms grid_order_quadratic
#check occupied_quadratic
#check grid_order_quadratic

-- Exact second transition, with the same constant for every failure probability.
example : ∃ c : ℝ, 0 < c ∧ WithHighProbability (fun n X =>
    ∀ B, GridMinimizer X (n^2) B → c*(n:ℝ)^(2/3:ℝ) ≤ occupied X B) := by
  obtain ⟨c,hc,h⟩ := occupied_quadratic (by norm_num : (0:ℝ)<1)
  exact ⟨c,hc,h.transfer (Eventually.of_forall fun n _ _ _ he => he (n^2) (by simp))⟩

example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c*(n:ℝ)^(2/3:ℝ) ≤ (∫ X, gridMinCount (n^2) X ∂iidLaw linearLaw n) ∧
    (∫ X, gridMaxCount (n^2) X ∂iidLaw linearLaw n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := grid_order_quadratic (by norm_num : (0:ℝ)<1)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨lo,_,up⟩ := hn (n^2) (by simp)
  exact ⟨lo,up⟩

-- Test the rounded upper endpoint without a visit or supply hypothesis.
example : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    c*(n:ℝ)^(97/150:ℝ) ≤
      (∫ X, gridMinCount ⌊(n:ℝ)^(19/10:ℝ)⌋₊ X ∂iidLaw linearLaw n) ∧
    (∫ X, gridMinCount ⌊(n:ℝ)^(19/10:ℝ)⌋₊ X ∂iidLaw linearLaw n) ≤
      D*(n:ℝ)^(97/150:ℝ) := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_powers
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with n hn
  simpa only [show (4/15:ℝ)+(19/10)/5 = 97/150 by norm_num] using
    hn (19/10) (by norm_num) le_rfl

#print axioms penalty_bounds
#print axioms grid_min_lower_join
#print axioms grid_order_join
#print axioms penalty_subpower
#print axioms grid_order_subpower
#check grid_order_join

-- Exercise a rounded power beyond the old endpoint.
example : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    c*(n:ℝ)^(997/1500:ℝ) ≤
      (∫ X, gridMinCount ⌊(n:ℝ)^(199/100:ℝ)⌋₊ X ∂iidLaw linearLaw n) ∧
    (∫ X, gridMinCount ⌊(n:ℝ)^(199/100:ℝ)⌋₊ X ∂iidLaw linearLaw n) ≤
      D*(n:ℝ)^(997/1500:ℝ) := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_below (by norm_num : (199/100:ℝ)<2)
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with n hn
  simpa only [show (4/15:ℝ)+(199/100)/5 = 997/1500 by norm_num] using
    hn (199/100) (by norm_num) le_rfl
