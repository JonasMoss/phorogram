import SharpRisk

/-! Audit of the sharp risk theorems. Run with `lake env lean oracle/lean/SharpRiskCheck.lean`. -/

open OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot MeasureTheory Set Filter
open scoped Topology

#print axioms modelRisk_near
#print axioms modelRisk_ge
#print axioms block_compare
#print axioms block_errors
#print axioms average_limit
#print axioms oracle_upper
#print axioms oracle_lower
#print axioms linear_lower
#print axioms sharpC_pos
#print axioms sharp_oracle_risk
#print axioms pilot_sharp_risk
#print axioms data_driven_sharp
#print axioms grid_sharp_risk
#print axioms grid_pilot_sharp
#print axioms few_bins_sharp
#print axioms binsNeeded_small
#print axioms optimal_and_sufficient
#print axioms knots_uniform
#print axioms any_knots
#print axioms any_knots_sharp
#print axioms any_knots_data
#print axioms fine_lattice
#check @sharp_oracle_risk
#check @grid_sharp_risk
#check @few_bins_sharp
#check @optimal_and_sufficient
#check @knots_uniform
#check @any_knots
#check @any_knots_sharp
#check @pilot_sharp_risk
#check @data_driven_sharp

/-- The definition of the loss is the integrated squared error of the histogram. -/
example (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2 := rfl

/-- The linear density: the limit is C ∫ (1/2+x)^{2/3}. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss density X ∂sampleLaw density n)
    atTop (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ))) := by
  have h := oracle_tendsto density_h1
  have hd : deriv density = fun _ => 1 :=
    funext fun x => ((hasDerivAt_id' x).const_add (1/2:ℝ)).deriv
  simpa [hd, density] using h

/-- The uniform density: the scaled risk tends to zero. -/
example (h : H1Density fun _ => 1) : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, oracleLoss (fun _ => 1) X ∂sampleLaw (fun _ => 1) n) atTop (𝓝 0) := by
  simpa using oracle_tendsto h

/-- A grid with n^{2/5} cells, far fewer than the n^{2/3} bins of an exact minimizer, is fine enough. -/
example {f : ℝ → ℝ} (h : H1Density f) : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, gridLoss f X ⌈(n:ℝ)^(2/5:ℝ)⌉₊ ∂sampleLaw f n) atTop
    (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  refine grid_sharp_risk h (tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, le_div_iff₀ (by positivity), ← Real.rpow_add hn']
  norm_num
  exact Nat.le_ceil _

/-- A grid with origin and spacing computed from the sample, with the observations as extra knots. -/
example {n : ℕ} (a s : (Fin n → ℝ) → ℝ) (d : ℝ) (h0 : ∀ X, 0 < s X) (h1 : ∀ X, s X ≤ d)
    (X : Fin n → ℝ) :
    FineKnots (({0, 1} ∪ Set.range fun k : ℤ => a X + k * s X) ∪ Set.range X) d :=
  (fine_lattice (a X) (h0 X) (h1 X)).mono Set.subset_union_left

/-- The cost of a partition is the sum over its bins of length³/12 and (ΔW)²/length. -/
example (δ : ℝ) (g : ℕ → ℝ) (i k m : ℕ) : total (biasCost δ) i [k] m + total (noiseCost δ g) i [k] m =
    ((((k:ℝ) - i) * δ)^3 / 12 + (((m:ℝ) - k) * δ)^3 / 12) +
      ((∑ l ∈ Finset.Ico i k, √δ * g l)^2 / (((k:ℝ) - i) * δ) +
        (∑ l ∈ Finset.Ico k m, √δ * g l)^2 / (((m:ℝ) - k) * δ)) := rfl

#check @cost_shares
#print axioms cost_shares
#print axioms best_shares
