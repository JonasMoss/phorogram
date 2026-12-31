import RmgGap.Trade

/-! # Rates of the error terms -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad.Growth
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

variable {W : ℝ}

theorem log_rate : Bound (fun n => log n) 0 1 := by simpa using logPower 1

theorem log_inv_rate : Bound (fun n : ℕ => (log n)⁻¹) 0 (-1) := by simpa using invLogPower 1

theorem center_rate : Bound Pair.center 0 1 := by
  refine (log_rate.scale (2/3)).rewrite (Eventually.of_forall fun n => ?_)
  unfold Pair.center; ring

theorem center_inv : Bound (fun n => (Pair.center n)⁻¹) 0 (-1) := by
  refine (log_inv_rate.scale (3/2)).rewrite (Eventually.of_forall fun n => ?_)
  unfold Pair.center; rw [mul_div_right_comm, mul_inv]; norm_num

theorem double_rate {a : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) (ha : Bound a 0 p)
    (h1 : ∀ᶠ n in atTop, 1 ≤ a n) : Bound (fun n => double (a n)) 0 (p + p/16) := by
  have h2 := (((ha.scale 100).pow (a := 1/16) (by norm_num)).scale 16)
  have h3 : Bound (fun n => 1 + 16*(100*a n)^(1/16:ℝ)) 0 (p/16) :=
    ((Growth.const 1).fit (by right; constructor <;> linarith)).add (h2.fit (by
      right; constructor <;> linarith))
  refine Bound.smaller (((ha.scale 20).mul h3).fit (by right; constructor <;> linarith)) ?_
  filter_upwards [h1] with n h
  refine ⟨double_nonneg h, ?_⟩
  have := log_le_rpow_div (show 0 ≤ 100*a n by linarith) (show (0:ℝ) < 1/16 by norm_num)
  unfold double
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem swell_rate : Bound swell 0 (1/8) := level_small.scale 2304

theorem quiet_rate : Bound quiet 0 (3/4) := by
  have h : ∀ᶠ n in atTop, 1 ≤ swell n := by
    filter_upwards [LongGrid.fine] with n h
    unfold swell; linarith [h.one]
  exact ((((double_rate (by norm_num) swell_rate h).fit (by norm_num)).add
    (swell_rate.fit (by norm_num))).add (log_rpow (3/4))).add
      ((Growth.const 2).fit (by norm_num))

theorem loud_rate : Bound loud 0 (17/16) :=
  (((double_rate zero_le_one Growth.level (by
    filter_upwards [sizes] with n h using h.level.1)).fit (by norm_num)).add
      (Growth.level.fit (by norm_num))).add ((Growth.const 1).fit (by norm_num))

theorem drift_rate (hW : 1 ≤ W) : Bound (fun n => drift n W) (1/3) (2/3) :=
  (Growth.err (Growth.path hW) (by norm_num)).fit (by norm_num)

theorem crude_rate (hW : 1 ≤ W) : Bound (fun n => crude n W) 0 2 := by
  have r := radius_rate hW
  have a := ((drift_rate hW).scale 4).mul r
  have b : Bound (fun n : ℕ => 2*(n:ℝ)*Strip.radius n W^3) 0 1 := by
    refine (((Growth.sample.scale 2).mul (r.mul r.sq)).fit (by norm_num)).rewrite
      (Eventually.of_forall fun n => by ring)
  exact ((loud_rate.fit (by norm_num)).add (a.fit (by norm_num))).add (b.fit (by norm_num))

theorem long_rate : Bound longWidth (-(1/3)) (1/3-8) := by
  refine (((Growth.cell 1).mul (invLogPower 8)).scale (1/2)).rewrite
    (Eventually.of_forall fun n => ?_) |>.fit (by norm_num)
  unfold longWidth; field_simp

theorem mesh_rate : Bound LongGrid.mesh (-(1/3)) (1/3-14) := by
  refine ((long_rate.mul (invLogPower 6)).rewrite
    (Eventually.of_forall fun n => ?_)).fit (by norm_num)
  unfold LongGrid.mesh; rfl

theorem slack_rate (hW : 1 ≤ W) (M : ℝ) :
    Bound (fun n => 24*(M*scale n*longWidth n) + Strip.radius n W^2) 0 (-7) :=
  ((((scale_bound.scale M).mul long_rate).scale 24).fit (by norm_num)).add
    ((radius_rate hW).sq.fit (by norm_num))

theorem tame (hW : 1 ≤ W) : ∀ᶠ n : ℕ in atTop, Tame n W := by
  have r := radius_rate hW
  have d := drift_rate hW
  have a : Bound (fun n : ℕ => 4*Strip.radius n W*(16*√(LongGrid.level n*(n*longWidth n))) +
      8*LongGrid.mesh n*drift n W) 0 (-1) := by
    refine Bound.add ?_ ?_
    · exact ((r.scale 4).mul ((level_small.mul (Growth.sample.mul long_rate)).sqrt.scale 16)).fit
        (by norm_num)
    · exact ((mesh_rate.scale 8).mul d).fit (by norm_num)
  have b : Bound (fun n : ℕ => 4*drift n W*(4*longWidth n) + 2*n*(4*longWidth n)^3) 0 (-1) := by
    refine Bound.add (((d.scale 4).mul (long_rate.scale 4)).fit (by norm_num)) ?_
    have l := long_rate.scale 4
    exact (((Growth.sample.scale 2).mul (l.mul l.sq)).fit (by norm_num)).rewrite
      (Eventually.of_forall fun n => by ring)
  filter_upwards [LongGrid.fine, (a.vanish (by norm_num)).eventually (ge_mem_nhds zero_lt_one),
    (b.vanish (by norm_num)).eventually (ge_mem_nhds zero_lt_one)] with n h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The multiplier for the gain in `good_trade`. -/
def weight (n : ℕ) (ε : ℝ) := loud n^2/(3*(ε*Pair.center n)*Pair.center n)

theorem weight_rate (ε : ℝ) : Bound (fun n => 1 + weight n ε) 0 (1/8) := by
  refine ((Growth.const 1).fit (by norm_num)).add ?_
  refine (((loud_rate.sq.mul center_inv.sq).scale (1/(3*ε))).rewrite
    (Eventually.of_forall fun n => ?_)).fit (by norm_num)
  unfold weight; field_simp

/-- A bound for all error terms of one row, divided by k x. -/
def total (n : ℕ) (W ε c M C : ℝ) :=
  (1 + weight n ε)*((quiet n + 160*log (log n))*(Pair.center n)⁻¹ +
    (4*few n+2)*crude n W*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹) +
    (24*(M*scale n*longWidth n) + Strip.radius n W^2)*(1+(c^3)⁻¹)) +
  (1 + weight n ε)*((4*crude n W*(Pair.center n)⁻¹ + 4*(c^3)⁻¹)*((log n)^4)⁻¹) +
  (1 + weight n ε)*(C*(2*H n*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹) + (c^3)⁻¹*(n:ℝ)⁻¹)) +
  (1 + weight n ε)*(9*(c^3)⁻¹*(c⁻¹*(scale n)⁻¹)^2 +
    root n*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹))

theorem total_zero (hW : 1 ≤ W) (ε c M C : ℝ) :
    Tendsto (fun n => total n W ε c M C) atTop (𝓝 0) := by
  have w := weight_rate ε
  have s := invScale.scale c⁻¹
  have sx := s.mul center_inv
  have hl : Bound (fun n : ℕ => 160*log (log n)) 0 (3/4) := by
    refine ((level_small.scale (160/48)).rewrite (Eventually.of_forall fun n => ?_)).fit
      (by norm_num)
    unfold LongGrid.level; ring
  have hf : Bound (fun n => 4*few n + 2) (1/3) (-10) := by
    refine Bound.add ((((scale_bound.mul (invLogPower 10)).scale 4).rewrite
      (Eventually.of_forall fun n => ?_)).fit (by norm_num)) ((Growth.const 2).fit (by norm_num))
    unfold few; rfl
  have hH : Bound H 0 1 := ((Growth.const 2).fit (by norm_num)).add log_rate
  have hr : Bound root (1/3) 0 := by
    refine (monoBound (1/3) 0).rewrite (Eventually.of_forall fun n => ?_)
    simp only [mon, root, rpow_zero, mul_one]
  have t1 : Bound (fun n : ℕ => (quiet n + 160*log (log n))*(Pair.center n)⁻¹ +
      (4*few n+2)*crude n W*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹) +
      (24*(M*scale n*longWidth n) + Strip.radius n W^2)*(1+(c^3)⁻¹)) 0 (-(1/4)) := by
    refine Bound.add (Bound.add ?_ ?_) ?_
    · exact ((quiet_rate.add hl).mul center_inv).fit (by norm_num)
    · exact ((hf.mul (crude_rate hW)).mul sx).fit (by norm_num)
    · exact ((slack_rate hW M).mul (Growth.const _)).fit (by norm_num)
  have t2 : Bound (fun n : ℕ => (4*crude n W*(Pair.center n)⁻¹ + 4*(c^3)⁻¹)*((log n)^4)⁻¹)
      0 (-(1/4)) :=
    (((((crude_rate hW).scale 4).mul center_inv).fit (by norm_num) |>.add
      ((Growth.const _).fit (r := 0) (s := 1) (by norm_num))).mul (invLogPower 4)).fit
        (by norm_num)
  have t3 : Bound (fun n : ℕ => C*(2*H n*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹) +
      (c^3)⁻¹*(n:ℝ)⁻¹)) 0 (-(1/4)) :=
    ((((hH.scale 2).mul sx).fit (by norm_num)).add
      ((Growth.invSample.scale _).fit (by norm_num))).scale C
  have t4 : Bound (fun n : ℕ => 9*(c^3)⁻¹*(c⁻¹*(scale n)⁻¹)^2 +
      root n*((c⁻¹*(scale n)⁻¹)*(Pair.center n)⁻¹)) 0 (-(1/4)) :=
    ((s.sq.scale _).fit (by norm_num)).add ((hr.mul sx).fit (by norm_num))
  have := (((w.mul t1).add (w.mul t2)).add (w.mul t3)).add (w.mul t4)
  exact Bound.vanish this (by norm_num)

end OracleCount.RmgGap
