import MiddleCut.Sample

/-! # Example: f(x) = 3(1+x)²/7, where the blocks are equal

For this density f'²/f is constant. So all blocks have the same width, and the comparison is with
equal bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MiddleCut
open OracleCount GrownTree OracleCount.Information OracleCount.GeneralPilot

/-- The density 3(1+x)²/7. -/
def square (x : ℝ) : ℝ := 3/7*(1+x)^2

/-- The number of blocks. -/
def number (n : ℕ) : ℕ := ⌊((n:ℝ)/28)^(1/3:ℝ)⌋₊ + 1

theorem square_deriv (x : ℝ) : HasDerivAt square (6/7*(1+x)) x := by
  have := (((hasDerivAt_id x).const_add 1).pow 2).const_mul (3/7:ℝ)
  exact this.congr_deriv (by simp; ring)

theorem square_smooth : SmoothDensity square where
  smooth := ContDiff.contDiffOn (by unfold square; fun_prop)
  pos x hx := by have := hx.1; unfold square; positivity
  mass := by
    have h (x : ℝ) : HasDerivAt (fun x => (1+x)^3/7) (square x) x := by
      have := (((hasDerivAt_id x).const_add 1).pow 3).div_const (7:ℝ)
      exact this.congr_deriv (by unfold square; simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (Continuous.intervalIntegrable (by unfold square; fun_prop) _ _)]
    norm_num

theorem square_slope {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : slope square x = 6/7*(1+x) :=
  (square_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

theorem number_limit : Tendsto (fun n : ℕ => (n:ℝ)/(number n:ℝ)^3) atTop (𝓝 28) := by
  let t := fun n : ℕ => ((n:ℝ)/28)^(1/3:ℝ)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have cube (n : ℕ) : t n^3 = n/28 := by
    change (((n:ℝ)/28)^(1/3:ℝ))^3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h1 : Tendsto (fun n => (number n:ℝ)/t n) atTop (𝓝 1) := by
    have up : Tendsto (fun n => 1 + 1/t n) atTop (𝓝 1) := by simpa using (ht.const_div_atTop 1).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [ht.eventually_gt_atTop 0] with n hn
      rw [le_div_iff₀ hn, one_mul]; unfold number; push_cast; exact (Nat.lt_floor_add_one _).le
    · filter_upwards [ht.eventually_gt_atTop 0] with n hn
      rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne', one_mul]
      unfold number; push_cast; linarith [Nat.floor_le hn.le]
  have h2 := (h1.pow 3).inv₀ (by norm_num) |>.const_mul 28
  norm_num at h2
  refine h2.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  have hk : (0:ℝ) < number n := by unfold number; positivity
  have : (n:ℝ) = 28*t n^3 := by rw [cube]; ring
  rw [this]; field_simp

theorem square_blocks : Blocks square number (fun n i => (i:ℝ)/number n) where
  zero n := by simp
  one n := div_self (by unfold number; positivity)
  lt n i _ := by
    have hk : (0:ℝ) < number n := by unfold number; positivity
    gcongr; norm_num
  width ε hε := by
    have h := (number_limit.sub_const 28).abs
    rw [sub_self, abs_zero] at h
    filter_upwards [h.eventually_lt_const (show 0 < ε/4 by positivity)] with n hn i hi
    have hk : (0:ℝ) < number n := by unfold number; positivity
    have hx : (i:ℝ)/number n ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one hk]; exact_mod_cast hi.le⟩
    rw [square_slope hx]
    set x := (i:ℝ)/number n
    have w : ((i+1:ℕ):ℝ)/number n - x = 1/number n := by simp only [x]; push_cast; field_simp; ring
    have e : (n:ℝ)*(6/7*(1+x))^2*(((i+1:ℕ):ℝ)/number n - x)^3 - 48*square x = 36/49*(1+x)^2*((n:ℝ)/(number n:ℝ)^3 - 28) := by
      rw [w]; unfold square; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have : 36/49*(1+x)^2 ≤ 4 := by nlinarith [hx.1, hx.2]
    calc _ ≤ 4*(ε/4) := by gcongr
      _ = ε := by ring

/-- All hypotheses hold for f(x) = 3(1+x)²/7 and equal blocks, with the tolerance 1/(n+1) for the
gain n · gain. Such cuts exist for every sample (`nearBest_exists`). -/
theorem square_sample : ∀ᶠ n : ℕ in atTop, ∃ B : (Fin n → ℝ) → ℝ, Integrable B (sampleLaw square n) ∧
    3.001/3*baseline square*(n:ℝ)^(-(2/3):ℝ) ≤ ∫ X, B X ∂sampleLaw square n ∧
    ∀ (X : Fin n → ℝ) (c : ℕ → ℝ), (∀ i < number n, NearBest (1/((n:ℝ)+1)) X ((i:ℝ)/number n) (((i+1:ℕ):ℝ)/number n) (c i)) →
      ∀ P, Pruned (fun i => (i:ℝ)/number n) c 0 (number n) P → B X ≤ histLoss square X P :=
  middle_half_sample square_smooth (fun x hx => by
    rw [square_slope hx]; have := hx.1; positivity) square_blocks tendsto_one_div_add_atTop_nhds_zero_nat

/-- A cut within any positive tolerance of the largest gain always exists. -/
theorem nearBest_exists {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ) :
    ∃ c, NearBest δ X l r c := by
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set I := Icc (l+(r-l)/4) (l+3*(r-l)/4)
  have ne : I.Nonempty := nonempty_Icc.mpr (by linarith)
  have m (a b : ℝ) : sampleMass X a b^2 ≤ 1 := by
    have h1 : sampleMass X a b ≤ 1 := by
      unfold sampleMass
      rw [div_le_one n0]
      calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = n := by simp
    have h0 : 0 ≤ sampleMass X a b := by unfold sampleMass; positivity
    nlinarith
  have bdd : BddAbove (gain X l r '' I) := by
    refine ⟨1/((r-l)/4) + 1/((r-l)/4), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 : sampleMass X l u^2/(u-l) ≤ 1/((r-l)/4) := div_le_div₀ zero_le_one (m _ _) (by linarith) (by linarith [hu.1])
    have h2 : sampleMass X u r^2/(r-u) ≤ 1/((r-l)/4) := div_le_div₀ zero_le_one (m _ _) (by linarith) (by linarith [hu.2])
    have h3 : 0 ≤ sampleMass X l r^2/(r-l) := by positivity
    unfold gain; linarith
  obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := exists_lt_of_lt_csSup (ne.image (gain X l r)) (sub_lt_self (sSup (gain X l r '' I)) (show 0 < δ/n by positivity))
  exact ⟨c, hc, fun u hu => by linarith [le_csSup bdd (mem_image_of_mem _ hu)]⟩

end MiddleCut
