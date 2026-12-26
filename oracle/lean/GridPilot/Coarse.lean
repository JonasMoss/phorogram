module

public import GridPilot.Sites

/-! # Coarser grids: G → ∞ and G³/n → 0

At a point where f has slope a ≠ 0 the slope beats the count errors at every scale, so the site is a
knot with probability tending to one, for every target near which it is tame. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f f' : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {x a : ℝ}

theorem opt_le_singles (c : ℕ → ℕ → ℝ) (m : ℕ) : opt c m ≤ ∑ i ∈ Finset.range m, c i (i+1) := by
  induction m with
  | zero => simp [opt_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [opt_le c (Nat.lt_succ_self m)]

/-- The histogram of all cells bounds the least loss. -/
theorem gridLoss_mean_le (hD : Dens f f') (hn : 0 < n) {G : ℕ} (hG : 0 < G) :
    ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n ≤
      (2 + ∫ x in (0:ℝ)..1, f' x ^ 2) * (1/(G:ℝ)^2 + G/n) := by
  have := hD.prob
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hS := energy_nonneg f'
  set I := ∫ x in (0:ℝ)..1, f' x ^ 2 with hI
  have hw (i : ℕ) : gp G (i+1) - gp G i = 1/G := by unfold gp; push_cast; ring
  have hcell (i : ℕ) (hi : i ∈ Finset.range G) := hD.mass_var hn (gp_nonneg G i)
    ((gp_le hG).2 (Nat.le_succ i)) ((gp_le_one hG).2 (Nat.succ_le_iff.2 (Finset.mem_range.1 hi)))
  have h1 (X : Fin n → ℝ) : gridLoss f X G ≤ ∑ i ∈ Finset.range G,
      ((1/(G:ℝ))^2 * (∫ x in gp G i..gp G (i+1), f' x ^ 2) +
        massErr f X (gp G i) (gp G (i+1)) ^ 2 * G) := by
    obtain ⟨C, hC, hl⟩ := chain_patch (k := 0) f X hG G (by omega)
    rw [pt_grid] at hC
    simp only [Nat.cast_zero, zero_div, zero_add] at hC hl
    rw [div_self hG'.ne'] at hC
    have hP : PartitionOn (OnGrid G) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
    have h2 := gridLoss_le f X hP
    rw [hP.histLoss_cont X hD.cont] at h2
    have h3 := opt_le_singles (cellCost f X 0 (1/G)) G
    rw [← hl] at h3
    have h4 : ∑ i ∈ Finset.range G, cellCost f X 0 (1/G) i (i+1) =
        n * ∑ i ∈ Finset.range G, binLossOf f X (gp G i) (gp G (i+1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := cost_gp f X G 0 i (i+1)
      simpa only [gp_zero, zero_add] using this
    rw [h4] at h3
    refine h2.trans ((le_of_mul_le_mul_left h3 hn').trans (Finset.sum_le_sum fun i _ => ?_))
    refine (hD.loss_le ((gp_lt hG).2 (Nat.lt_succ_self i))).trans_eq ?_
    rw [hw]; field_simp
  have hint (i) (hi : i ∈ Finset.range G) : Integrable (fun X : Fin n → ℝ =>
      (1/(G:ℝ))^2 * (∫ x in gp G i..gp G (i+1), f' x ^ 2) +
        massErr f X (gp G i) (gp G (i+1)) ^ 2 * G) (iidLaw (densLaw f) n) :=
    (integrable_const _).add ((hcell i hi).1.mul_const _)
  refine (integral_mono (integrable_gridLoss hD hn hG) (integrable_finsetSum _ hint) h1).trans ?_
  rw [integral_finsetSum _ hint]
  have h5 (i) (hi : i ∈ Finset.range G) : ∫ X : Fin n → ℝ,
      ((1/(G:ℝ))^2 * (∫ x in gp G i..gp G (i+1), f' x ^ 2) +
        massErr f X (gp G i) (gp G (i+1)) ^ 2 * G) ∂iidLaw (densLaw f) n ≤
      (1/(G:ℝ))^2 * (∫ x in gp G i..gp G (i+1), f' x ^ 2) + (2+I)/n := by
    rw [integral_add (integrable_const _) ((hcell i hi).1.mul_const _), integral_const,
      probReal_univ, one_smul, integral_mul_const]
    have h6 := dens_mass_le hD (gp_nonneg G i) ((gp_le hG).2 (Nat.le_succ i))
      ((gp_le_one hG).2 (Nat.succ_le_iff.2 (Finset.mem_range.1 hi)))
    rw [hw] at h6
    have h7 := mul_le_mul_of_nonneg_right ((hcell i hi).2.trans
      (div_le_div_of_nonneg_right h6 hn'.le)) hG'.le
    have h8 : (2+I)*(1/G)/n*G = (2+I)/n := by field_simp
    linarith
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    intervalIntegral.sum_integral_adjacent_intervals (a := gp G) (fun i _ => hD.sq _ _),
    gp_zero, gp_self hG, nsmul_eq_mul, ← hI]
  have : 0 ≤ (1/(G:ℝ))^2 := by positivity
  have e : (2+I)*(1/(G:ℝ)^2 + G/n) = (1/(G:ℝ))^2*I + G*((2+I)/n) + 2*(1/(G:ℝ))^2 := by ring
  rw [e]; linarith

section coarse
variable (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
include hG

theorem coarse_pos : ∀ᶠ n in atTop, 0 < G n :=
  (hG.eventually_gt_atTop 0).mono fun n h => by exact_mod_cast h

theorem gridLoss_small (hD : Dens f f') (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ X, gridLoss f X (G n) ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1/(G n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hG)
  have h2 := (h1.add hG1).const_mul (2 + ∫ x in (0:ℝ)..1, f' x ^ 2)
  rw [add_zero, mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X =>
    gridLoss_nonneg f X (G n)) ?_ h2
  filter_upwards [coarse_pos hG, eventually_gt_atTop 0] with n h3 hn
  exact gridLoss_mean_le hD hn h3

/-- G/n → 0 if G³/n → 0. -/
theorem coarse_div (hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hG3
  filter_upwards [hG.eventually_ge_atTop 1] with n h
  have : (G n:ℝ) ≤ (G n:ℝ)^3 := le_self_pow₀ h (by norm_num)
  gcongr

/-- The cell at x is empty with probability tending to zero, on every grid with G/n → 0. -/
theorem empty_small (hD : Dens f f') (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0))
    (hx : x ∈ Ioo (0:ℝ) 1) (hf : 0 < f x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real {X | ¬ 0 < sampleMass X (gp (G n) ⌊(G n:ℝ)*x⌋₊)
      (gp (G n) (⌊(G n:ℝ)*x⌋₊+1))} < ε := by
  have := hD.prob
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
    (hD.cont.continuousAt.eventually_const_lt (show f x / 2 < f x by linarith))
  have h3 := (hG1.const_mul (2/f x)).eventually_lt_const (show 2/f x * 0 < ε by simpa using hε)
  filter_upwards [coarse_pos hG, hG.eventually_gt_atTop (1/δ), hG.eventually_ge_atTop (1/(1-x)), h3,
    eventually_gt_atTop 0] with n h4 h7 h6 h8 hn
  have hG' : (0:ℝ) < G n := by exact_mod_cast h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨n1, n2⟩ := site_near h4 hx.1.le
  set i := ⌊(G n:ℝ)*x⌋₊
  have hw : gp (G n) (i+1) = gp (G n) i + 1/G n := by unfold gp; push_cast; ring
  have hlt : gp (G n) i < gp (G n) (i+1) := (gp_lt h4).2 (Nat.lt_succ_self i)
  have h9 : 1/(G n:ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at h7; rw [div_lt_iff₀ hG']; linarith
  have h6' : gp (G n) (i+1) ≤ 1 := by
    have : 1/(G n:ℝ) ≤ 1-x := by
      have := sub_pos.2 hx.2
      rw [div_le_iff₀ this] at h6; rw [div_le_iff₀ hG']; linarith
    linarith
  set p := prim f (gp (G n) (i+1)) - prim f (gp (G n) i) with hp
  have hpl : f x / 2 / G n ≤ p := by
    have h10 : ∫ _ in gp (G n) i..gp (G n) (i+1), f x / 2 ≤
        ∫ y in gp (G n) i..gp (G n) (i+1), f y :=
      intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
        (hD.cont.intervalIntegrable _ _) fun y hy => (h1 (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).le
    rw [intervalIntegral.integral_const, ← prim_sub hD.cont, smul_eq_mul, hw, add_sub_cancel_left]
      at h10
    rw [hp, hw]
    exact le_trans (le_of_eq (by ring)) h10
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpl
  obtain ⟨hi, hv⟩ := hD.mass_var hn (gp_nonneg _ _) hlt.le h6'
  have h11 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) hi (p^2)
  have hsub : {X : Fin n → ℝ | ¬ 0 < sampleMass X (gp (G n) i) (gp (G n) (i+1))} ⊆
      {X | p^2 ≤ massErr f X (gp (G n) i) (gp (G n) (i+1)) ^ 2} := by
    intro X hX
    have h12 := le_antisymm (not_lt.1 hX) (sampleMass_mem X _ _).1
    rw [mem_ofPred_eq, massErr, h12]
    exact le_of_eq (by rw [hp]; ring)
  refine (measureReal_mono hsub).trans_lt (lt_of_le_of_lt ?_ h8)
  have h13 := (le_div_iff₀' (by positivity)).2 (h11.trans hv)
  refine h13.trans ?_
  calc p/n/p^2 = 1/n * (1/p) := by field_simp
    _ ≤ 1/n * (1/(f x/2/G n)) := by gcongr
    _ = 2/f x * (G n/n) := by field_simp

/-- **On coarse grids every point with nonzero slope gives a knot.** -/
theorem coarse_yes (hD : Dens f f') (hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3/n) atTop (𝓝 0))
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f a x) (ha : a ≠ 0) (M : ℕ) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      (Yes f M k n (G n) ⌊(G n:ℝ)*x⌋₊)ᶜ ≤ ε := by
  intro ε hε
  have := hD.prob
  obtain ⟨ρ, β, hL⟩ := exists_local hD.cont hx hd ha
  have hρ := hL.pos
  obtain ⟨η, hη, hηβ⟩ := exists_level hL.cost
  have ha' := abs_pos.2 ha
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (32/|a|)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1/η)
  refine ⟨max (max k₁ k₂) 1, fun k hk => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  obtain ⟨⟨hk3, hk4⟩, hk0⟩ := hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hka : 1/(k:ℝ) ≤ |a|/32 := by
    have h3 : (k₁:ℝ) ≤ k := by exact_mod_cast hk3
    rw [div_lt_iff₀ ha'] at hk₁
    rw [div_le_div_iff₀ hk' (by norm_num)]
    nlinarith
  have hkη : 1/(k:ℝ) ≤ η := by
    have h3 : (k₂:ℝ) ≤ k := by exact_mod_cast hk4
    rw [div_lt_iff₀ hη] at hk₂
    rw [div_le_iff₀ hk']
    nlinarith
  have hc := ((hG3.const_mul (12 * (2 + ∫ x in (0:ℝ)..1, f' x ^ 2))).div_const ((|a|/16)^2))
  rw [mul_zero, zero_div] at hc
  filter_upwards [coarse_pos hG, eventually_gt_atTop 0, hG.eventually_ge_atTop (8/ρ),
    hc.eventually_le_const (half_pos hε),
    loss_event hD (coarse_pos hG) (gridLoss_small hG hD (coarse_div hG hG3)) hη (half_pos hε)]
    with n hGn hn g1 g2 g3
  have hG' : (0:ℝ) < G n := by exact_mod_cast hGn
  rw [div_le_iff₀ hρ] at g1
  set i₀ := ⌊(G n:ℝ)*x⌋₊ with hi₀
  let J := ⌊ρ * G n⌋₊
  have hJ : (J:ℝ) ≤ ρ * G n := Nat.floor_le (by positivity)
  have hi : (i₀:ℝ) ≤ G n * x := Nat.floor_le (mul_nonneg hG'.le hx.1.le)
  have hi' : G n * x < i₀ + 1 := Nat.lt_floor_add_one _
  have s1 : 1 + J ≤ i₀ := by
    have := hL.left
    have : (1:ℝ) + J ≤ i₀ := by nlinarith
    exact_mod_cast this
  have s2 : i₀ + 1 + J ≤ G n := by
    have := hL.right
    have : (i₀:ℝ) + 1 + J ≤ G n := by nlinarith
    exact_mod_cast this
  let BC : Set (Fin n → ℝ) :=
    {X | ∃ e ∈ Finset.Icc (i₀-1) (i₀+1), ¬ GridGeneral.Calm f X (|a|/16) (G n) J (1^2) e}
  let BL : Set (Fin n → ℝ) := {X | ¬ gridLoss f X (G n) ≤ η^2}
  have hsub : (Yes f M k n (G n) i₀)ᶜ ⊆ BC ∪ BL := by
    intro X hX
    by_contra hne
    simp only [mem_union, not_or] at hne
    obtain ⟨hX1, hX2⟩ := hne
    refine hX fun g B hg hB hT => ?_
    by_contra hK
    obtain ⟨i, j, c3, c4, -, hb⟩ := straddle_bin hGn hB.1 hK
    simp only [BC, BL, mem_ofPred_eq, not_exists, not_and, not_not] at hX1 hX2
    have hC := hX1 i₀ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have c5 : |gp (G n) i₀ - x| ≤ ((1:ℕ):ℝ)/G n := by
      obtain ⟨d1, d2⟩ := site_near hGn hx.1.le
      have : 0 < 1/(G n:ℝ) := by positivity
      rw [Nat.cast_one, abs_le]; constructor <;> linarith
    have c6 : ((1:ℕ):ℝ)/G n ≤ ρ/4 := by
      rw [div_le_div_iff₀ hG' (by norm_num)]; push_cast; linarith
    have := short_bin hD.cont hn hGn hL ha hg hB hT hk0 hka hkη hηβ hX2 c5 c6 hC (by omega)
      (by omega) hb c3 c4
    omega
  have p1 := calm_prob hD hn hGn (show 0 < |a|/16 by positivity) le_rfl s1 s2
  rw [Nat.cast_one, div_one, mul_one] at p1
  replace p1 : (iidLaw (densLaw f) n).real BC ≤ _ := p1
  replace g3 : (iidLaw (densLaw f) n).real BL ≤ _ := g3
  have h10 := (measureReal_mono (μ := iidLaw (densLaw f) n) hsub).trans (measureReal_union_le _ _)
  linarith

end coarse

end OracleCount.GridPilot
