module

public import SquareRisk.Lower.Compare

/-! # The sum over the good blocks

As `RoughRisk.Lower.Sum`, for a density without a bound. Good blocks are light, so the count errors
are needed and bounded there only. In the other blocks the errors are set to 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Lower
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f : ℝ → ℝ} {S R θ ε η : ℝ} {n N T k : ℕ}

/-- The best loss is integrable, since f² is. -/
theorem oracle_integrable (h : SDens f) (n : ℕ) :
    Integrable (oracleLoss f) (iidLaw (densLaw f) n) := by
  have := h.prob
  have hi : IntervalIntegrable (fun x => 2 + 2 * f x ^ 2) volume 0 1 :=
    intervalIntegrable_const.add ((h.sq 0 1).const_mul 2)
  refine .of_bound (measurable_oracleLoss_memLp h.memLp n).aestronglyMeasurable
    (∫ x in (0:ℝ)..1, (2 + 2 * f x ^ 2)) (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (oracleLoss_nonneg f X)]
  refine (oracleLoss_le f X (unit_partition (G := 1) (by decide)).free).trans ?_
  have hs : |sampleMass X 0 1| ≤ 1 := by
    rw [sampleMass_card, abs_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ n.cast_nonneg
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  refine intervalIntegral.integral_mono_on zero_le_one
    (h.hist_sq X _ le_rfl zero_le_one le_rfl) hi fun x _ => ?_
  have h1 : |histogram X {(0,1)} x| ≤ 1 := by
    simp only [histogram, Finset.sum_singleton, sampleHeight, sub_zero, div_one, indicator_apply]
    split_ifs <;> simp [hs]
  have h2 := (sq_le_one_iff_abs_le_one _).mpr h1
  change (histogram X {(0,1)} x - f x)^2 ≤ _
  nlinarith [sq_nonneg (histogram X {(0,1)} x + f x)]

/-- The best loss is at least the sum of the mesh optima over the good blocks, up to the errors. -/
theorem sq_sum (h : SDens f) (hS : 0 ≤ S) (hn : 0 < n) (hT : 5 ≤ T) (hk : 0 < k) (hN2 : 2 ≤ N)
    (hN : 3*S < N) (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k)
    {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {ω ρ : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J)
    (hρ : ∀ J < N, 0 ≤ ρ J)
    (hb : ∀ J < N, NearSq f N J R S θ → BlockBounds f X N T k J (ω J) (ρ J)) :
    ∑ J ∈ Finset.range N, (if NearSq f N J R S θ then blockOpt f X N (T*k) J else 0) ≤
      (1+8*ε) * (n * oracleLoss f X) + 4*(8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J) +
        4 * (∑ J ∈ Finset.range N, ρ J) + goodErr T R θ ε η * n/(N:ℝ)^2 := by
  have hN0 : 0 < N := by omega
  have : Nonempty {C : Bins // FreePartition C} :=
    ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_assoc (1+8*ε), add_assoc, add_assoc]
  refine le_mul_iInf (by positivity) fun B => ?_
  have h1 := good_sum (L := histLoss f X B) hN0 hε hε1 hη0 hω hρ
    (fun J => intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith)
      fun _ => sq_nonneg _) (sum_blocks hN0 (h.hist_sq X B le_rfl zero_le_one le_rfl)).le
    fun J hJ (hL : NearSq f N J R S θ) => sq_compare h hL hS hn
      hX B.property hT hk hJ hN2 hN (hb J hJ hL) hε hε1 hη0 hη hkη
  linarith

/-- **The comparison in expectation.** -/
theorem sq_mean : ∃ W : ℝ, 1 ≤ W ∧ ∀ {f : ℝ → ℝ}, SDens f →
    ∀ (T k : ℕ) (R S θ ε η K : ℝ), 5 ≤ T → 0 < k → 0 ≤ S → 0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 →
      1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), (if NearSq f (blocks T n) J R S θ then
          min (blockRisk f n (blocks T n) (T*k) J) K else 0) ≤
        (1+8*ε) * (n * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) +
        (4*(8*T/(ε*η^2)) * (blocks T n * (√(W*T*k) * ((S+1)/k + (blocks T n:ℝ)*T/n))) +
        blocks T n * (4*(16*√W) * (3*(S+1)*√T + 2*((blocks T n:ℝ)*T/n))) +
        goodErr T R θ ε η * n/(blocks T n:ℝ)^2) := by
  obtain ⟨W, hW, hw⟩ := window_pairs
  refine ⟨W, hW, fun {f} h T k R S θ ε η K hT hk hS hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := h.prob
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT0)
  filter_upwards [eventually_ge_atTop 2, hNt.eventually_ge_atTop (2*(S+1)),
    hNt.eventually_gt_atTop (3*S), (blocks_atTop hT0).eventually_ge_atTop 2,
    hNt.eventually_ge_atTop √(θ^2*(T*k))] with n hn2 hN1 hN3 hN2 hN4
  have hn : 0 < n := by omega
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  have hθN : θ^2*(T*k) ≤ (N:ℝ)^2 := (Real.sqrt_le_left (by positivity)).mp hN4
  have h1 : ∀ J < N, ∃ ω ρ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ ρ X) ∧
      Integrable ω (iidLaw (densLaw f) n) ∧ Integrable ρ (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, NearSq f N J R S θ → BlockBounds f X N T k J (ω X) (ρ X)) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤ √(W*T*k) * ((S+1)/k + (N:ℝ)*T/n) ∧
      (∫ X, ρ X ∂iidLaw (densLaw f) n) ≤ 16*√W * (3*(S+1)*√T + 2*((N:ℝ)*T/n)) := fun J hJ => by
    by_cases hL : NearSq f N J R S θ
    · obtain ⟨ω, ρ, a1, a2, a3, a4, a5, a6⟩ := block_errors_at (k := k) hw (by linarith) h
        (near_light h hL hS (by omega) hT0 hk hθN) hn2 hJ hN1 hT0 hk
      exact ⟨ω, ρ, a1, a2, a3, a4, a5.mono fun X hX _ => hX, a6⟩
    · refine ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, integrable_zero _ _ _, integrable_zero _ _ _,
        ae_of_all _ fun X hX => absurd hX hL, ?_, ?_⟩ <;>
        simp only [Pi.zero_apply, integral_zero] <;> positivity
  choose! ω ρ hω hρ hωi hρi hb hωe hρe using h1
  set P := iidLaw (densLaw f) n
  let U (J : ℕ) (X : Fin n → ℝ) : ℝ :=
    if NearSq f N J R S θ then blockOpt f X N (T*k) J else 0
  have hU : ∀ J ∈ Finset.range N, Integrable (U J) P := fun J hJ => by
    by_cases hL : NearSq f N J R S θ
    · simp only [U, hL]; exact h.opt_integrable hn hm (Finset.mem_range.mp hJ)
    · simp only [U, hL, ite_false]; exact integrable_zero _ _ _
  have hUe (J : ℕ) : (if NearSq f N J R S θ then min (blockRisk f n N (T*k) J) K else 0) ≤
      ∫ X, U J X ∂P := by
    by_cases hL : NearSq f N J R S θ
    · simp only [U, ite_eq_left hL]; exact min_le_left _ _
    · simp only [U, ite_eq_right hL, integral_zero, le_refl]
  have hb' : ∀ᵐ Y ∂P, ∀ J < N, NearSq f N J R S θ →
      BlockBounds f Y N T k J (ω J Y) (ρ J Y) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let A := 4*(8*(T:ℝ)/(ε*η^2))
  have hA0 : 0 ≤ A := by positivity
  let c := goodErr T R θ ε η * n/(N:ℝ)^2
  have iB := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hωi J (Finset.mem_range.mp hJ)).const_mul A
  have iC := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hρi J (Finset.mem_range.mp hJ)).const_mul 4
  have iL := ((oracle_integrable h n).const_mul (n:ℝ)).const_mul (1+8*ε)
  have h2 := integral_mono_ae (integrable_finsetSum _ hU)
    (((iL.add iB).add iC).add (integrable_const c)) (by
      filter_upwards [h.ae_obs n, hb'] with X hX hr
      exact sq_sum h hS hn hT hk hN2 hN3 hε hε1 hη0 hη hkη (fun i => (hX i).1.le)
        (fun J hJ => hω J hJ X) (fun J hJ => hρ J hJ X) hr)
  rw [integral_add' ((iL.add iB).add iC) (integrable_const c), integral_add' (iL.add iB) iC,
    integral_add' iL iB, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_finsetSum _ hU,
    integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hρi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hρe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hA0
  have h6 := Finset.sum_le_sum fun J (_ : J ∈ Finset.range N) => hUe J
  simp only [c, A] at h2 h5 ⊢
  linarith

end OracleCount.SquareRisk.Lower
