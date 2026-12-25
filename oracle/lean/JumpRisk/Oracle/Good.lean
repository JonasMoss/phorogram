module

public import JumpRisk.Oracle.Compare
public import JumpRisk.Oracle.Window
public import JumpRisk.Oracle.Average
public import SharpRisk.LowerBound

/-! # The sum over the good blocks

A block is good if f is close to a line with a bounded slope there. The comparison of every
partition with mesh partitions is summed over the good blocks. The other blocks are dropped, since
losses are not negative. So nothing is needed about blocks with jumps or steep parts. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f : ℝ → ℝ} {M R θ ε η : ℝ} {n N T k : ℕ}

theorem goodErr_nonneg (hε : 0 < ε) (hη : 0 < η) : 0 ≤ goodErr T R θ ε η := by
  unfold goodErr; positivity

/-- The sum of the comparisons, for one sample and one partition. -/
theorem good_sum (h : BDens f M) (hθ : 0 ≤ θ) (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i)
    {B : Bins} (hB : FreePartition B) (hT : 5 ≤ T) (hk : 0 < k) (hN2 : 2 ≤ N)
    (hN : 3*(M+θ) < N) {ω ρ : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J) (hρ : ∀ J < N, 0 ≤ ρ J)
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (ρ J)) (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    ∑ J ∈ Finset.range N, (if NearLine f N J R θ then blockOpt f X N (T*k) J else 0) ≤
      (1+8*ε) * (n * histLoss f X B) + 4*(8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J) +
        4 * (∑ J ∈ Finset.range N, ρ J) + goodErr T R θ ε η * n/(N:ℝ)^2 := by
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hE := goodErr_nonneg (T := T) (R := R) (θ := θ) hε hη0
  let I (J : ℕ) : ℝ := ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2
  have hI (J : ℕ) : 0 ≤ I J :=
    intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _
  have h1 : ∀ J ∈ Finset.range N,
      (if NearLine f N J R θ then blockOpt f X N (T*k) J else 0) ≤ (1+8*ε)*(n*I J) +
        4*(8*T/(ε*η^2))*ω J + 4*ρ J + goodErr T R θ ε η * (n/(N:ℝ)^3) := fun J hJ => by
    have hJ := Finset.mem_range.mp hJ
    have h0 := hω J hJ
    have h0' := hρ J hJ
    have h2 : 0 ≤ n*I J := mul_nonneg (Nat.cast_nonneg _) (hI J)
    split_ifs with hL
    · refine (good_compare h hθ hL hn hX hB hT hk hJ hN2 hN (hb J hJ) hε hε1 hη0 hη hkη).trans ?_
      have h3 : (1+ε)^2*(1+3*ε) ≤ 1+8*ε := by nlinarith [mul_pos hε hε]
      have h4 := mul_le_mul_of_nonneg_right h3 h2
      change (1+ε)^2*(1+3*ε)*(n*I J) + _ + _ + _ ≤ _
      linarith
    · positivity
  refine (Finset.sum_le_sum h1).trans_eq ?_
  have h4 := sum_blocks hN0 (h.hist_sq X B le_rfl zero_le_one le_rfl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, I, h4, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, histLoss]
  field_simp

/-- **The comparison in expectation.** -/
theorem good_mean : ∃ W : ℝ, 1 ≤ W ∧ ∀ (f : ℝ → ℝ) (M : ℝ), BDens f M →
    (∀ n : ℕ, 1 ≤ n → Integrable (oracleLoss f) (iidLaw (densLaw f) n)) →
    ∀ (T k : ℕ) (R θ ε η K : ℝ), 5 ≤ T → 0 < k → 0 ≤ θ → 0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 →
      1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), (if NearLine f (blocks T n) J R θ then
          min (blockRisk f n (blocks T n) (T*k) J) K else 0) ≤
        (1+8*ε) * (n * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) +
        (4*(8*T/(ε*η^2)) * (blocks T n * (√(W*T*k) * (M/k + (blocks T n:ℝ)*T/n))) +
        blocks T n * (4*(16*√W) * (3*M*√T + 2*((blocks T n:ℝ)*T/n))) +
        goodErr T R θ ε η * n/(blocks T n:ℝ)^2) := by
  obtain ⟨W, hW, hw⟩ := window_pairs
  refine ⟨W, hW, fun f M h hi T k R θ ε η K hT hk hθ hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := h.prob
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT0)
  filter_upwards [eventually_ge_atTop 2, hNt.eventually_ge_atTop (2*M),
    hNt.eventually_gt_atTop (3*(M+θ)), (blocks_atTop hT0).eventually_ge_atTop 2]
    with n hn2 hN1 hN3 hN2
  have hn : 0 < n := by omega
  have hN : 0 < blocks T n := by omega
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  have h1 : ∀ J < N, _ := fun J hJ =>
    block_errors_at (k := k) hw (by linarith) h hn2 hJ hN1 hT0 hk
  choose! ω ρ hω hρ hωi hρi hb hωe hρe using h1
  set P := iidLaw (densLaw f) n
  let V (J : ℕ) (X : Fin n → ℝ) : ℝ := if NearLine f N J R θ then blockOpt f X N (T*k) J else 0
  have hV : ∀ J ∈ Finset.range N, Integrable (V J) P := fun J hJ => by
    by_cases hL : NearLine f N J R θ
    · simp only [V, hL, ite_true]; exact h.opt_integrable hn hm (Finset.mem_range.mp hJ)
    · simp only [V, hL, ite_false]; exact integrable_zero _ _ _
  have hVe (J : ℕ) : (if NearLine f N J R θ then min (blockRisk f n N (T*k) J) K else 0) ≤
      ∫ X, V J X ∂P := by
    by_cases hL : NearLine f N J R θ
    · simp only [V, hL, ite_true]; exact min_le_left _ _
    · simp [V, hL]
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hρi' : Integrable (fun X => ∑ J ∈ Finset.range N, ρ J X) P :=
    integrable_finsetSum _ fun J hJ => hρi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (ρ J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let A := 4*(8*(T:ℝ)/(ε*η^2))
  have hA0 : 0 ≤ A := by positivity
  let c := goodErr T R θ ε η * n/(N:ℝ)^2
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, V J X ≤ (1+8*ε) * (n * oracleLoss f X) +
      A * (∑ J ∈ Finset.range N, ω J X) + 4 * (∑ J ∈ Finset.range N, ρ J X) + c := by
    filter_upwards [hb', h.ae_obs n] with X hX hr
    have hne : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    have hp : 0 < (1+8*ε) * (n:ℝ) := by positivity
    have h2 : (∑ J ∈ Finset.range N, V J X - (A * (∑ J ∈ Finset.range N, ω J X) +
        4 * (∑ J ∈ Finset.range N, ρ J X) + c)) / ((1+8*ε) * n) ≤ oracleLoss f X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := good_sum (R := R) h hθ hn (fun i => (hr i).1.le) B.property hT hk hN2 hN3
        (fun J hJ => hω J hJ X) (fun J hJ => hρ J hJ X) hX hε hε1 hη0 hη hkη
      simp only [V, A, c]
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have iA := ((hi n hn).const_mul (n:ℝ)).const_mul (1+8*ε)
  have iB := hωi'.const_mul A
  have iC := hρi'.const_mul 4
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((iA.add iB).add iC).add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((iA.add iB).add iC) (integrable_const c),
    integral_add' (iA.add iB) iC, integral_add' iA iB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hρi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hρe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hA0
  refine (Finset.sum_le_sum fun J _ => hVe J).trans (h2.trans ?_)
  simp only [c, A] at h5 ⊢
  linarith

end OracleCount.JumpRisk
