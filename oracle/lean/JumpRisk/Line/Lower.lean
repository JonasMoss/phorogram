module

public import JumpRisk.Line.Block
public import JumpRisk.Line.Middle
public import JumpRisk.Oracle.Lower

/-! # The lower bound on the line

The comparison is summed over the blocks in a window on which f is close to a line. All other
losses are dropped. The limit is at least the constant times the integral over the window. The
window is arbitrary. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open LineRisk SharpRisk

variable {f v : ℝ → ℝ} {M V o W α β R θ ε η ς : ℝ} {n N T k : ℕ} {X Y : Fin n → ℝ} {B : Bins}

/-- The losses of the blocks add up to at most the loss on the line. -/
theorem sum_loss_le (h : LineV f M v V) (hW : 0 < W) (hB : LineFit X B) (hN : 0 < N) :
    ∑ J ∈ Finset.range N, W * sqErr f X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) ≤
      W * lineLoss f X B := by
  have hi : Integrable fun x => (histogram X B x - f x)^2 :=
    (hB.memLp.sub h.density.memLp).integrable_sq
  have h0 (J : ℕ) : W * sqErr f X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) =
      ∫ y in (J:ℝ)/N..((J:ℝ)+1)/N, W*(W*(histogram X B (o+W*y) - f (o+W*y))^2) := by
    rw [sqErr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      copy_integral o (fun x => (histogram X B x - f x)^2)]
  simp only [h0]
  rw [sum_blocks hN (((copy_integrable o hW hi).const_mul W).const_mul W).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    copy_integral o (fun x => (histogram X B x - f x)^2),
    intervalIntegral.integral_of_le (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)) hW.le

/-- A block in the window on which the density is close to a line. -/
def Good (f : ℝ → ℝ) (W α β R θ : ℝ) (N J : ℕ) : Prop :=
  J ∈ innerBlocks α β N ∧ NearLine (emb f (-(W/2)) W α β) N J R θ

/-- The sum of the comparisons, for one sample and one fit. -/
theorem good_sum (h : LineV f M v V) (w : Win f (-(W/2)) W α β)
    (hs : Same (-(W/2)) W α β X Y) (hB : LineFit X B) (hθ : 0 ≤ θ) (hn : 0 < n) (hT : 5 ≤ T)
    (hk : 0 < k) (hN2 : 2 ≤ N) (hN : 3*(16+W*M+θ) < N) {ω ρ : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J)
    (hρ : ∀ J < N, 0 ≤ ρ J)
    (hb : ∀ J < N, BlockBounds (emb f (-(W/2)) W α β) Y N T k J (ω J) (ρ J)) (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    ∑ J ∈ Finset.range N, (if Good f W α β R θ N J then
        blockOpt (emb f (-(W/2)) W α β) Y N (T*k) J else 0) ≤
      (1+8*ε) * (n * (W * lineLoss f X B)) +
        4*(8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J) +
        4 * (∑ J ∈ Finset.range N, ρ J) + goodErr T R θ ε η * n/(N:ℝ)^2 := by
  have hW := w.hW
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hE := goodErr_nonneg (T := T) (R := R) (θ := θ) hε hη0
  let I (J : ℕ) : ℝ := W * sqErr f X B (-(W/2)+W*((J:ℝ)/N)) (-(W/2)+W*(((J:ℝ)+1)/N))
  have hI (J : ℕ) : 0 ≤ I J := mul_nonneg hW.le
    (intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _)
  have h1 : ∀ J ∈ Finset.range N,
      (if Good f W α β R θ N J then blockOpt (emb f (-(W/2)) W α β) Y N (T*k) J else 0) ≤
        (1+8*ε)*(n*I J) + 4*(8*T/(ε*η^2))*ω J + 4*ρ J +
          goodErr T R θ ε η * (n/(N:ℝ)^3) := fun J hJ => by
    have hJ := Finset.mem_range.mp hJ
    have h0 := hω J hJ
    have h0' := hρ J hJ
    have h2 : 0 ≤ n*I J := mul_nonneg (Nat.cast_nonneg _) (hI J)
    split_ifs with hL
    · obtain ⟨hm, hL⟩ := hL
      obtain ⟨m1, m2⟩ := Finset.mem_Ico.mp hm
      have m3 := (Nat.le_floor_iff' (Nat.succ_ne_zero _)).mp (Nat.succ_le_of_lt m2)
      push_cast at m3
      refine (line_block h w hs hB ((le_div_iff₀ hN').mpr (Nat.ceil_le.mp m1))
        ((div_le_iff₀ hN').mpr m3) hθ hL hn hT hk hN2 hN (hb J hJ) hε hε1 hη0 hη hkη).trans ?_
      have h3 : (1+ε)^2*(1+3*ε) ≤ 1+8*ε := by nlinarith [mul_pos hε hε]
      have h4 := mul_le_mul_of_nonneg_right h3 h2
      change (1+ε)^2*(1+3*ε)*(n*I J) + _ + _ + _ ≤ _
      linarith
    · positivity
  refine (Finset.sum_le_sum h1).trans ?_
  have h4 := sum_loss_le (o := -(W/2)) h hW hB hN0
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1+8*ε)*(n:ℝ))
  have h6 : (N:ℝ)*(goodErr T R θ ε η * (n/(N:ℝ)^3)) = goodErr T R θ ε η * n/(N:ℝ)^2 := by
    field_simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  linarith

/-- **The comparison in expectation.** The law of the moved sample is that of a sample on [0,1]. -/
theorem good_mean : ∃ Ω : ℝ, 1 ≤ Ω ∧ ∀ {f v : ℝ → ℝ} {M V W α β : ℝ}, LineV f M v V →
    Win f (-(W/2)) W α β →
    (∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f))) →
    ∀ (T k : ℕ) (R θ ε η K : ℝ), 5 ≤ T → 0 < k → 0 ≤ θ → 0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 →
      1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), (if Good f W α β R θ (blocks T n) J then
          min (blockRisk (emb f (-(W/2)) W α β) n (blocks T n) (T*k) J) K else 0) ≤
        (1+8*ε) * (n * (W * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f))) +
        (4*(8*T/(ε*η^2)) * (blocks T n * (√(Ω*T*k) *
          (embBound f M (-(W/2)) W α β/k + (blocks T n:ℝ)*T/n))) +
        blocks T n * (4*(16*√Ω) *
          (3*embBound f M (-(W/2)) W α β*√T + 2*((blocks T n:ℝ)*T/n))) +
        goodErr T R θ ε η * n/(blocks T n:ℝ)^2) := by
  obtain ⟨Ω, hΩ, hw⟩ := window_pairs
  refine ⟨Ω, hΩ, fun {f v M V W α β} h w hi T k R θ ε η K hT hk hθ hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have hD := w.emb_bdens h
  set φ := emb f (-(W/2)) W α β
  set M' := embBound f M (-(W/2)) W α β
  have := hD.prob
  have := h.density.prob
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT0)
  filter_upwards [eventually_ge_atTop 2, hNt.eventually_ge_atTop (2*M'),
    hNt.eventually_gt_atTop (3*(16+W*M+θ)), (blocks_atTop hT0).eventually_ge_atTop 2]
    with n hn2 hN1 hN3 hN2
  have hn : 0 < n := by omega
  have hN : 0 < blocks T n := by omega
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  have h1 : ∀ J < N, _ := fun J hJ =>
    block_errors_at (k := k) hw (by linarith) hD hn2 hJ hN1 hT0 hk
  choose! ω ρ hω hρ hωi hρi hb hωe hρe using h1
  set P := iidLaw (densLaw φ) n
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  let U (J : ℕ) (X : Fin n → ℝ) : ℝ :=
    if Good f W α β R θ N J then blockOpt φ X N (T*k) J else 0
  have hU : ∀ J ∈ Finset.range N, Integrable (U J) P := fun J hJ => by
    by_cases hL : Good f W α β R θ N J
    · simp only [U, hL, ite_true]; exact hD.opt_integrable hn hm (Finset.mem_range.mp hJ)
    · simp only [U, hL, ite_false]; exact integrable_zero _ _ _
  have hUe (J : ℕ) : (if Good f W α β R θ N J then min (blockRisk φ n N (T*k) J) K else 0) ≤
      ∫ X, U J X ∂P := by
    by_cases hL : Good f W α β R θ N J
    · simp only [U, hL, ite_true]; exact min_le_left _ _
    · simp [U, hL]
  have hb' : ∀ᵐ Y ∂P, ∀ J < N, BlockBounds φ Y N T k J (ω J Y) (ρ J Y) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let A := 4*(8*(T:ℝ)/(ε*η^2))
  have hA0 : 0 ≤ A := by positivity
  let c := goodErr T R θ ε η * n/(N:ℝ)^2
  let G (Y : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range N, U J Y -
    (A * (∑ J ∈ Finset.range N, ω J Y) + 4 * (∑ J ∈ Finset.range N, ρ J Y) + c)
  have iA := integrable_finsetSum _ hU
  have iB := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hωi J (Finset.mem_range.mp hJ)).const_mul A
  have iC := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hρi J (Finset.mem_range.mp hJ)).const_mul 4
  have hG : Integrable G P := iA.sub ((iB.add iC).add (integrable_const c))
  have hmp := w.moveAll_law h n
  have hpt : ∀ᵐ X ∂sampleLaw n (tailLaw f), G (moveAll f (-(W/2)) W α β X) ≤
      (1+8*ε) * (n * (W * lineOracle f X)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hb', w.ae_same h n] with X hX hs
    have hne : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
    have hW := w.hW
    have hp : 0 < (1+8*ε) * (n*W) := by positivity
    have h2 : G (moveAll f (-(W/2)) W α β X) / ((1+8*ε) * (n*W)) ≤ lineOracle f X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := good_sum (R := R) h w hs B.property hθ hn hT hk hN2 hN3
        (fun J hJ => hω J hJ _) (fun J hJ => hρ J hJ _) hX hε hε1 hη0 hη hkη
      simp only [G, U, A, c]
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have h2 := integral_mono_ae (hmp.integrable_comp_of_integrable hG)
    ((((hi n hn).const_mul W).const_mul (n:ℝ)).const_mul (1+8*ε)) hpt
  have h2' := preserve_integral hmp hG
  have h2'' : ∫ Y, G Y ∂P = (∑ J ∈ Finset.range N, ∫ Y, U J Y ∂P) -
      (A * (∑ J ∈ Finset.range N, ∫ Y, ω J Y ∂P) +
        4 * (∑ J ∈ Finset.range N, ∫ Y, ρ J Y ∂P) + c) := by
    refine (integral_sub iA ((iB.add iC).add (integrable_const c))).trans ?_
    rw [integral_add' (iB.add iC) (integrable_const c), integral_add' iB iC, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_finsetSum _ hU,
      integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
      integral_finsetSum _ fun J hJ => hρi J (Finset.mem_range.mp hJ)]
  simp only [Function.comp] at h2
  rw [h2', h2'', integral_const_mul, integral_const_mul, integral_const_mul] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hρe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hA0
  have h6 := Finset.sum_le_sum fun J (_ : J ∈ Finset.range N) => hUe J
  simp only [c, A] at h2 h5 ⊢
  linarith

end OracleCount.JumpRisk.OnLine
