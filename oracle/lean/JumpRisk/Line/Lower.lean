module

public import JumpRisk.Line.Block
public import JumpRisk.Oracle.Lower

/-! # The lower bound on the line

The blocks in a window are compared, and all other losses are dropped. By the lower bound for [0,1],
the limit is at least the constant times the integral over the window. The window is arbitrary. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open LineRisk SharpRisk

variable {f v : ℝ → ℝ} {M V o W α β ε : ℝ} {n N : ℕ} {X : Fin n → ℝ} {B : Bins}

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

/-- The comparison for the oracle loss on the line, in the blocks inside a window. -/
theorem line_compared (h : LineV f M v V) (w : Win f (-(W/2)) W α β)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f))) :
    Compared (emb f (-(W/2)) W α β) (fun N J => J ∈ innerBlocks α β N)
      (fun n => sampleLaw n (tailLaw f)) (fun _ => moveAll f (-(W/2)) W α β)
      (fun _ X => W * lineOracle f X) (16+W*M) where
  law := w.moveAll_law h
  int n hn := (hi n hn).const_mul W
  le n N T k R θ ε η hn hT hk hN2 hθ hN hε hε1 hη0 hη hkη := by
    filter_upwards [w.ae_same h n] with X hs ω ρ hω hρ hb
    have hW := w.hW
    have hN0 : 0 < N := by omega
    have hN' : (0:ℝ) < N := by exact_mod_cast hN0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
    rw [← mul_assoc (n:ℝ), ← mul_assoc (1+8*ε), add_assoc, add_assoc]
    refine le_mul_iInf (by positivity) fun B => ?_
    have h1 := good_sum hN0 hε hε1 hη0 hω hρ (fun J => mul_nonneg hW.le
        (intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _))
      (sum_loss_le (o := -(W/2)) h hW B.property hN0) fun J hJ
        (hL : GoodBlock _ (fun N J => J ∈ innerBlocks α β N) R θ N J) => by
          obtain ⟨m1, m2⟩ := Finset.mem_Ico.mp hL.1
          have m3 := (Nat.le_floor_iff' (Nat.succ_ne_zero _)).mp (Nat.succ_le_of_lt m2)
          push_cast at m3
          exact line_block h w hs B.property ((le_div_iff₀ hN').mpr (Nat.ceil_le.mp m1))
            ((div_le_iff₀ hN').mpr m3) hθ hL.2 hn hT hk hN2 hN (hb J hJ) hε hε1 hη0 hη hkη
    linarith

/-- **The lower bound on the line.** -/
theorem line_lower (h : LineV f M v V)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f)))
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, rate f x) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) := by
  have ht : Tendsto (fun W : ℝ => 3/8*W) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h1 := (intervalIntegral_tendsto_integral h.rate_int
    (tendsto_neg_atTop_atBot.comp ht) ht).const_mul sharpC
  obtain ⟨W, h2, hW⟩ := ((h1.eventually_const_lt (sub_lt_self _ (half_pos hε))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp] at h2
  have w : Win f (-(W/2)) W (1/8) (7/8) :=
    ⟨hW, by norm_num, by norm_num, by norm_num, fun h0 => by norm_num at h0⟩
  set Λ := sharpC * ∫ x in -(3/8*W)..3/8*W, rate f x
  have h3 : sharpC * (∫ x, (Icc (1/8:ℝ) (7/8)).indicator
      (rate (emb f (-(W/2)) W (1/8) (7/8))) x ∂unitVol) = W*Λ := by
    rw [integral_part (by norm_num) (by norm_num) (by norm_num),
      rate_emb h hW le_rfl (by norm_num) le_rfl, show -(W/2)+W*(1/8) = -(3/8*W) by ring,
      show -(W/2)+W*(7/8) = 3/8*W by ring]
    ring
  filter_upwards [(w.emb_vdens h).lower_on (line_compared h w hi) measurableSet_Icc
    (fun T hT => ae_inner hT _ _) (mul_pos hW (half_pos hε))] with n h4
  rw [h3, integral_const_mul] at h4
  have h5 : Λ - ε/2 ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) :=
    le_of_mul_le_mul_left (by linarith) hW
  linarith

end OracleCount.JumpRisk.OnLine
