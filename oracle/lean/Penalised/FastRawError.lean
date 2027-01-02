module
public import Penalised.FastRawTransfer
import Mathlib.Tactic

/-! The cost of restoring the grid and of all exceptional events is
little-o of 1/(hL). This holds even if the target count is smaller. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawError
open Filter Topology Real ScanSampleRate ScanBlocks RawTransfer RawRate
variable {N : ℕ → ℕ} {L h w x : ℕ → ℝ} {τ : ℝ}

theorem upper_eq (L x γ : ℝ) :
    upperRate L x γ = rare x * (exp (γ/2)/EventApply.shift L) := by
  rw [upperRate,rare,rare,← mul_div_assoc,← exp_add]
  ring_nf

theorem lower_eq (L x γ : ℝ) :
    lowerRate L x γ = rare x * (exp (-γ/2)*EventApply.shift L) := by
  rw [lowerRate,rare,rare,← mul_assoc,← exp_add]
  ring_nf

theorem rates (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop) (γ : ℝ) :
    Tendsto (fun i => upperRate (L i) (x i) γ) atTop (𝓝 0) ∧
    Tendsto (fun i => lowerRate (L i) (x i) γ) atTop (𝓝 0) := by
  have hs := EventTile.shift_one hL
  constructor
  · simp_rw [upper_eq]
    simpa only [zero_mul,Pi.div_apply] using (rare_limit hx).mul
      ((tendsto_const_nhds (x := exp (γ/2))).div hs one_ne_zero)
  simp_rw [lower_eq]
  simpa only [zero_mul,Pi.div_apply] using (rare_limit hx).mul (hs.const_mul (exp (-γ/2)))

theorem errors (r : Regime atTop N L h w) (hx : Tendsto x atTop atTop)
    (ht : 0 < τ) (b T K B C D M A δ γ : ℝ) :
    let H := fun i => loss (h i) τ (L i) D M
    let E := fun i => RawRate.cost b τ (T*τ) (w i) (h i) (L i)
      (K/(N i:ℝ)^2) (K/(h i*L i^6)) B τ C
    Tendsto (fun i => h i * L i *
      upperError (upperRate (L i) (x i) γ) (H i) M A δ (E i)) atTop (𝓝 0) ∧
    Tendsto (fun i => h i * L i *
      lowerError (lowerRate (L i) (x i) γ) (H i) M A δ (E i)) atTop (𝓝 0) := by
  intro H E
  have hE : Tendsto (fun i => h i*L i*E i) atTop (𝓝 0) :=
    cost_zero r ht b τ (T*τ) K B C
  have hH : Tendsto (fun i => h i*L i*H i) atTop (𝓝 0) := tile_zero r ht D M
  have hp := (hL_zero r).mul_const (M*(2/δ))
  obtain ⟨hu,hl⟩ := rates r.level hx γ
  constructor
  · have hu' := (((hu.mul (hH.const_mul A)).add hp).add hH).add (hE.const_mul M)
    simp only [zero_mul,mul_zero,add_zero] at hu'
    refine hu'.congr (fun i => ?_)
    unfold upperError
    ring
  have hl' := ((hl.mul ((hE.const_mul M).add (hH.const_mul A))).add hp).add hH
  simp only [zero_mul,mul_zero,add_zero] at hl'
  refine hl'.congr (fun i => ?_)
  unfold lowerError
  ring

end OracleCount.Penalised.Extreme.Fast.RawError
