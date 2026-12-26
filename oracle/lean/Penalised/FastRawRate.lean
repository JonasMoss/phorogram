module
public import Penalised.FastRawSparse
import Mathlib.Tactic

/-! The expected cost of restoring exceptional tiles is negligible on
the hL scale. This includes a bounded number of boundary tiles, local
failures with probability at most C/L⁶, and the global exception. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawRate
open Filter Topology ScanSampleRate

def cost (b A Q w h L e g B τ C : ℝ) :=
  RawSparse.bound b A Q w L e g 2 (2*(B/τ+2) + (1/(h*τ)+3)*(C/L^6))

theorem bound_le_cost {b A Q w h L e g B τ C m : ℝ}
    (hb : 0 < b) (hA : 0 ≤ A)
    (hm : m ≤ 2*(B/τ+2) + (1/(h*τ)+3)*(C/L^6)) :
    RawSparse.bound b A Q w L e g 2 m ≤ cost b A Q w h L e g B τ C := by
  have hk : 0 < RawSparse.factor b A Q :=
    ShapeAbsorb.K_pos (ShapeSparse.budget_ge hb hA Q)
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ RawSparse.factor b A Q + 2 by positivity)) _) _

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L h w : ι → ℝ} {τ : ℝ}

theorem hL_zero (r : Regime l n L h w) :
    Tendsto (fun i => h i * L i) l (𝓝 0) := by
  simpa using r.h_pow zero_lt_one 1

theorem tile_zero (r : Regime l n L h w) (hτ : 0 < τ) (D M : ℝ) :
    Tendsto (fun i => h i * L i * ((1/(h i*τ)+3)*(D/L i^6)*M)) l (𝓝 0) := by
  have ht := (((tendsto_const_nhds (x := 1/τ)).add (r.h_zero.const_mul 3)).mul_const
    (D*M)).div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp r.level)
  refine ht.congr' ?_
  filter_upwards [r.pos,r.level.eventually (eventually_gt_atTop 0)] with i hh hL
  simp only [Function.comp_apply]
  field_simp

/-- The universal count bound 1/w can be used on the global exception. -/
theorem global_zero (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => h i * L i * (K/(n i:ℝ)^2/w i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => (n i:ℝ)^2*w i) l atTop := by
    refine tendsto_atTop_mono' l ?_ (tendsto_natCast_atTop_atTop.comp r.size)
    filter_upwards [r.log_top.eventually (eventually_ge_atTop 1),
      r.dense.eventually (eventually_ge_atTop 1)] with i hlog hd
    have hb := (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hlog) 3)).mp hd
    rw [one_mul] at hb
    have h₁ := (one_le_pow₀ hlog).trans hb
    simpa only [Function.comp_apply,sq,mul_one,mul_assoc] using
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (n i))
  simpa only [div_div,← mul_div_assoc] using
    ((hL_zero r).mul_const K).div_atTop hn

theorem cost_zero (r : Regime l n L h w) (hτ : 0 < τ) (b A Q K B C : ℝ) :
    Tendsto (fun i => h i * L i *
      cost b A Q (w i) (h i) (L i) (K/(n i:ℝ)^2) (K/(h i*L i^6)) B τ C) l (𝓝 0) := by
  let P := RawSparse.factor b A Q
  have hg : Tendsto (fun i => h i*L i*(P*(K/(h i*L i^6)/L i))) l (𝓝 0) := by
    refine ((tendsto_const_nhds (x := P*K)).div_atTop
      ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp r.level)).congr' ?_
    filter_upwards [r.pos,r.level.eventually (eventually_gt_atTop 0)] with i hh hL
    simp only [Function.comp_apply]
    field_simp
  have ht := ((((hL_zero r).mul_const ((P+2)*(2*(B/τ+2)))).add
    (tile_zero r hτ C (P+2))).add hg).add (global_zero r K)
  simp only [zero_mul,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  unfold cost RawSparse.bound
  dsimp only [P]
  ring

end OracleCount.Penalised.Extreme.Fast.RawRate
