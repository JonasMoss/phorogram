module
public import Penalised.Tilt
import Mathlib.Tactic

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- Sublinear optimisation error suffices. Only the realised loss must be measurable.
The derivative at zero is a separate hypothesis. -/
theorem mean_loss_limit {θ p c : ℝ} (hp : 0 ≤ p) (hh : HasDerivAt (H θ p) c 0)
    {d : ℕ → ℝ} (hd : Tendsto (fun n : ℕ => d n / n) atTop (𝓝 0))
    (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W θ p 0) (l n W) ≤ value θ p 0 n W + d n)
    (hm : ∀ n, AEStronglyMeasurable (fun W => total (integratedLoss W θ) (l n W)) wiener) :
    Tendsto (fun n : ℕ => (∫ W, total (integratedLoss W θ) (l n W) ∂wiener) / n)
      atTop (𝓝 c) := by
  apply secant_limit (F := fun n q => mean θ p q n / n) (fun _ h => mean_limit θ hp h) hh hd
  intro n q hq
  let L := fun W => total (integratedLoss W θ) (l n W)
  have ht (r : ℝ) : ∀ᵐ W ∂wiener, value θ p r n W ≤ value θ p 0 n W + d n + r * L W := by
    filter_upwards [hl n] with W hw
    apply (value_le θ p r W hw.1).trans
    rw [total_tilt, ← hw.1.integratedLoss_eq W θ]
    exact add_le_add_left hw.2 _
  have i := value_int θ hp (show |(0:ℝ)| ≤ 1/2 by norm_num) n
  have j : Integrable (fun W => value θ p 0 n W + d n) wiener := i.add (integrable_const (d n))
  have k := value_int θ hp (show |(-1/2:ℝ)| ≤ 1/2 by norm_num) n
  have hi : Integrable L wiener := by
    refine ((j.sub k).const_mul 2).mono' (hm n) ?_
    filter_upwards [hl n, ht (-1/2)] with W hw hb
    have hL : 0 ≤ L W := by
      unfold L
      rw [hw.1.integratedLoss_eq]
      exact hw.1.risk_nonneg W θ
    rw [Real.norm_eq_abs,abs_of_nonneg hL]
    simp only [Pi.sub_apply]
    linarith
  have h := integral_mono_ae (value_int θ hp hq n) (j.add (hi.const_mul q)) (ht q)
  simp only [Pi.add_apply] at h
  rw [integral_add j (hi.const_mul q), integral_add i (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  simpa only [mean,add_div,mul_div_assoc,L] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

end OracleCount.Penalised.Local
