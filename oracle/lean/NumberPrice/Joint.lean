import NumberPrice.Gain
import CountCurve.Joint

/-! # Two halves of the sample, with equal bins in the list: the limit of the loss -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.NumberPrice
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local CountCurve

/-- **The rule of `joint_match` has the smaller of the two limits.** Two disjoint parts of size b → ∞ correct
the scores of the fits, and 2k/n corrects those of equal bins. The mean loss of the choice tends to the
smaller of the least limiting loss over all prices and the least limiting loss of equal bins. -/
theorem joint_limit {f : ℝ → ℝ} {c : ℝ} {w τ : ℕ → ℝ}
    {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} (S : Setting f c w τ d)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) {v σ : ℕ → ℝ}
    (hv : Tendsto (fun n => (b n:ℝ)^(1/3:ℝ)*v n) atTop (𝓝 c)) (hσ : ∀ n, 0 ≤ σ n)
    (hσ0 : Tendsto (fun n => b n*v n*σ n) atTop (𝓝 0))
    {e : ∀ n, ∀ k : Numbers (v n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ} (he : ∀ n, Fits (v n) (σ n) (e n))
    {m : ∀ n, Numbers (w n) → Numbers (v n)} (hm : ∀ n k, |m n k*v n - k*w n| ≤ v n)
    {s : ∀ n, Fin (b n) ⊕ Fin (b n) → Fin n} (hs : ∀ n, Function.Injective (s n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n) ⊕ Numbers (w n)}
    (hK : ∀ n, JointChoice (d n) (e n) (s n) (m n) (K n)) :
    Tendsto (fun n => n*w n*∫ X, listLoss f (joint (d n)) (K n X) X ∂sampleLaw f n) atTop
      (𝓝 (min (⨅ p : ℝ, priceLoss f c p) (⨅ z : Ioc (0:ℝ) 1, evenCurve f c z))) :=
  same_limit (joint_match S.dens S.moves hb S.pos S.width hv S.tol S.small hσ hσ0 S.fits he hm hs hK)
    (hindsight_price S).2

end OracleCount.NumberPrice
