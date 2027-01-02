module
public import Penalised.FastOffsetLimit
import Mathlib.Tactic

/-! The rare-loss transfer gives a weaker remainder far to the left
than a linear error bound. A one-sided comparison still suffices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open Real Filter Topology

/-- R is the scaled risk difference against the predicted optimal price.
The remainder is relative to the sum of the linear and exponential scales.
No boundedness of the offset sequence is assumed. -/
def PriceExpansion (A b : ℝ) (s R : ℕ → ℝ) :=
  Tendsto (fun n => (offsetRisk A b (s n) - offsetRisk A b (offsetStar A b) - R n) /
    (1 + |s n - offsetStar A b| + A * exp (-(s n)/2))) atTop (𝓝 0)

theorem PriceExpansion.forced {A b : ℝ} {s R : ℕ → ℝ}
    (h : PriceExpansion A b s R) (ha : 0 < A) (hb : 0 < b)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, R n < ε) :
    Tendsto s atTop (𝓝 (offsetStar A b)) := by
  apply offset_forced ha hb
  intro c hc
  let ε := c / (2 + c + 2*b)
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε * (2 + c + 2*b) = c := div_mul_cancel₀ _ (by positivity)
  have he1 : ε < 1 := (div_lt_one (by positivity : 0 < 2+c+2*b)).mpr (by linarith)
  unfold PriceExpansion at h
  filter_upwards [hr ε he, h.eventually (gt_mem_nhds he)] with n hn hh
  have hi := (div_lt_iff₀ (by positivity :
    0 < 1 + |s n - offsetStar A b| + A * exp (-(s n)/2))).mp hh
  let D := 1 + |s n - offsetStar A b|
  let G := offsetRisk A b (s n) - offsetRisk A b (offsetStar A b)
  have hd : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  have hu : A * exp (-(s n)/2) ≤ G + 2*b*D := by
    unfold G D offsetRisk
    linarith [offset_balance ha hb,
      mul_le_mul_of_nonneg_left (neg_le_abs (s n - offsetStar A b)) hb.le,
      mul_nonneg hb.le (abs_nonneg (s n - offsetStar A b))]
  change G - R n < ε * (D + A * exp (-(s n)/2)) at hi
  change G < c*D
  by_contra! hbad
  linarith only [hi, hn, mul_le_mul_of_nonneg_left hu he.le,
    mul_le_mul_of_nonneg_left hbad (sub_nonneg.mpr he1.le),
    mul_le_mul_of_nonneg_left hd he.le, congrArg (fun x => x*D) heq]

theorem PriceExpansion.iff_limit {A b : ℝ} {s R : ℕ → ℝ}
    (h : PriceExpansion A b s R) (ha : 0 < A) (hb : 0 < b) :
    Tendsto R atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 (offsetStar A b)) := by
  refine ⟨fun hr => h.forced ha hb fun ε he => hr.eventually (gt_mem_nhds he), fun hs => ?_⟩
  let D := fun x : ℝ => 1 + |x - offsetStar A b| + A * exp (-x/2)
  have hd : Continuous D := by unfold D; fun_prop
  unfold PriceExpansion at h
  have e := h.mul ((hd.tendsto _).comp hs)
  rw [zero_mul] at e
  have hg : Continuous (offsetRisk A b) := by unfold offsetRisk; fun_prop
  have h₁ := ((hg.tendsto _).comp hs).sub_const (offsetRisk A b (offsetStar A b))
  rw [sub_self] at h₁
  have h₂ := h₁.sub e
  rw [sub_zero] at h₂
  refine h₂.congr fun n => ?_
  simp only [Function.comp_apply, D, div_mul_cancel₀ _ (show
    1 + |s n - offsetStar A b| + A * exp (-(s n)/2) ≠ 0 by positivity)]
  ring

end OracleCount.Penalised.Extreme.Fast.CurveAudit
