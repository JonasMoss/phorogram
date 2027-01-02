module
public import Penalised.Tilt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-! Pass from finite-horizon slopes to the limiting slope using summable
second differences in the horizon. No random stopping times are needed. -/
open Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def second (u : ℕ → ℝ) (n : ℕ) := (u (n+2) - u (n+1)) - (u (n+1) - u n)

theorem rate_eq_series (u : ℕ → ℝ) (h : Summable (second u)) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 c)) :
    u 1 - u 0 + ∑' n, second u n = c := by
  let v := fun n => u (n+1) - u n
  have hv : Tendsto v atTop (𝓝 (u 1 - u 0 + ∑' n, second u n)) := by
    apply (tendsto_const_nhds.add h.hasSum.tendsto_sum_nat).congr'
    filter_upwards with n
    change v 0 + (∑ i ∈ Finset.range n, (v (i+1) - v i)) = v n
    rw [Finset.sum_range_sub]
    ring
  have hz : Tendsto (fun n : ℕ => u 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := hv.cesaro.add hz
  rw [add_zero] at he
  apply tendsto_nhds_unique _ hc
  apply he.congr'
  filter_upwards with n
  simp only [v,Finset.sum_range_sub,div_eq_mul_inv]
  ring

theorem slope_series {F : ℝ → ℕ → ℝ} {G : ℝ → ℝ} {r b : ℕ → ℝ}
    (hf : ∀ n, Tendsto (fun q => F q n) (𝓝[≠] 0) (𝓝 (r n)))
    (hg : ∀ᶠ q in 𝓝[≠] 0, Tendsto (fun n : ℕ => F q n / n) atTop (𝓝 (G q)))
    (hb : Summable b)
    (hd : ∀ᶠ q in 𝓝[≠] 0, ∀ n, ‖second (F q) n‖ ≤ b n) :
    Tendsto G (𝓝[≠] 0) (𝓝 (r 1 - r 0 + ∑' n, second r n)) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun q n => second (F q) n) (g := second r) hb
    (fun n => ((hf (n+2)).sub (hf (n+1))).sub ((hf (n+1)).sub (hf n))) hd
  apply (((hf 1).sub (hf 0)).add ht).congr'
  filter_upwards [hg,hd] with q hq hdq
  exact rate_eq_series _ (hb.of_norm_bounded hdq) hq

theorem zero_slope {G : ℝ → ℝ} {c : ℝ} :
    HasDerivAt G c 0 ↔ Tendsto (fun q => (G q - G 0) / q) (𝓝[≠] 0) (𝓝 c) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, smul_eq_mul, div_eq_inv_mul]

end OracleCount.Penalised.Local
