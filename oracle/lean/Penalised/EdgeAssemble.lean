module
public import Penalised.EdgeCover
public import Penalised.EdgeSmall
import Mathlib.Tactic

/-! Integrable control at zeros and the endpoints upgrades interior convergence
to convergence on the full unit interval. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem edge_assemble {f G : ℝ → ℝ} (hf : H1Density f) (hi : IntervalIntegrable G volume 0 1)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, f x = 0 → G x = 0) (hg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ G x)
    (E : ℝ → ℝ → ℕ → ℝ)
    (add : ∀ a b d : ℝ, 0≤a → a<b → b<d → d≤1 →
      ∀ᶠ n in atTop, E a d n = E a b n + E b d n)
    (good : ∀ a b, 0<a → a<b → b<1 → (∀ x ∈ Icc a b, 0<f x) →
      Tendsto (E a b) atTop (𝓝 0))
    (bad : ∀ a b, 0≤a → a<b → b≤1 → ∀ ε : ℝ, 0<ε →
      ∀ᶠ n in atTop, |E a b n| ≤ (∫ x in a..b,G x) + ε) :
    Tendsto (E 0 1) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨U,V,hu,hv,hcov,hpos,hsmall⟩ := edge_small hf hi hz (half_pos he)
  let H := V.indicator G
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      IntervalIntegrable H volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      ((hi.1.mono_set (Ioc_subset_Ioc ha hb)).indicator hv.measurableSet)
  let P := fun a b : ℝ => ∀ δ : ℝ, 0<δ →
    ∀ᶠ n in atTop, |E a b n| ≤ (∫ x in a..b,H x) + δ
  have hbase : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (Icc a b ⊆ U ∨ Icc a b ⊆ V) → P a b := by
    intro a b ha hab hb h δ hδ
    rcases h with h|h
    · have ht := good a b (hpos a (h (left_mem_Icc.mpr hab.le))).1 hab
        (hpos b (h (right_mem_Icc.mpr hab.le))).2.1 (fun x hx => (hpos x (h hx)).2.2)
      have hn : 0 ≤ ∫ x in a..b,H x := by
        apply intervalIntegral.integral_nonneg hab.le
        intro x hx
        exact Set.indicator_nonneg (fun _ _ => hg x (Icc_subset_Icc ha hb hx)) x
      filter_upwards [Metric.tendsto_nhds.mp ht δ hδ] with n hn'
      rw [Real.dist_eq,sub_zero] at hn'
      exact hn'.le.trans (le_add_of_nonneg_left hn)
    · have heq : (∫ x in a..b,H x) = ∫ x in a..b,G x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        exact fun x hx => Set.indicator_of_mem (h hx) G
      rw [heq]
      exact bad a b ha hab hb δ hδ
  have hjoin : ∀ a b d, 0 ≤ a → a < b → b < d → d ≤ 1 → P a b → P b d → P a d := by
    intro a b d ha hab hbd hd hab' hbd' δ hδ
    filter_upwards [hab' _ (half_pos hδ),hbd' _ (half_pos hδ),add a b d ha hab hbd hd]
      with n h₁ h₂ h₃
    rw [h₃,← intervalIntegral.integral_add_adjacent_intervals
      (hint ha hab (hbd.le.trans hd)) (hint (ha.trans hab.le) hbd hd)]
    exact (abs_add_le _ _).trans (by linarith)
  filter_upwards [edge_cover P U V hu hv hcov hbase hjoin _ (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero]
  unfold H at hn
  linarith

end OracleCount.Penalised
