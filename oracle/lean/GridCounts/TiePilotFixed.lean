module
public import GridCounts.TiePilot
import GridCounts.VisitInterval
import Mathlib.Tactic

/-! # Choosing a deterministic slope tolerance

For oracle/notes/ratio-one-general.md, §§1 and 5, Step 3a.
Use the smallest successful scaled tolerance among 1, 1/2, ..., 1/(n+1).
Every fixed member of the list eventually works, so the tolerance tends
to zero, without requiring a prescribed convergence rate.
-/

open MeasureTheory Set Filter Real
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {G : ℕ → ℝ} {ζ R D : ℝ}

theorem tie_tolerance (hg : SampleRegime cubeTime G) (P : ℕ → ℝ → Prop)
    (h : ∀ η > (0:ℝ), ∀ᶠ n in atTop, P n η) :
    ∃ ω : ℕ → ℝ, Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*ω n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ ω n ∧ P n ((G n/cubeTime n)^((17:ℝ)/5)*ω n) := by
  let u := fun k : ℕ => 1/((k:ℝ)+1)
  let j := fun n => Nat.findGreatest (fun k => P n (u k)) n
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k,h (u k) (by unfold u; positivity)] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let L := fun n => (G n/cubeTime n)^((17:ℝ)/5)
  have hL : ∀ᶠ n in atTop, 0 < L n := by
    filter_upwards [hg.fine.eventually_gt_atTop 0] with n hn
    exact rpow_pos_of_pos hn _
  refine ⟨fun n => u (j n)/L n, (hu.comp hj).congr' ?_,?_⟩
  · filter_upwards [hL] with n hn
    exact (mul_div_cancel₀ _ hn.ne').symm
  filter_upwards [hL,h (u 0) (by unfold u; positivity)] with n hn hn'
  change 0 ≤ u (j n)/L n ∧ P n (L n*(u (j n)/L n))
  rw [mul_div_cancel₀ _ hn.ne']
  exact ⟨div_nonneg (by unfold u; positivity) hn.le,
    Nat.findGreatest_spec (P := fun k => P n (u k)) (Nat.zero_le n) hn'⟩

theorem tie_pilot_fixed (f : ℝ → ℝ) {g : ℕ → ℝ → ℝ}
    (hd : ∀ᶠ n in atTop, BoundedSlope 0 1 D (g n)) (hg : SampleRegime cubeTime G)
    (hz : 0 < ζ) (hR : 0 < R) (hosc : TieFixedOscillation g G ζ R) :
    ∃ ω : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ ω n) ∧
      Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*ω n) atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ {x l r : ℝ},
        x ∈ Icc ζ (1-ζ) → ζ ≤ l → l ≤ r → r ≤ 1-ζ →
        x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
        TieSlopes f n l r x D (ω n) δ (fun _ => g n) (fun _ => deriv (g n) x) := by
  obtain ⟨ω,ht,ho⟩ := tie_tolerance hg (fun n η =>
    ∀ x ∈ Icc ζ (1-ζ), ∀ y ∈ Icc ζ (1-ζ), cubeTime n*|x-y| ≤ 2*R →
      (G n/cubeTime n)^((17:ℝ)/5) * |deriv (g n) x - deriv (g n) y| ≤ η) hosc
  refine ⟨ω,ho.mono fun _ h => h.1,ht,fun δ hδ => ?_⟩
  filter_upwards [ho,hd,hg.root,hg.fine.eventually_gt_atTop 0] with n hn hD hT hL
  intro x l r hx hl _ hr h₁ h₂
  refine ⟨measurable_const,∅,∅,MeasurableSet.empty,MeasurableSet.empty,
    by simp; positivity,by simpa using hδ.le,?_⟩
  intro X _
  have ha := hD.restrict (hz.le.trans hl) (hr.trans (sub_le_self _ hz.le))
  have hs := hD.bound x ⟨hz.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hz)⟩
  have hw : ∀ t ∈ Ioo l r, |deriv (g n) t - deriv (g n) x| ≤ ω n := by
    intro t htt
    have ht' : |t-x| ≤ R/cubeTime n := abs_le.mpr ⟨by linarith [htt.1],by linarith [htt.2]⟩
    have hdist := ((le_div_iff₀' hT).mp ht').trans (show R ≤ 2*R by linarith)
    exact (mul_le_mul_iff_right₀ (rpow_pos_of_pos hL _)).mp
      (hn.2 t ⟨hl.trans htt.1.le,htt.2.le.trans hr⟩ x hx hdist)
  obtain ⟨hline,hsub⟩ := step_line_slopes f ha hs hn.1 hw
  exact ⟨ha,hline,fun _ => hsub⟩

end OracleCount.GridCone
