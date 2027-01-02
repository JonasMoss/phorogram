module
public import GridCounts.TiePilot
public import GridCounts.CostEvent
import Mathlib.Tactic

/-! # Separate events for the two count bounds and the cost comparison

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
The Gaussian count bound uses its own linear target in both problems.
Thus the event where the slopes differ too much affects the comparison
of costs only. The two counts still have a common bound there.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Λ ω : ℕ → ℝ}

private theorem lower_power {v : ℕ → ℝ} {q : ℝ} (hΛ : Tendsto Λ atTop atTop)
    (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (h : Tendsto (fun n => Λ n ^ ((17:ℝ)/5) * v n) atTop (𝓝 0)) (hq : q ≤ 17/5) :
    Tendsto (fun n => Λ n ^ q * v n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hΛ.eventually_gt_atTop 0,hv] with n hn hv'
    positivity
  filter_upwards [hΛ.eventually_ge_atTop 1,hv] with n hn hv'
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn hq) hv'

theorem tie_small_price (hΛ : Tendsto Λ atTop atTop) (hω : ∀ᶠ n in atTop, 0 ≤ ω n)
    (hu : Tendsto (fun n : ℕ => Λ n ^ ((17:ℝ)/5) * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (ho : Tendsto (fun n => Λ n ^ ((17:ℝ)/5) * ω n) atTop (𝓝 0)) (H : ℝ) :
    ∀ᶠ n in atTop, ω n ≤ 1 ∧
      H*Λ n*stepRate (Λ n) 1 (log (n:ℝ)/cubeTime n) (ω n) ≤ 1/2 := by
  have hlog : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ)/cubeTime n :=
    .of_forall fun n => div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity)
  have h₁ := lower_power hΛ hω ho (by norm_num : (1:ℝ) ≤ 17/5)
  simp only [Real.rpow_one] at h₁
  have h₂ := lower_power hΛ hlog hu (by norm_num : (11:ℝ)/10 ≤ 17/5)
  have hL := hΛ.eventually_ge_atTop 1
  have hrate := (stepRate_two_limit hL hlog h₂ h₁ (fun _ => 1)).const_mul H
  rw [mul_zero] at hrate
  filter_upwards [hL,hω,h₁.eventually (gt_mem_nhds zero_lt_one),
    hrate.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hn' ho' he
  refine ⟨(le_mul_of_one_le_left hn' hn).trans ho'.le,?_⟩
  rw [mul_assoc]
  exact he.le

theorem tie_control {f : ℝ → ℝ} {G : ℕ → ℝ} {C R D : ℝ}
    (hf : H1Density f) (hC : 0 < C) (hR : 0 < R) (hD : 0 ≤ D)
    (hg : SampleRegime cubeTime G) (hω : ∀ᶠ n in atTop, 0 ≤ ω n)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * ω n) atTop (𝓝 0)) :
    ∃ H > (0:ℝ), ∀ᶠ n in atTop, let T := cubeTime n
      ∀ {l r x δ A : ℝ} {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
        {g : (Fin n → ℝ) → ℝ → ℝ} {S : (Fin n → ℝ) → ℝ},
        0 ≤ l → l < r → r ≤ 1 → T*(r-l) ≤ 2*R → StrongWindow f n l r C δ δ J →
        TieSlopes f n l r x D (ω n) A g S →
        let K := stepBudget n T (G n) l l r D 0
        ∃ E E' : Set ((Fin n → ℝ) × WindowPath l r), MeasurableSet E ∧ MeasurableSet E' ∧
          (stepData f n J).real E ≤ δ+8/(n:ℝ) ∧ (stepData f n J).real E' ≤ A ∧
          ∀ z ∉ E, let N := stepGaussian f T z.2
                   let q := stepLine f x (S z.1)
                   BoundedSlope l r D (g z.1) ∧
                   (∀ {j : ℕ} {y : ℕ → ℝ}, y 0 = l → y j = r →
                     (BestPath (latticeSites l (1/G n)) (histogramFee (leftCDF z.1) (g z.1) 0) y j ∨
                       BestPath (latticeSites l (1/G n)) (histogramFee N q 0) y j) →
                     stepCount (G n/T) j ≤ 3*K z.1) ∧
                   (z ∉ E' → StepWindow n T (G n) l l r 0 H (K z.1) (log (n:ℝ)/T) (ω n)
                     (leftCDF z.1) N (g z.1) q) := by
  have := hf.prob
  obtain ⟨H,hH,hcost⟩ := step_control hD hR.le hC.le (show (0:ℝ) ≤ 0+1 by norm_num)
  refine ⟨3*H,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hg.root,hg.fine.eventually_ge_atTop 1,hω,
    tie_small_price hg.fine hω hu ho H] with n hn ht hL ho' hs
  intro T l r x δ A J _ g S hl hlr hr hw hj hslopes K
  obtain ⟨_,U,V,hU,hV,hμU,hμV,hgood⟩ := hslopes
  obtain ⟨E,hE,hμ,he⟩ := hj.cost_event hf hn hl hr l (G n) hU
  refine ⟨E,Prod.fst ⁻¹' V,hE,hV.preimage measurable_fst,hμ.trans (add_le_add le_rfl hμU),?_,?_⟩
  · rw [← map_measureReal_apply measurable_fst hV,← Measure.fst,stepData_fst]
    exact hμV
  intro z hz
  obtain ⟨hzU,heq,hclose⟩ := he z hz
  obtain ⟨hg',hq,hgq⟩ := hgood z.1 hzU
  have hu' := div_nonneg (log_natCast_nonneg n) ht.le
  rw [mul_div_assoc] at hclose
  have both {v q : ℝ → ℝ} (hv : BoundedSlope l r D v) (hq : BoundedSlope l r D q)
      (hd : BoundedSlope l r (ω n) (v-q)) :
      StepWindow n T (G n) l l r 0 (3*H) (K z.1) (log (n:ℝ)/T) (ω n)
        (leftCDF z.1) (stepGaussian f T z.2) v q :=
    StepControl.window (hcost ht (cubeTime_cube n) hL hlr.le hw hu' hs.1 hv hq hd hclose)
      hn ht hL hH.le hu' ho' hs.2 hlr hv heq
  refine ⟨hg',?_,fun hz' => both hg' hq (hgq hz')⟩
  intro j y hyl hyr hy
  have hd (v : ℝ → ℝ) : BoundedSlope l r (ω n) (v-v) := by
    rw [sub_self]
    exact ⟨ho',continuousOn_const,differentiableOn_const _,fun _ _ => by simpa using ho'⟩
  have hz₀ : |(0:ℝ)| ≤ 0 := abs_zero.le
  rcases hy with ha|hb
  · exact (both hg' hg' (hd _) hz₀ hyl hyr (.inl (by simpa [samplePrice] using ha))).1
  · exact (both hq hq (hd _) hz₀ hyl hyr (.inr (by simpa [samplePrice] using hb))).1

end OracleCount.GridCone
