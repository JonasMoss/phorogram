module
public import GridCounts.ConeBrownian
public import GridCounts.ConeBrownianGrid

/-! # The omitted radius on a sampled Brownian path

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Recenter the Brownian
window at the first grid point. Subtracting this random constant preserves
all comparisons at the minimum, including ties.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} {S : Set ℝ} {g : ℕ → ℝ} {N M : ℕ} {u : ℝ}

/-- The Brownian path in units of one standard step. -/
def trialWalk (W : ℝ≥0 → Ω → ℝ) (A : ℝ) (g : ℕ → ℝ) (u : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  relativePath W A ω (g i) / √u

theorem trialWalk_central (W : ℝ≥0 → Ω → ℝ) (A : ℝ) (d : SpikeGrid S g N u)
    (cover : ∀ z ∈ S, |z-1/2| ≤ 1/10^11 → ∃ i ≤ N, g i = z) :
    CentralGrid S g N u (√u) (relativePath W A) (trialWalk W A g u) := by
  have hu := Real.sqrt_pos.mpr d.mesh
  refine ⟨hu, d.mesh, cover, fun i hi j hj => (d.width i hi j hj).le, ?_⟩
  intro ω i _ j _
  unfold trialWalk
  rw [← sub_div, mul_div_cancel₀ _ hu.ne']

variable [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- A near tie within M steps costs at most a constant times the square
root of the physical radius, uniformly in the mesh and the time origin. -/
theorem sampled_bad (h : IsBrownianReal W P) {A κ : ℝ}
    (ha : A ≤ g 0) (d : SpikeGrid S g N u) (hM : 0 < M) (hN : 128*M ≤ N)
    (hk : u*M ≤ κ) :
    P.real (badTip (trialWalk W A g u) N M (300001*u/√u)) ≤
      800*(96*(2:ℝ)^2)^5 * 300001 * √κ := by
  have := (h.toIsPreBrownianReal.hasLaw_sub 0 1).isProbabilityMeasure
  have hn : 0 < N := by omega
  have hu := d.mesh
  have hr := Real.sqrt_pos.mpr hu
  let a := g 0 - A
  let c := √(u*N)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = u*N := Real.sq_sqrt (by positivity)
  have hb := window_bad_sharp h (sub_nonneg.mpr ha) hc hM hN
    (show 0 ≤ 300001*c by positivity)
  refine le_trans ?_ (hb.trans ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [windowMk_ae h a (c^2)] with ω hw
    rintro ⟨i,j,hi1,hi2,hj,hij,hd,hmin,hnear⟩
    let f := c⁻¹ • windowMk h a (c^2) ω
    have he (k : ℕ) (hk : k ≤ N) :
        c * f (meshPoint N k) = √u * trialWalk W A g u k ω - relativePath W A ω (g 0) := by
      have ht : a + c^2*(meshPoint N k).val = g k - A := by
        rw [meshPoint_val hk, hc2, d.regular k hk]
        unfold a
        field_simp
        ring
      simp only [f, smul_apply, smul_eq_mul, hw, ht, mul_inv_cancel_left₀ hc.ne',
        trialWalk, relativePath, a, mul_div_cancel₀ _ hr.ne', sub_sub_sub_cancel_right]
    have hi : i ≤ N := by omega
    refine ⟨i,j,hi1,hi2,hj,hij,hd,?_,?_⟩
    · intro k hk
      change f (meshPoint N i) ≤ f (meshPoint N k)
      rw [← mul_le_mul_iff_right₀ hc, he i hi, he k hk]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hmin k hk) hr.le) _
    · change f (meshPoint N j) ≤ f (meshPoint N i) + (300001*c/N) * (Nat.dist i j : ℝ)
      have hcoef : c*(300001*c/N) = √u * (300001*u/√u) := by
        rw [mul_div_cancel₀ _ hr.ne']
        field_simp
        rw [hc2, mul_comm]
      rw [← mul_le_mul_iff_right₀ hc, mul_add, ← mul_assoc, hcoef, he j hj, he i hi]
      linarith only [mul_le_mul_of_nonneg_left hnear hr.le]
  · have hscale : 300001*c/√N * √M = 300001*√(u*M) := by
      unfold c
      rw [Real.sqrt_mul hu.le, Real.sqrt_mul hu.le, ← mul_assoc,
        mul_div_cancel_right₀ _ (by positivity), mul_assoc]
    rw [hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) (by positivity)

end OracleCount.GridCone
