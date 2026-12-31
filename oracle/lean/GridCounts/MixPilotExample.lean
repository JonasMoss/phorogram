module
public import GridCounts.MixPilot
public import GridCounts.MixExample
import Mathlib.Tactic

/-! # A pilot with a sample-dependent tilt

For oracle/notes/ratio-one-general.md, §§1–3, Corollary 3. Perturb
the quadratic density by a multiple of t - 1/2. The coefficient
may use all the observations and has magnitude at most 1/(n+1).
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def tiltedQuadratic (b : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (n : ℕ) (z : Fin n → ℝ) (t : ℝ) :=
  quadraticDensity t + b n z / ((n:ℝ)+1) * (t-1/2)

variable {b : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem tilted_slopes (hb : ∀ n z, |b n z| ≤ 1) :
    PilotSlopes quadraticDensity (tiltedQuadratic b) := by
  refine ⟨3,by norm_num,?_⟩
  intro s ε η hs he hη
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/ε)]
    with n hn
  refine ⟨∅,MeasurableSet.empty,by simpa using hη.le,?_⟩
  intro z _
  let c := b n z / ((n:ℝ)+1)
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hle : |c| ≤ 1 ∧ |c| ≤ ε := by
    unfold c
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,div_le_iff₀ hp]
    have hε := (div_le_iff₀ he).mp hn
    constructor <;> linarith [hb n z,Nat.cast_nonneg (α := ℝ) n]
  have hd (t : ℝ) : deriv (tiltedQuadratic b n z) t = deriv quadraticDensity t + c := by
    have hq : DifferentiableAt ℝ quadraticDensity t := by unfold quadraticDensity; fun_prop
    have ha := ((hasDerivAt_id' t).sub_const (1/2)).const_mul c
    have h := (hq.hasDerivAt.add ha).deriv
    rw [mul_one] at h
    exact h
  constructor
  · refine ⟨by norm_num,by unfold tiltedQuadratic quadraticDensity; fun_prop,
      by unfold tiltedQuadratic quadraticDensity; fun_prop,?_⟩
    intro t ht
    rw [hd,quadratic_deriv,abs_le]
    constructor <;> linarith [ht.1,ht.2,(abs_le.mp hle.1).1,(abs_le.mp hle.1).2]
  · intro t _
    rw [hd,add_sub_cancel_left]
    exact hle.2

theorem tilted_windows (hb : ∀ n z, |b n z| ≤ 1) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ {ζ R η : ℝ}, 0 < ζ → 12*ζ ≤ 1 → 0 < R → 0 < η →
      ∀ᶠ n in atTop, ∃ k m p, 0 < k ∧ p = 1 ∧
        ∃ v : GuardedCover n k m p (cubeTime n) (visitGrid n) 0 (1/2) ζ R quadraticDensity,
          v.PilotComparison (G := ⌊cubeTime n ^ 2⌋₊) (tiltedQuadratic b n) η
            ((K/R + K*ζ + F*(1/2:ℝ)^((8:ℝ)/15)) *
              (cubeTime n*(visitGrid n/cubeTime n)^((1:ℝ)/5))) := by
  obtain ⟨M,hM,hs⟩ := (tilted_slopes hb).long quadratic_smooth
  obtain ⟨K,F,hK,hF,hw⟩ := quadratic_windows hM
  refine ⟨K,F,hK,hF,?_⟩
  intro ζ R η hz hz' hR hη
  obtain ⟨ρ,hρ,_,he⟩ := hw hz hz'
  filter_upwards [integer_sample_regime.size,he hR (half_pos hη),hs hρ (half_pos hη)]
    with n hn hv hp
  obtain ⟨_,k,m,p,hk,hp',v,hc⟩ := hv
  obtain ⟨A,ha,hprob,hq⟩ := hp
  exact ⟨k,m,p,hk,hp',v,GuardedCover.Comparison.pilot (G := ⌊cubeTime n ^ 2⌋₊)
    hc quadratic_smooth.continuousOn (Nat.cast_pos.mp hn) hM hρ ha hprob hq⟩

end OracleCount.GridCone
