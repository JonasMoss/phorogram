module

public import PseudoRegular.RunLocal
public import PseudoRegular.RunOsc
import Mathlib.Tactic

/-! # Successive choices of the three oscillation scales -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {θ : ℝ}

private theorem toOscOn {n N T J k : ℕ} {X : Fin n → ℝ} {ω h : ℝ}
    (ho : RunOsc f X N T k J ω) (hh : h ≤ 1/(k:ℝ)) :
    OscOn f X ((J:ℝ)/N) (((J:ℝ)+1)/N) (1/((N:ℝ)*T)) h ω := by
  intro x y hx hy hxy
  apply ho x y hx (sub_nonneg.mp hxy.1) hy
  refine hxy.2.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_)
  rw [one_div, inv_mul_eq_div]

theorem run_errors (hD : Dens f g) (hg : LocalGood θ f g) : RunErrors θ f g := by
  obtain ⟨M,hM,hb⟩ := block_errors
  refine ⟨M,hM,?_⟩
  intro T ε η ς hT he he' hη hη' hς
  have ht : 0 < T := by omega
  let W := η/100
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨k₁,hk₁,h₁⟩ := ((eventually_gt_atTop 0).and
    (osc_small hD ht (show 0 < ς*(ε*(W/2)^2)/24 by positivity))).exists
  let ρ := min (1/(k₁:ℝ)/2) (ε*W/4)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr₁ : 2*ρ ≤ 1/(k₁:ℝ) := by linarith [show ρ ≤ 1/(k₁:ℝ)/2 from min_le_left _ _]
  obtain ⟨k₂,hk₂,h₂⟩ := ((eventually_gt_atTop 0).and
    (osc_small hD ht (show 0 < ς*(ε*ρ^2)/24 by positivity))).exists
  let d := min (1/(k₂:ℝ)/2) (ε*ρ/2)
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : 2*d ≤ 1/(k₂:ℝ) := by linarith [show d ≤ 1/(k₂:ℝ)/2 from min_le_left _ _]
  obtain ⟨k,hk,hfine,h₃⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(ε*d)))).and
      (osc_small hD ht (show 0 < ς*(ε*d^2)/24 by positivity)))).exists
  let K := ⌈(T:ℝ)/ρ⌉₊
  have hwid : Widths T k K ε η W ρ d := by
    refine ⟨hw,hr,hd,by unfold W; linarith,?_,?_,?_,Nat.le_ceil _⟩
    · linarith [show ρ ≤ ε*W/4 from min_le_right _ _]
    · linarith [show d ≤ ε*ρ/2 from min_le_right _ _]
    · rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < ε*d)).mp hfine
  refine ⟨k*K.factorial,Nat.mul_pos hk (Nat.factorial_pos _),?_⟩
  filter_upwards [eventually_gt_atTop 0, h₁,h₂,h₃,hb f g hD T k hT hk] with n hn a b c r
  intro J hJ
  obtain ⟨ω₁,p₁,i₁,m₁,e₁⟩ := a J hJ
  obtain ⟨ω₂,p₂,i₂,m₂,e₂⟩ := b J hJ
  obtain ⟨ω₃,p₃,i₃,m₃,e₃⟩ := c J hJ
  obtain ⟨ω,R,_,pr,_,ir,er,_,mr⟩ := r J hJ
  have I₁ := (i₁.const_mul 8).div_const (ε*(W/2)^2)
  have I₂ := (i₂.const_mul 8).div_const (ε*ρ^2)
  have I₃ := (i₃.const_mul 8).div_const (ε*d^2)
  refine ⟨fun X => oscCost ε W ρ d (ω₁ X) (ω₂ X) (ω₃ X) * T,R,?_,pr,
    ((I₁.add I₂).add I₃).mul_const _,ir,?_,?_,mr⟩
  · intro X
    specialize p₁ X
    specialize p₂ X
    specialize p₃ X
    unfold oscCost
    positivity
  · filter_upwards [e₁,e₂,e₃,er] with X h₁' h₂' h₃' hr'
    exact hg hn hJ hT hk he he' hη' hwid (p₁ X) (p₂ X) (p₃ X) hr'
      (toOscOn h₁' hr₁) (toOscOn h₂' hd₂) (toOscOn h₃' le_rfl)
  · have hdiv : ∀ {A u : ℝ}, 0 < A → u ≤ ς*A/24 → 8*u/A ≤ ς/3 := by
      intro A u ha hu
      exact (div_le_iff₀ ha).mpr (by linarith)
    unfold oscCost
    rw [integral_mul_const,mul_comm (T:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have eq := integral_add (I₁.add I₂) I₃
    simp only [Pi.add_apply] at eq
    rw [eq,integral_add I₁ I₂]
    simp only [integral_div,integral_const_mul]
    linarith [hdiv (by positivity) m₁,hdiv (by positivity) m₂,hdiv (by positivity) m₃]

end OracleCount.PseudoRegular
