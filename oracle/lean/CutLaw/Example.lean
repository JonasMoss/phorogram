module
public import CutLaw.Main
public import FactorFour.Example
import Mathlib.Tactic

/-! The limit law for the density 1/2 + x and two bins. The best cut is 1/2, the best heights are
3/4 and 5/4, and every constant is explicit. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised HistogramAIC.Linear

theorem half_best : BestCuts (tilt (1/2)) 2 (1/10) (even 2) :=
  tilt_best (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem half_dens : Density (tilt (1/2)) := tilt_density (by norm_num) (by norm_num)

theorem half_height : height (tilt (1/2)) (even 2) 0 = 3/4 ∧ height (tilt (1/2)) (even 2) 1 = 5/4 := by
  constructor <;>
  · unfold height mass width
    rw [tilt_int]
    norm_num [even]

theorem half_loss : loss (tilt (1/2)) (average (tilt (1/2)) (even 2)) = 1/48 := by
  rw [tilt_loss (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/10) half_best.mem]
  norm_num [width,even,Fin.sum_univ_two]

theorem half_curve {u : Fin 3 → ℝ} (hu : Moves u) :
    curve (fun t => loss (tilt (1/2)) (average (tilt (1/2)) t)) (even 2) u = u 1^2/4 := by
  obtain ⟨ρ,hρ,hn⟩ := near_mem half_best
  have hev : (fun r : ℝ => loss (tilt (1/2)) (average (tilt (1/2)) (even 2 + r • u))) =ᶠ[𝓝 0]
      fun r => 1/48 + u 1^2/4 * r^2 := by
    have hz : Tendsto (fun r : ℝ => ‖r • u‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => ‖r • u‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hz.eventually_lt_const hρ] with r hr
    rw [tilt_loss (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/10) (hn _ (hu.smul r) hr)]
    have h0 : u 0 = 0 := hu.1
    have h2 : u 2 = 0 := hu.2
    simp [width,even,Fin.sum_univ_two,h0,h2]
    ring
  rw [curve,hev.iteratedDeriv_eq 2]
  have d1 : deriv (fun r : ℝ => 1/48 + u 1^2/4 * r^2) = fun r => u 1^2/2 * r := by
    funext r
    refine ((((hasDerivAt_pow 2 r).const_mul (u 1^2/4)).const_add (1/48)).congr_deriv ?_).deriv
    norm_num; ring
  have d2 : deriv (fun r : ℝ => u 1^2/2 * r) 0 = u 1^2/2 := by
    simp
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [d1,d2]; ring

theorem half_path {u : Fin 3 → ℝ} (hu : Moves u) (p : Paths 2) :
    path (tilt (1/2)) (even 2) (fun j => 2 * jump (height (tilt (1/2)) (even 2)) j)
      (fun t => loss (tilt (1/2)) (average (tilt (1/2)) t)) p u = -(B (p 1) (u 1) + u 1^2/4) := by
  have h0 : u 0 = 0 := hu.1
  have h2 : u 2 = 0 := hu.2
  have hj : 2 * jump (height (tilt (1/2)) (even 2)) 1 = -1 := by
    have h : jump (height (tilt (1/2)) (even 2)) 1 =
      height (tilt (1/2)) (even 2) 0 - height (tilt (1/2)) (even 2) 1 := rfl
    rw [h,half_height.1,half_height.2]
    norm_num
  have hf : tilt (1/2) (even 2 1) = 1 := by norm_num [tilt,even]
  unfold path
  rw [half_curve hu,Fin.sum_univ_three]
  beta_reduce
  rw [h0,h2,hj,hf]
  simp only [mul_zero,B_zero,one_mul]
  ring

/-- **An example with every hypothesis verified.** Let the density be 1/2 + x and fit two bins of
width at least 1/10. For each two-sided Brownian motion B let V be the point where B(v) + v²/4 is
smallest; it is unique almost surely. There are measurable fits with training score within
1/(n+1) of the best, and for them the scaled errors of the cut 1/2, of the heights 3/4 and 5/4 and
of the loss 1/48 converge jointly in law to V, V/2, V/2 and V²/4. The mean loss converges at the
same scale to the mean of V²/4. -/
theorem half_law : haveI := half_dens.prob
    ∃ V : Paths 2 → ℝ, Measurable V ∧
      (∀ᵐ p ∂paths 2, ∀ v, v ≠ V p → B (p 1) (V p) + V p^2/4 < B (p 1) v + v^2/4) ∧
      ∃ T : ∀ n, (Fin n → ℝ) → Fin 3 → ℝ, (∀ n : ℕ, Fits (1/10) (1/((n:ℝ)+1)) (T n)) ∧
      TendstoInDistribution (fun (n : ℕ) X =>
          ((n:ℝ)^(1/3:ℝ) * (T n X 1 - 1/2),
            (n:ℝ)^(1/3:ℝ) * (tops X (T n X) 0 - 3/4),
            (n:ℝ)^(1/3:ℝ) * (tops X (T n X) 1 - 5/4),
            (n:ℝ)^(2/3:ℝ) * (loss (tilt (1/2)) (fitted X (T n X)) - 1/48))) atTop
        (fun p => (V p,V p/2,V p/2,V p^2/4)) (fun n => sampleLaw (tilt (1/2)) n) (paths 2) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLoss (tilt (1/2)) (T n) - 1/48)) atTop
        (𝓝 (∫ p, V p^2/4 ∂paths 2)) := by
  have := half_dens.prob
  obtain ⟨U,hUm,hU,h⟩ := square_law half_dens (by norm_num) le_rfl half_best
  choose T hT using fun n : ℕ => exists_fits (k := 2) (by norm_num : (0:ℝ) < 1/10) half_best.mem n
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  obtain ⟨h1,h2,_⟩ := h _ T tolerance hT
  refine ⟨fun p => U p 1,(measurable_pi_apply 1).comp hUm,?_,T,hT,?_,?_⟩
  · filter_upwards [hU] with p hp v hv
    have hm : Moves (![0,v,0] : Fin 3 → ℝ) := ⟨rfl,rfl⟩
    have := hp.best _ hm fun he => hv (congrFun he 1)
    rw [half_path hm,half_path hp.moves] at this
    have := neg_lt_neg_iff.mp this
    simpa using this
  · let Φ : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
      fun x => (x.1 1,x.2.1 0,x.2.1 1,x.2.2.1)
    have hΦ : Continuous Φ := by unfold Φ; fun_prop
    have hs : even 2 1 = 1/2 := by norm_num [even]
    refine (h1.continuous_comp hΦ).congr (fun n => ae_of_all _ fun X => ?_) ?_
    · simp only [Φ,Function.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,half_height.1,
        half_height.2,half_loss,hs]
    · filter_upwards [hU] with p hp
      have h0 : U p 0 = 0 := hp.moves.1
      have h2 : U p 2 = 0 := hp.moves.2
      have hf : tilt (1/2) (even 2 1) = 1 := by norm_num [tilt,even]
      have s0 : slope (tilt (1/2)) (even 2) (U p) 0 = U p 1/2 := by
        change ((tilt (1/2) (even 2 1) - height (tilt (1/2)) (even 2) 0) * U p 1 -
          (tilt (1/2) (even 2 0) - height (tilt (1/2)) (even 2) 0) * U p 0) /
            (even 2 1 - even 2 0) = _
        rw [half_height.1,h0,hf]
        norm_num [even]; ring
      have s1 : slope (tilt (1/2)) (even 2) (U p) 1 = U p 1/2 := by
        change ((tilt (1/2) (even 2 2) - height (tilt (1/2)) (even 2) 1) * U p 2 -
          (tilt (1/2) (even 2 1) - height (tilt (1/2)) (even 2) 1) * U p 1) /
            (even 2 2 - even 2 1) = _
        rw [half_height.2,h2,hf]
        norm_num [even]; ring
      simp only [Φ,Function.comp_apply,s0,s1,half_curve hp.moves]
  · rw [half_loss] at h2
    refine h2.trans_eq ?_
    congr 1
    exact integral_congr_ae (hU.mono fun p hp => half_curve hp.moves)

end OracleCount.FactorFour.CutLaw
