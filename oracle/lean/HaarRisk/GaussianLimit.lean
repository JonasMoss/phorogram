module
public import HaarRisk.PriceContinuity
public import HaarRisk.WhiteLocalization
public import HaarRisk.ConstantPrice
public import HaarRisk.RationalPhase
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}

open Information

def phaseIntegral (P f : ℝ → ℝ) (m : ℝ) :=
  ∫ x in (0:ℝ)..1, NodalGrid.price P m (deriv f x) (densityAmp f x ^ 2)

theorem uniform_phase {D : ℕ → ℝ → ℝ}
    (h : ∀ m : ℕ → ℝ, Tendsto (fun n => D n (m n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ m, |D n m| < ε := by
  have aux (n : ℕ) : ∃ m, |D n m| < ε → ∀ t, |D n t| < ε := by
    by_cases hh : ∀ t, |D n t| < ε
    · exact ⟨0,fun _ => hh⟩
    push Not at hh
    obtain ⟨m,hm⟩ := hh
    exact ⟨m,fun h => False.elim (hm.not_gt h)⟩
  choose m hm using aux
  filter_upwards [(h m).abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))]
    with n hn using hm n hn

private theorem gaussian_sandwich (hf : H1Density f) (hp : FieldProfile (whiteField hs) P)
    (hprice : ∀ m : ℕ → ℝ, Tendsto (fun J =>
      (nodalTarget J f P (m J) 1 - nodalTarget J f P (m J) 0) - phaseIntegral P f (m J))
      atTop (𝓝 0)) :
    Tendsto (fun m => gaussianRisk S f m - phaseIntegral P f m) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : 0 < ε/3 := by positivity
  have ht := uniform_phase (D := fun J m =>
    (nodalTarget J f P m 1 - nodalTarget J f P m 0) - phaseIntegral P f m) hprice h
  obtain ⟨J,hJ,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((white_approx hf hp.cut hs h).and ht)).exists
  obtain ⟨B,K,hy⟩ := white_pieces hp hJ f
  have hl : Tendsto (fun m => nodalRisk S J f m -
      (nodalTarget J f P m 1 - nodalTarget J f P m 0)) atTop (𝓝 0) :=
    (piecewise_localization hy hp).1
  filter_upwards [eventually_ge_atTop (1:ℝ),Metric.tendsto_nhds.mp hl _ h] with m hm hb
  rw [Real.dist_eq,sub_zero] at hb ⊢
  have ha := abs_le.mp (h₁ m hm)
  have hc := abs_lt.mp (h₂ m)
  rw [abs_lt] at hb ⊢
  constructor <;> linarith only [ha,hb,hc]

/-- The price of the nodal approximation converges, uniformly in the scale. -/
theorem nodal_price (hf : H1Density f) (hc : Continuous P) {s : ℝ} (hs : 0 < s)
    (hper : Function.Periodic P s) (m : ℕ → ℝ) : Tendsto (fun J =>
      (nodalTarget J f P (m J) 1 - nodalTarget J f P (m J) 0) - phaseIntegral P f (m J))
      atTop (𝓝 0) := by
  have hv := densityAmp_cont hf
  have hw : Tendsto (fun J : ℕ =>
      ∫ x in (0:ℝ)..1, (nodalNoise J f x - densityAmp f x)^2) atTop (𝓝 0) := by
    refine (nodal_noise_tendsto hf).congr fun J => ?_
    apply intervalIntegral.integral_congr
    intro x _
    exact sub_sq_comm _ _
  have hl := price_integrals (u := fun J => deriv (nodal J f)) (w := fun J => nodalNoise J f)
    hc hs hper hf.ac.intervalIntegrable_deriv hf.sq (hv.intervalIntegrable 0 1)
    ((hv.pow 2).intervalIntegrable 0 1) (fun J => (nodal_signal f J).int 0 1)
    (fun J => (nodal_signal f J).sq 0 1)
    (fun J => (nodal_signal (NodalGrid.amp f) J).int 0 1)
    (fun J => (nodal_signal (NodalGrid.amp f) J).sq 0 1)
    (slope_tendsto hf.ac hf.sq) hw (fun J => Real.log (m J))
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with J hJ
  rw [nodalTarget_eq hJ]
  rfl

/-- The same profile works for every fixed H¹ density, including densities with zeros. -/
theorem gaussian_phase_limit (hf : H1Density f) (hc : Continuous P)
    (hp : FieldProfile (whiteField hs) P) :
    Tendsto (fun m => gaussianRisk S f m - phaseIntegral P f m) atTop (𝓝 0) := by
  obtain ⟨s,h⟩ := ((whiteField hs).delay hp.cut).active
  exact gaussian_sandwich hf hp (nodal_price hf hc
    (((whiteField hs).delay hp.cut).pos _ h) (hp.periods s (AddSubgroup.subset_closure h)))

theorem gaussian_profile (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S),
      Function.Periodic P s) ∧ ∀ f, H1Density f →
      Tendsto (fun m => gaussianRisk S f m - phaseIntegral P f m) atTop (𝓝 0) := by
  obtain ⟨P,hc,hp⟩ := white_profile hs hne
  exact ⟨P,hc,hp.periods,fun _ hf => gaussian_phase_limit hf hc hp⟩

theorem gaussian_dense_limit (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, H1Density f → Tendsto (gaussianRisk S f) atTop (𝓝 (C * J f)) := by
  obtain ⟨C,hC,hp⟩ := white_constant_profile hs hne hd
  exact ⟨C,hC,fun _ hf => constant_price_limit hf C (gaussian_phase_limit hf continuous_const hp)⟩

/-- In particular a single asymmetric rational split, such as 2/5, suffices. -/
theorem gaussian_rational_limit (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hc : Nat.Coprime i j) (hne : i ≠ j)
    (h : (i:ℝ)/(i+j:ℝ) ∈ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, H1Density f → Tendsto (gaussianRisk S f) atTop (𝓝 (C * J f)) :=
  gaussian_dense_limit ⟨_,h⟩ hs (rational_dense hi hj hc hne h)

end OracleCount.HaarRisk
