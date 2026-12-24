module
public import HaarRisk.CountComparison
public import HaarRisk.BridgeShift
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}
open Information ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ}

def slopeNorm (f : ℝ → ℝ) := √(slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)))
def levelNorm (f : ℝ → ℝ) := √(slopeEnergy (ext f))

private theorem comparison_square {a b c d z m ρ η u v : ℝ} (hm : 0 < m)
    (h : |a-b| ≤ 2*d/(η*ρ)+ρ*u) (k : |c-b| ≤ |z/√m| * v) :
    (a-c)^2 ≤ 4*(2/(η*ρ))^2*d^2 + 4*(ρ*u)^2 + (2*v^2/m)*z^2 := by
  have hl := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hk := sq_le_sq' (abs_le.mp k).1 (abs_le.mp k).2
  rw [mul_pow,sq_abs,div_pow,Real.sq_sqrt hm.le] at hk
  rw [show 2*v^2/m*z^2 = 2*(z^2/m*v^2) by ring]
  rw [show 4*(2/(η*ρ))^2*d^2 = 4*(2*d/(η*ρ))^2 by ring]
  nlinarith only [hl,hk,sq_nonneg (a-b+(c-b)),sq_nonneg (2*d/(η*ρ)-ρ*u)]

theorem comparison_bound (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, H1Density f → ∀ {n : ℕ}, 0 < n →
      1 ≤ widthScale n → ∀ {ρ : ℝ}, 0 < ρ → η*ρ ≤ widthScale n →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {r : ℝ} {X Y D Z}, CountComparison μ f n r X Y D Z →
        |√(empiricalRisk S f n) - √(gaussianRisk S f (widthScale n))| ≤
          √(4*(2/(η*ρ))^2*r + 4*(ρ*slopeNorm f)^2 + 2*levelNorm f^2/widthScale n) := by
  obtain ⟨η,hη,ht⟩ := empirical_transport S hs
  refine ⟨η,hη,?_⟩
  intro f hf n hn hm ρ hρ hw Ω _ μ _ r X Y D Z h
  let m := widthScale n
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let L := fun x : Fin n → ℝ => dictLoss f x (fractionCuts S) 0
  let V := fun y : ℝ → ℝ => oracleValue (fractionCuts S) (ext f) y m
  let W := fun ω t => whiteProcess (densityAmp f) m t ω
  have hx := density_clock hf m hm
  have hw' : MeasurePreserving W whiteLaw (whiteLaw.map W) :=
    ⟨Measurable.of_eval (fun i => hx.measurable i),rfl⟩
  have hl : Measurable L := dictLoss_measurable hf (fractionCuts S) 0 n
  have hv : Measurable V := oracle_measurable (fractionCuts S) (ext f) m (X := fun t (y : ℝ → ℝ) => y t) (fun t => measurable_pi_apply t)
  have hi : Integrable (V ∘ Y) μ := (h.noise.integrable_comp hv.aestronglyMeasurable).mpr
    ((hw'.integrable_comp hv.aestronglyMeasurable).mp
      (oracle_integrable (fractionCuts S) (ext f) m (X := whiteProcess (densityAmp f) m) hx.measurable (hx.integrable_sq 0 1)))
  let E := fun ω => (√(L (X ω)) - √(V (Y ω)))^2
  let A := 4*(2/(η*ρ))^2
  let B := 4*(ρ*slopeNorm f)^2
  let C := 2*levelNorm f^2/m
  let R := fun ω => A*(m*m/n*D ω)^2 + B + C*Z ω^2
  have hR : Integrable R μ := ((h.error.const_mul A).add (integrable_const B)).add
    (h.normal.const_mul C)
  have he : E ≤ᵐ[μ] R := by
    filter_upwards [h.diff] with ω hω
    let G := fun x => Y ω x - Z ω / √m * prim (ext f) x
    have h₁ := ht hf hn (X ω) G ρ (m/n*D ω) hρ hw hω
    rw [show 2*(m/n*D ω)*widthScale n = 2*(m*m/n*D ω) by unfold m; ring] at h₁
    have h₂ := oracle_bridge_shift (fractionCuts S) (ext f) G m (Z ω / √m) hf.dens.cont
    simp only [G,sub_add_cancel] at h₂
    exact comparison_square (d := m*m/n*D ω) (z := Z ω) (η := η) (ρ := ρ) (u := slopeNorm f) (v := levelNorm f) hm' h₁ h₂
  have hiE : Integrable E μ := by
    have hme : Measurable E := (((hl.comp h.sample.measurable).sqrt.sub
      (hv.comp h.noise.measurable).sqrt).pow_const 2)
    exact hR.mono' hme.aestronglyMeasurable (he.mono fun ω hω =>
      by rw [Real.norm_of_nonneg (show 0 ≤ E ω from sq_nonneg _)]; exact hω)
  have H := (root_mean (hl.comp h.sample.measurable) (hv.comp h.noise.measurable)
    (fun ω => dictLoss_nonneg f (X ω) (fractionCuts S) 0) (fun ω => oracle_nonneg (fractionCuts S) (ext f) (Y ω) m) hi hiE).2
  rw [h.sample.hasLaw.integral_comp hl.aestronglyMeasurable,
    h.noise.hasLaw.integral_comp hv.aestronglyMeasurable,
    ← hw'.hasLaw.integral_comp hv.aestronglyMeasurable] at H
  refine H.trans (Real.sqrt_le_sqrt ((integral_mono_ae hiE hR he).trans ?_))
  have hiAB : Integrable (fun ω => A*(m*m/n*D ω)^2 + B) μ :=
    (h.error.const_mul A).add (integrable_const B)
  unfold R
  rw [integral_add hiAB (h.normal.const_mul C),
    integral_add (h.error.const_mul A) (integrable_const B),integral_const_mul,
    integral_const B,probReal_univ,one_smul,integral_const_mul C,h.second,mul_one]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left h.bound
    (show 0 ≤ A by unfold A; positivity)) _) _

end OracleCount.HaarRisk
