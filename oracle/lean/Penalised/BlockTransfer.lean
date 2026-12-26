module
public import Penalised.BlockBridge
public import Penalised.BlockCompare
import Mathlib.Tactic

/-! Combining count, clock and drift errors before taking the infimum. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n J : ℕ} {f b : ℝ → ℝ} {X : Fin n → ℝ}
  {x w F θ A D R S p q : ℝ} {W : Path}

theorem empiricalBlock_transfer
    (hf : H1Density f) (hn : 0 < n) (hw : 0 < w) (hF : 0 < F)
    (hx : 0 ≤ x) (hr : x+w*J ≤ 1) (hq : |q| ≤ 1/2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hcount : ∀ y ∈ Icc (0:ℝ) 1,
      |n*(leftCDF X y - prim (ext f) y) - √(n:ℝ)*b (prim (ext f) y)| ≤ D)
    (hclock : ∀ t ∈ Icc (0:ℝ) J, |clockIncrement f b x w F t - W t| ≤ R)
    (hsig : ∀ t ∈ Icc (0:ℝ) J, |truePath f n x w F t - θ*t| ≤ S)
    (hZ : ∀ t ∈ Icc (0:ℝ) J, |observation W θ t| ≤ A)
    (hb : ∀ t ∈ Icc (0:ℝ) J, |θ*t| ≤ A) :
    let δ := 2*D / √(n*w*F) + R + (J+1:ℝ)*S
    |empiricalBlockValue f X x w F p q J -
      F * (value θ p q J W - baseline W θ 0 J)| ≤
    J * (penaltyError n w F p (A+δ) + 18*F*δ*(A+δ)) := by
  intro δ
  have hright (t : ℝ) (ht : t ∈ Icc (0:ℝ) J) : x+w*t ≤ 1 :=
    le_trans (by have := ht.2; gcongr) hr
  have ha : ContinuousOn (truePath f n x w F) (Icc (0:ℝ) J) := by
    apply continuousOn_const.mul
    apply ContinuousOn.sub _ continuousOn_const
    apply hf.ac.continuousOn.comp (show ContinuousOn (fun t => x+w*t) _ by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one]
    exact ⟨by have := ht.1; dsimp; positivity, hright t ht⟩
  have hδ : S ≤ δ := by
    unfold δ
    have : 0 ≤ 2*D / √(n*w*F) := by positivity
    nlinarith [show 0 ≤ (J:ℝ)*S by positivity]
  refine empiricalBlockValue_bound hn hw hF hA (hS.trans hδ) hq ha ?_
    (fun t ht => (hsig t ht).trans hδ) hZ hb
  intro t ht
  have h₁ := empiricalPath_bridge hf hn hw hF hx ht.1 (hright t ht) hcount
  have ht₀ := ht.1
  have h₂ : |(∫ z in (0:ℝ)..t, truePath f n x w F z) - θ*t^2/2| ≤ S*t := by
    have hi : IntervalIntegrable (truePath f n x w F) volume 0 t :=
      (ha.mono (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [show θ*t^2/2 = ∫ z in (0:ℝ)..t, θ*z by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring,
      ← intervalIntegral.integral_sub hi ((show Continuous (fun z : ℝ => θ*z) by fun_prop).intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := t) (f := fun z => truePath f n x w F z - θ*z)
      (C := S) (by
        intro z hz
        rw [uIoc_of_le ht₀] at hz
        exact (Real.norm_eq_abs _).trans_le (hsig z ⟨hz.1.le,hz.2.trans ht.2⟩))
    simpa [abs_of_nonneg ht₀] using h
  have h₃ := hclock t ht
  unfold observation
  unfold δ
  have := mul_le_mul_of_nonneg_left ht.2 hS
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end OracleCount.Penalised.Local
