module
public import Penalised.FastJunction
import Mathlib.Tactic

/-! Sufficient piecewise slope assumptions for centred score control. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open MeasureTheory Set Real Bias
open scoped NNReal

private theorem variation_le {e : ℝ × ℝ} (he : Inside e) {F : ℝ → ℝ} {K : ℝ≥0}
    (h : LipschitzOnWith K F (Icc e.1 e.2)) :
    variationCost F e ≤ K*(e.2-e.1) := by
  have h' : LipschitzOnWith K F (uIcc e.1 e.2) := by rwa [uIcc_of_le he.2.1.le]
  have hi := h'.absolutelyContinuousOnInterval.intervalIntegrable_deriv.abs
  have hp (x) (hx : x ∈ Ioo e.1 e.2) : |deriv F x| ≤ (K:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) h
  simpa only [variationCost,intervalIntegral.integral_const,smul_eq_mul,mul_comm (K:ℝ)] using
    intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le hi intervalIntegrable_const hp

theorem geometry_of_slopes {f g : ℝ → ℝ} {γ k s : ℝ} {K : ℝ≥0} {Z : Finset ℝ}
    (hf : Continuous f) (hg : 0 ≤ γ) (hk : 0 < k) (hs : 0 < s)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hcurv : ∀ x ∈ Icc (0:ℝ) 1, k ≤ f x^(γ-1))
    (hK : LipschitzOnWith K (psi γ ∘ f) (Icc (0:ℝ) 1))
    (hpieces : ∀ e : ℝ × ℝ, Inside e → interiorCuts Z e = ∅ →
      (∀ x ∈ Icc e.1 e.2, f x = f e.1) ∨
      (∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x ∧ s^2 ≤ g x^2)) :
    Geometry f γ K (1+12*(K:ℝ)^2/(k*s^2)) Z := by
  refine ⟨(show LipschitzOnWith K (psi γ ∘ f) (uIcc (0:ℝ) 1) by
    rwa [uIcc_of_le zero_le_one]).absolutelyContinuousOnInterval,
    hpos,K.coe_nonneg,by positivity,?_⟩
  intro e he hz
  have sub := Icc_subset_Icc he.1 he.2.2
  have hw := sub_pos.mpr he.2.1
  have hv := variation_le he (hK.mono sub)
  have hn : 0 ≤ variationCost (psi γ ∘ f) e :=
    intervalIntegral.integral_nonneg he.2.1.le fun _ _ => abs_nonneg _
  have hgap (t : ℝ) (ht : ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2,
      t^2*(x-y)^2 ≤ (f x-f y)^2) :
      k*(t^2*(e.2-e.1)^3/12) ≤ Bias.gap f (phi γ) e := by
    refine gap_floor hf ((phi_cont hg).comp hf) he (ψ := psi γ) hk.le ?_ ht
    intro x hx
    obtain ⟨y,hy,hy'⟩ := avg_attained hf he
    have hy'' := Ioo_subset_Icc_self hy
    rw [← hy']
    apply curvature hg (hpos _ (sub hx)) (hpos _ (sub hy''))
    intro z hz
    obtain ⟨u,hu,rfl⟩ := intermediate_value_uIcc (a := x) (b := y) hf.continuousOn hz
    exact hcurv u (sub (uIcc_subset_Icc hx hy'' hu))
  refine ⟨hv,?_⟩
  rcases hpieces e he hz with h|h
  · have hflat : LipschitzOnWith 0 (psi γ ∘ f) (Icc e.1 e.2) := by
      intro x hx y hy
      simp [h x hx,h y hy]
    have hzero := variation_le he hflat
    simp only [NNReal.coe_zero,zero_mul] at hzero
    have hnn := hgap 0 (fun x _ y _ => by simpa using sq_nonneg (f x-f y))
    norm_num at hnn
    rw [le_antisymm hzero hn,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (by positivity) hnn
  have h1 := hgap s (secants hf (fun x hx => ⟨g x,(h x hx).1,(h x hx).2⟩))
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hv 2) hw.le
  have hn' : 0 ≤ Bias.gap f (phi γ) e := (by positivity : 0 ≤ k*(s^2*(e.2-e.1)^3/12)).trans h1
  rw [add_mul,one_mul]
  refine le_trans ?_ (le_add_of_nonneg_left hn')
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < k*s^2)]
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ k*s^2 by positivity),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (K:ℝ))]

end OracleCount.Penalised.Extreme.Fast
