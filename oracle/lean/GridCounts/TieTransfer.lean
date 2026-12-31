module
public import GridCounts.TieIdeal
public import GridCounts.TieClipMean
public import GridCounts.CostAgreement
public import GridCounts.TieCoupling
import Mathlib.Tactic

/-! # From the independent law back to the true near-tie count

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
The count budget and long-bin bound live on the sample. Only a clipped
near-tie count passes through the coupling of the path and slope.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n k : ℕ}
  {l r G x R m A K B H η δ ε w : ℝ} {t : Fin (k+1) → Icc l r}
  {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
  {S V W : (Fin n → ℝ) → ℝ} {E E' : Set ((Fin n → ℝ) × WindowPath l r)}
  {diff : ((Fin n → ℝ) × WindowPath l r) → ℝ}

theorem stepData_sample (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J] :
    MeasurePreserving Prod.fst (stepData f n J) (iidLaw (densLaw f) n) :=
  ⟨measurable_fst,stepData_fst f n J⟩

private theorem lift_second (hi : Integrable (fun X => V X ^ 2) (iidLaw (densLaw f) n))
    (hv : (∫ X, V X ^ 2 ∂iidLaw (densLaw f) n) ≤ H) (a : ℝ) :
    Integrable (fun z => (a*V z.1)^2) (stepData f n J) ∧
      (∫ z, (a*V z.1)^2 ∂stepData f n J) ≤ a^2*H := by
  have hx := stepData_sample f n J
  simp only [mul_pow]
  refine ⟨(hx.integrable_comp_of_integrable hi).const_mul _,?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
  rw [← hx.map_eq] at hi hv
  rwa [integral_map hx.aemeasurable hi.aestronglyMeasurable] at hv

theorem tie_transfer (ht : WindowGrid (cubeTime n) (G/cubeTime n) x R t)
    (hs : (latticeSites l (1/G) ∩ Icc l r).Finite) (hR : 0 < R)
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hp : WindowGaussian f l r (cubeTime n) J.snd) (hag : WindowAgreement f n l r δ J S)
    (hS : Measurable S) (hK : 0 < K) (he : 0 ≤ ε)
    (hA : 0 < A) (hw : w = A*(G/cubeTime n)^(-(2:ℝ)/5))
    (hmW : Measurable W) (hw₀ : ∀ X, 0 ≤ W X)
    (hiW : Integrable (fun X => W X ^ 2) (iidLaw (densLaw f) n))
    (hB : (∫ X, W X ^ 2 ∂iidLaw (densLaw f) n) ≤ B)
    (hmV : Measurable V) (hv₀ : ∀ X, 0 ≤ V X)
    (hiV : Integrable (fun X => V X ^ 2) (iidLaw (densLaw f) n))
    (hH : (∫ X, V X ^ 2 ∂iidLaw (densLaw f) n) ≤ H/w)
    (hE : MeasurableSet E) (hη : (stepData f n J).real E ≤ η)
    (hE' : MeasurableSet E') (hδ : (stepData f n J).real E' ≤ δ)
    (hd : Measurable diff) (hd₀ : ∀ z, 0 ≤ diff z)
    (hb : ∀ᵐ z ∂stepData f n J, diff z ≤ 2*R*(G/cubeTime n)+1 ∧
      (z ∉ E → diff z ≤ 6*W z.1 ∧ (z ∉ E' → W z.1 ≤ K →
        diff z ≤ (G/cubeTime n)^(-(1:ℝ)/5) *
          (nearCount hs n (cubeTime n) x w ε f (z.2,S z.1) + 4*V z.1)))) :
    Integrable diff (stepData f n J) ∧
      (∫ z, diff z ∂stepData f n J) ≤ (2*R*(G/cubeTime n)+1)*η + 6*B/K +
        (G/cubeTime n)^(-(1:ℝ)/5)*tieMeanBound (G/cubeTime n) R m w ε +
        6*K*δ + 4*√(H/A) + 6*K*δ := by
  let Λ := G/cubeTime n
  let a := Λ^(-(1:ℝ)/5)
  have hΛ : 0 < Λ := ht.mesh
  have hw' : w = A*a^2 := by
    unfold a Λ
    rw [← rpow_mul_natCast ht.mesh.le,show -(1:ℝ)/5*(↑(2:ℕ):ℝ) = -2/5 by norm_num]
    exact hw
  have ha : 0 < a := Real.rpow_pos_of_pos hΛ _
  have hw₁ : 0 < w := hw'.symm ▸ by positivity
  let ν := (iidLaw (densLaw f) n).map S
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  obtain ⟨L,_,h₁,h₂,h₃⟩ := hag
  rw [← stepData_pair f n J hS] at h₁
  have hτ := hp.ideal_near_mean ht hs hf hm hmin (cubeTime_cube n) hw₁ he ν
  have hu := mul_le_mul_of_nonneg_left hτ ha.le
  rw [← integral_const_mul] at hu
  obtain ⟨hwi,hwb⟩ := lift_second (J := J) hiW hB 1
  simp only [one_pow,one_mul] at hwi hwb
  obtain ⟨hvi,hvb⟩ := lift_second (J := J) hiV hH a
  rw [hw',show a^2*(H/(A*a^2)) = H/A by field_simp] at hvb
  refine tie_clip_mean (τ := fun z => a*nearCount hs n (cubeTime n) x w ε f z)
    (Y := fun z => (z.2,S z.1)) (measurable_snd.prodMk (hS.comp measurable_fst))
    h₁ h₂ h₃ (measurable_const.mul (measurable_nearCount hs)) ?_
    ((integrable_nearCount hs _).const_mul a) hu hK
    (by have := ht.mesh; positivity) (hmW.comp measurable_fst) (fun z => hw₀ z.1)
    hwi hwb (measurable_const.mul (hmV.comp measurable_fst))
    (fun z => mul_nonneg ha.le (hv₀ z.1)) hvi hvb hE hη hE' hδ hd hd₀ ?_
  · intro z
    unfold nearCount
    positivity
  filter_upwards [hb] with z hz
  refine ⟨hz.1,fun h => ⟨(hz.2 h).1,fun h' hk => ((hz.2 h).2 h' hk).trans_eq ?_⟩⟩
  simp only [Pi.mul_apply,Function.comp_apply,a,Λ]
  ring

end OracleCount.GridCone
