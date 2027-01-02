module
public import Penalised.FastTaylor
import Mathlib.Tactic

/-! Penalised power scores at fast widths. The centred linear term is retained exactly. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Bias MeasureTheory Real Set Filter Topology

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {D E : Bins}
  {a A γ ρ d L w r δ : ℝ} {K C : ℝ → ℝ}

def criterion (γ price : ℝ) (X : Fin n → ℝ) (D : Bins) :=
  (n:ℝ)*(∑ e ∈ D, (e.2-e.1)*phi γ (sampleHeight X e.1 e.2)) - price*penalty γ X D

def linearTerm (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  (n:ℝ)*(∑ e ∈ D, psi γ (avg f e) * (sampleMass X e.1 e.2 - (prim f e.2-prim f e.1)))

def tangentSum (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) :=
  (∑ i, psi γ (f (X i))) - (n:ℝ)*(∫ x in (0:ℝ)..1, f x * psi γ (f x))

def baseline (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) :=
  (n:ℝ)*(∫ x in (0:ℝ)..1, phi γ (f x)) + tangentSum γ f X

def cross (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (d L : ℝ) (D : Bins) :=
  (tangentSum γ f X - linearTerm γ f X D)/(d*L)

def fluctuation (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (d L : ℝ) (D : Bins) :=
  noise (densLaw f) X D (powerWeight f γ)/(d*L)

def tally (γ : ℝ) (f : ℝ → ℝ) (d : ℝ) (D : Bins) := total D (powerWeight f γ)/d

def proxy (γ ρ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (d L : ℝ) (D : Bins) :=
  scaledBias f γ d D - fluctuation γ f X d L D + ρ*tally γ f d D

def allowance (A r : ℝ) (K C : ℝ → ℝ) (γ ρ : ℝ) (f : ℝ → ℝ)
    (X : Fin n → ℝ) (d L : ℝ) (D : Bins) :=
  K γ*r*fluctuation γ f X d L D + |ρ| *(C γ*r*tally γ f d D + A^γ/d)

theorem exact_score (hf : Continuous f) (hg : 0 ≤ γ) (hD : FreePartition D)
    (X : Fin n → ℝ) (price : ℝ) :
    baseline γ f X - criterion γ price X D =
      (n:ℝ)*total D (Bias.gap f (phi γ)) + (tangentSum γ f X - linearTerm γ f X D)
      - total D (empiricalGap γ f X) + price*penalty γ X D := by
  have hi : IntervalIntegrable (fun x => phi γ (f x)) volume 0 1 :=
    ((phi_cont hg).comp hf).intervalIntegrable _ _
  have he : (n:ℝ)*(∫ x in (0:ℝ)..1, phi γ (f x)) =
      (n:ℝ)*total D (Bias.gap f (phi γ)) - linearTerm γ f X D -
      total D (empiricalGap γ f X) +
      (n:ℝ)*(∑ e ∈ D, (e.2-e.1)*phi γ (sampleHeight X e.1 e.2)) := by
    rw [← sum_integral_eq hD hi]
    unfold total linearTerm
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hw := sub_pos.mpr (hD.proper _ he).2.1
    have h₁ : (e.2-e.1)*avg f e = prim f e.2 - prim f e.1 := mul_div_cancel₀ _ hw.ne'
    have h₂ : (e.2-e.1)*sampleHeight X e.1 e.2 = sampleMass X e.1 e.2 := mul_div_cancel₀ _ hw.ne'
    unfold Bias.gap empiricalGap Bias.residual
    linear_combination (n:ℝ)*psi γ (avg f e)*(h₁-h₂)
  unfold baseline criterion
  linarith only [he]

theorem score_error (hf : Continuous f) (hg : 0 ≤ γ) (hD : Valid w D)
    (hd : 0 < d) (hl : 0 < L) (hn : (n:ℝ) = d^3*L)
    (ht : TaylorOK f X w r K) (hp : PenaltyOK f X w A r C) (ρ : ℝ) :
    |(baseline γ f X - criterion γ (ρ*L) X D)/(d*L) -
      (proxy γ ρ f X d L D + cross γ f X d L D)| ≤ allowance A r K C γ ρ f X d L D := by
  rw [exact_score hf hg hD.1]
  let z := noise (densLaw f) X D (powerWeight f γ)
  have he : |(total D (empiricalGap γ f X) - z)/(d*L)| ≤ K γ*r*(z/(d*L)) := by
    rw [abs_div,abs_of_pos (mul_pos hd hl),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ht γ hg D hD) (mul_pos hd hl).le
  have hpen : |penalty γ X D/d - tally γ f d D| ≤ C γ*r*tally γ f d D + A^γ/d := by
    unfold tally
    rw [← sub_div,abs_div,abs_of_pos hd,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (hp γ hg D hD) hd.le
  refine le_trans (le_of_eq (congrArg abs (show _ =
    -((total D (empiricalGap γ f X)-z)/(d*L)) + ρ*(penalty γ X D/d-tally γ f d D) from ?_))) ?_
  · unfold proxy scaledBias cross fluctuation z
    rw [hn]
    field_simp
    ring
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; exact he
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hpen (abs_nonneg _)

def ScoreOK (f : ℝ → ℝ) (X : Fin n → ℝ) (w A r : ℝ) (K C : ℝ → ℝ) :=
  TaylorOK f X w r K ∧ PenaltyOK f X w A r C

theorem Dense.score_bound {w : ℕ → ℝ} (h : Dense w) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A) :
    ∃ (K C : ℝ → ℝ) (B : ℝ), (∀ γ, 0 ≤ K γ ∧ 0 ≤ C γ) ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ ScoreOK f X (w n) A (relativeRate w n) K C} ≤ B/n^2 := by
  have := hf.prob
  obtain ⟨K,b,hk,hb,ht⟩ := h.taylor_bound hf hs ha hA
  obtain ⟨C,c,hc,hc',hp⟩ := h.penalty_bound hf hs ha hA
  refine ⟨K,C,b+c,fun γ => ⟨hk γ,hc γ⟩,by positivity,?_⟩
  filter_upwards [ht,hp] with n ht hp
  rw [add_div]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add ht hp))
  intro X hx
  exact or_iff_not_imp_left.mpr fun hn h' => hx ⟨not_not.mp hn,h'⟩

theorem compare_fit (hf : Continuous f) (hg : 0 ≤ γ)
    (hd : 0 < d) (hl : 0 < L) (hn : (n:ℝ) = d^3*L)
    (hs : ScoreOK f X w A r K C)
    (hfit : NearMax w δ (criterion γ (ρ*L) X) D) (he : Valid w E) :
    proxy γ ρ f X d L D ≤ proxy γ ρ f X d L E +
      (cross γ f X d L E - cross γ f X d L D) +
      allowance A r K C γ ρ f X d L D + allowance A r K C γ ρ f X d L E + δ/(d*L) := by
  have h₁ := (abs_le.mp (score_error hf hg hfit.valid hd hl hn hs.1 hs.2 ρ)).1
  have h₂ := (abs_le.mp (score_error hf hg he hd hl hn hs.1 hs.2 ρ)).2
  have h₃ := div_le_div_of_nonneg_right (hfit.bound E he) (mul_pos hd hl).le
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end OracleCount.Penalised.Extreme.Fast
