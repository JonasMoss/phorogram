module
public import GridCounts.PriceScale
public import GridCounts.PriceSpread
import Mathlib.Tactic

/-! # A fixed comparison tilt for the finite reference means

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 2.
Increase both price magnitudes to the same standardized tilt before
applying the stationary formula (3.2). Only the finite counts need to
be monotone. The error from the two boundaries is independent of k.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {u d Λ h b B γ : ℝ}

theorem lineBins_mean_antitone (hk : 0 < k) (hu : 0 < u) :
    Antitone (fun β => ∫ p, (lineBins k u β p:ℝ) ∂lineLaw) := by
  intro β β' h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  refine integral_mono (integrable_lineBins hk hu _) (integrable_lineBins hk hu _) ?_
  intro p
  obtain ⟨x,hx,hx',hx''⟩ := lineBins_attained hk hu β p
  obtain ⟨y,hy,hy',hy''⟩ := lineBins_attained hk hu β' p
  have hp : linePrice u β < linePrice u β' :=
    mul_lt_mul_of_pos_right hlt (by positivity)
  exact Nat.cast_le.mpr (hx''.count_antitone hy'' (hx.trans hy.symm) (hx'.trans hy'.symm) hp)

private theorem line_gap (hk : 0 < k) (hu : 0 < u) (hh : 0 ≤ h) (hb : b ≤ 1)
    (hhb : h ≤ b)
    (hm : ∀ β : ℝ, |β| ≤ 1 →
      |(∫ p, (lineBins k u β p:ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β| ≤
        B*(1/u)^((1:ℝ)/5))
    (hj : (u^3)^(-(4:ℝ)/15) * (latticePsi (u^3) (-b) - latticePsi (u^3) b) ≤ γ) :
    |(∫ p, (lineBins k u (-h) p:ℝ) ∂lineLaw) - ∫ p, (lineBins k u h p:ℝ) ∂lineLaw| ≤
      (k:ℝ) * γ * u^((4:ℝ)/5) + 2*B*(1/u)^((1:ℝ)/5) := by
  have hψ : latticePsi (u^3) (-b) - latticePsi (u^3) b ≤ γ * u^((4:ℝ)/5) := by
    rw [← rpow_natCast_mul hu.le,show ((3:ℕ):ℝ)*(-(4:ℝ)/15) = -(4/5:ℝ) by norm_num,
      rpow_neg hu.le,inv_mul_eq_div] at hj
    exact (div_le_iff₀ (by positivity)).mp hj
  have hanti := lineBins_mean_antitone hk hu
  have hb' : |b| ≤ 1 := (abs_of_nonneg (hh.trans hhb)).le.trans hb
  have hm' := (abs_le.mp (hm (-b) (by rwa [abs_neg]))).2
  have hp' := (abs_le.mp (hm b hb')).1
  rw [abs_of_nonneg (sub_nonneg.mpr (hanti (neg_le_self hh)))]
  exact (sub_le_sub (hanti (neg_le_neg hhb)) (hanti hhb)).trans (by
    linarith only [hm',hp',mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg (α := ℝ) k)])

private theorem price_gap_units (hΛ : 0 < Λ) (hd : 0 < d) (N : ℝ) :
    Λ^(-(1:ℝ)/5) * (N * γ * (d/Λ)^((4:ℝ)/5) + 2*B*(1/(d/Λ))^((1:ℝ)/5)) =
      N/Λ * γ * d^((4:ℝ)/5) + 2*B*(1/d)^((1:ℝ)/5) := by
  have h₁ : Λ^(-(1:ℝ)/5) * (d/Λ)^((4:ℝ)/5) = d^((4:ℝ)/5)/Λ := by
    rw [div_rpow hd.le hΛ.le]
    calc
      _ = d^((4:ℝ)/5) * (Λ^(-(1:ℝ)/5) / Λ^((4:ℝ)/5)) := by ring
      _ = _ := by
        rw [← rpow_sub hΛ,show -(1:ℝ)/5-4/5 = -1 by norm_num,rpow_neg_one,← div_eq_mul_inv]
  have h₂ : Λ^(-(1:ℝ)/5) * (1/(d/Λ))^((1:ℝ)/5) = (1/d)^((1:ℝ)/5) := by
    rw [neg_div,rpow_neg hΛ.le,← inv_rpow hΛ.le,
      ← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [mul_add,mul_left_comm _ (N*γ),mul_left_comm _ (2*B),h₁,h₂]
  ring

/-- The bulk term is proportional to window length. The remaining term
uses only the lower bound for the coordinate dilation. -/
theorem price_gap_finite {f : ℝ → ℝ} {T R : ℝ} (w : CountWindow T Λ R)
    (hf : 0 < f w.x) (hσ : deriv f w.x ≠ 0) (hh : 0 < h) (hb : b ≤ 1)
    (hhb : priceTilt (f w.x) (deriv f w.x) (2*h) ≤ b)
    (hd : d = ((deriv f w.x)^2/f w.x)^((1:ℝ)/3)) (hu : u = d/Λ)
    (hm : ∀ β : ℝ, |β| ≤ 1 →
      |(∫ p, (lineBins w.k u β p:ℝ) ∂lineLaw) - (w.k:ℝ)*latticePsi (u^3) β| ≤
        B*(1/u)^((1:ℝ)/5))
    (hj : (u^3)^(-(4:ℝ)/15) * (latticePsi (u^3) (-b) - latticePsi (u^3) b) ≤ γ) :
    |w.priceReference f (-2*h) - w.priceReference f (2*h)| ≤
      (w.k:ℝ)/Λ * γ * d^((4:ℝ)/5) + 2*B*(1/d)^((1:ℝ)/5) := by
  have hΛ := w.grid.mesh
  have hd' : 0 < d := by rw [hd]; positivity
  have hu' : 0 < u := by rw [hu]; positivity
  have hmsh : priceMesh Λ (f w.x) (deriv f w.x) = u := by rw [hu,hd]; rfl
  have hneg : priceTilt (f w.x) (deriv f w.x) (-2*h) =
      -priceTilt (f w.x) (deriv f w.x) (2*h) := by simp [priceTilt,neg_mul]
  have hpos : 0 ≤ priceTilt (f w.x) (deriv f w.x) (2*h) := by unfold priceTilt; positivity
  rw [CountWindow.priceReference,CountWindow.priceReference,price_scale w.pos hΛ hf hσ,
    price_scale w.pos hΛ hf hσ,hmsh,hneg,← mul_sub,abs_mul,abs_of_pos (by positivity :
      0 < Λ^(-(1:ℝ)/5))]
  refine (mul_le_mul_of_nonneg_left (line_gap w.pos hu' hpos hb hhb hm hj)
    (by positivity)).trans_eq ?_
  rw [hu,price_gap_units hΛ hd']

end OracleCount.GridCone
