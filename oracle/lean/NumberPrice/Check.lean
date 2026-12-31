import NumberPrice.Joint

/-! # Statements, an example and the axioms -/

open MeasureTheory Set Filter
open scoped Topology
namespace OracleCount.NumberPrice
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local CountCurve

variable {f : ℝ → ℝ} {c p : ℝ}

/-- The limiting loss at a price, with C the constant of the homogeneous problem. -/
example : priceLoss f c p = ∫ x in (0:ℝ)..1,
    f x * lossConstant (√(c^3/f x) * derivWithin f (Icc 0 1) x) (p/f x) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [sl, der, ext_eq hx, clip_eq hx]

example (z : ℝ) : evenCurve f c z = z + c^3/12*(∫ x in (0:ℝ)..1, (deriv f x)^2)/z^2 := rfl
example : packedLoss f c = 1 + c^3/12*∫ x in (0:ℝ)..1, (deriv f x)^2 := rfl

/-- **An example**: f(x) = 1/2 + x, w = (n+1)^(-1/3), scores within 1/(n+1) of the best, and any p ≠ 0. Such
fits and choices exist. The number of bins at price p and any numbers k with the same limit of k w have
the same limiting loss. -/
theorem linear_example {p : ℝ} (hp : p ≠ 0) :
    ∃ (d : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(1/3):ℝ)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
      (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (((n:ℝ)+1)^(-(1/3):ℝ))),
      Setting (fun x => 1/2 + x) 1 (fun n : ℕ => ((n:ℝ)+1)^(-(1/3):ℝ)) (fun n => 1/((n:ℝ)+1)) d ∧
      (∀ n, PricedChoice p (d n) (K n)) ∧
      Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/3):ℝ)*
        ∫ X, listLoss (fun x => 1/2 + x) (d n) (K n X) X ∂sampleLaw (fun x => 1/2 + x) n) atTop
        (𝓝 (priceLoss (fun x => 1/2 + x) 1 p)) ∧
      ∀ k : ∀ n : ℕ, Numbers (((n:ℝ)+1)^(-(1/3):ℝ)),
        Tendsto (fun n : ℕ => k n*((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 (binRate (fun x => 1/2 + x) 1 p)) →
        Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/3):ℝ)*
          ∫ X, listLoss (fun x => 1/2 + x) (d n) (k n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop
          (𝓝 (priceLoss (fun x => 1/2 + x) 1 p)) := by
  have p0 (n : ℕ) : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hw1 (n : ℕ) : ((n:ℝ)+1)^(-(1/3):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  choose d K hd hK using fun n : ℕ => exists_priced n (w := ((n:ℝ)+1)^(-(1/3):ℝ)) (by positivity) (hw1 n)
    (show 0 < 1/((n:ℝ)+1) by positivity) p
  have t1 : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 1) := by
    have := t1.rpow_const (p := 1/3) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at this
    refine this.congr fun n => ?_
    rw [Real.div_rpow (Nat.cast_nonneg n) (p0 n).le, Real.rpow_neg (p0 n).le, div_eq_mul_inv]
  have hw0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have S : Setting (fun x => 1/2 + x) 1 (fun n : ℕ => ((n:ℝ)+1)^(-(1/3):ℝ)) (fun n => 1/((n:ℝ)+1)) d := by
    refine ⟨linear_density.1, linear_density.2, one_pos, hw, fun n => by positivity, ?_, hd⟩
    have := t1.mul hw0
    rw [one_mul] at this
    exact this.congr fun n => by ring
  obtain ⟨-, h2, h3⟩ := price_is_number S hp hK
  exact ⟨d, K, S, hK, h2, h3⟩

#check @number_is_price
#check @number_top
#check @price_is_number
#check @hindsight_price
#check @joint_limit
#check @even_gain
#check @even_gain_sample
#print axioms rate_facts
#print axioms prices
#print axioms same_loss
#print axioms number_is_price
#print axioms number_top
#print axioms price_is_number
#print axioms hindsight_price
#print axioms perfect_limit
#print axioms joint_limit
#print axioms even_gain
#print axioms even_gain_sample

/-- The gain of equal bins applies to f(x) = 1/2 + x. -/
example (M : ℝ) := even_gain_sample linear_density.1 linear_density.2 M

#print axioms linear_example

end OracleCount.NumberPrice
