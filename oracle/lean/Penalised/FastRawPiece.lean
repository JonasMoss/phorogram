module
public import Penalised.FastRawBracket
public import Penalised.FastRawTransfer
import Mathlib.Tactic

/-! Freeze the continuous endpoint weights at each eligible tile origin.
The averaged bounds involve the original weights and a uniform additive
padding on the closed slope only. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawPiece
open Set MeasureTheory EventPhase RawLattice RawTransfer EventCoeff

def lower (p q : ℝ) (v r : ℝ → ℝ) (ε : ℝ) :=
  (Icc p q).indicator fun x => max 0 (v x * kappa (r x) - ε)

def upper (p q : ℝ) (v r : ℝ → ℝ) (ε : ℝ) :=
  (Icc p q).indicator fun x => v x * kappa (r x) + ε

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {f v r : ℝ → ℝ}
    {w h τ L p q B α x δ γ D C b T e g A M R ε ξ η ρ : ℝ}

theorem transfer (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (hm : ∀ t ∈ Icc p q, v t ∈ Icc 0 M) (hR : ∀ t ∈ Icc p q, r t ∈ Icc 0 R)
    (hM : 0 ≤ M) (h₀ : 0 ≤ R) (he : ε ∈ Icc (0:ℝ) 1)
    (hb : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |x-y| ≤ ρ → RawBracket.Bounds v r M ε ξ η x y)
    (hd : h*τ ≤ ρ)
    (Z : ∀ s, RawTransfer.Input μ fit f w h τ L p q B α x s δ γ D C b T e g A
      (fun k => RawBracket.a₁ r η (origin h τ s k))
      (fun k => RawBracket.a₂ r η (origin h τ s k))) :
    let θ := volume.real (EventGrid.grid τ L) / τ
    let H := loss h τ L D (RawBracket.cap M R)
    let E := RawRate.cost b τ (T*τ) w h L e g B τ C
    let N := RawTransfer.mean μ fit h L false
    let P := RawTransfer.mean μ fit h L true ((Icc p q).indicator v)
    θ * P ≤ upperRate L x γ * N (upper p q v r ε) +
      upperError (upperRate L x γ) H (RawBracket.cap M R) A δ E ∧
    lowerRate L x γ * (θ * N (lower p q v r ε)) ≤ P +
      lowerError (lowerRate L x γ) H (RawBracket.cap M R) A δ E := by
  obtain ⟨hc,hv',hl,hu⟩ := RawBracket.weights hv hr hm hR hM h₀ he
  have hcap : 0 ≤ RawBracket.cap M R := (by positivity : 0 ≤ M+1).trans hc
  refine RawTransfer.transfer
    (a₁ := fun s k => RawBracket.a₁ r η (origin h τ s k))
    (a₂ := fun s k => RawBracket.a₂ r η (origin h τ s k))
    (u₁ := fun s k => RawBracket.minus v ξ (origin h τ s k))
    (u₂ := fun s k => RawBracket.plus v ξ (origin h τ s k))
    Z hcap hv' hl hu ?_ ?_
  · intro s k hk
    have hz := Z s
    have hy := (mem_eligible.mp hk).2.tile hz.pos hz.buffer (left_mem_Icc.mpr
      (le_add_of_nonneg_right (mul_nonneg hz.pos.le hz.time.le)))
    have ho := hb _ hy _ hy (by rw [sub_self,abs_zero]; exact
      (mul_nonneg hz.pos.le hz.time.le).trans hd)
    exact ⟨Icc_subset_Icc_right hc ho.minus_mem,Icc_subset_Icc_right hc ho.plus_mem⟩
  intro s k hk t ht
  have hz := Z s
  have ht' := (mem_eligible.mp hk).2.tile hz.pos hz.buffer
    (Ioo_subset_Icc_self (EventPhase.inside hz.pos Subset.rfl ht))
  have ho := RawBracket.tile hb hz.pos hz.time hz.buffer hd hk Subset.rfl ht
  simp only [lower,upper,indicator_of_mem ht']
  exact ⟨⟨ho.minus_le,ho.lower (hz.lo k hk).1⟩,ho.le_plus,ho.upper⟩

end OracleCount.Penalised.Extreme.Fast.RawPiece
