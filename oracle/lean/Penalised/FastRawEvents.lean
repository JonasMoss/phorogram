module
public import Penalised.FastEventSum
import Mathlib.Tactic

/-! Weighted mark comparisons across a finite family of physical tiles.
The weight and both local scan coefficients may vary by tile. The
probability of a profitable local replacement is charged only once
over the whole family, with the largest permitted weight. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawEvents
open MeasureTheory Real Set Function EventMeas EventApply ScanBlocks

variable {ι : Type*} {n : ℕ} {fit : (Fin n → ℝ) → Bins} {μ : Measure (Fin n → ℝ)}
  {s : Finset ι} {y v a₁ a₂ : ι → ℝ} {w h τ α δ L x γ M A D : ℝ}

theorem shift_pos (L : ℝ) : 0 < EventApply.shift L := exp_pos _

theorem upper_nonneg (x γ L : ℝ) : 0 ≤ rare (x-γ) / EventApply.shift L :=
  div_nonneg (exp_pos _).le (shift_pos _).le

theorem lower_nonneg (x γ L : ℝ) : 0 ≤ rare (x+γ) * EventApply.shift L :=
  mul_nonneg (exp_pos _).le (shift_pos _).le

/-- A nonnegative weighted family with a common bound can be
summed against any nonnegative charges. -/
theorem sum_le {p : ι → ℝ} (hv : ∀ i ∈ s, v i ≤ M) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, v i * p i) ≤ M * ∑ i ∈ s, p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hv i hi) (hp i hi)

theorem sum_const_le {b : ℝ} (hv : ∀ i ∈ s, v i ≤ M) (hb : 0 ≤ b) :
    (∑ i ∈ s, v i * b) ≤ (s.card:ℝ)*b*M := by
  rw [mul_comm _ M]
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum_le hv (p := fun _ => b) (fun _ _ => hb)

theorem sum_coeff_le {b : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i ∈ s, v i ∈ Icc 0 M) (ha : ∀ i ∈ s, a₁ i ∈ Icc 0 A)
    (hb : 0 ≤ b) :
    (∑ i ∈ s, v i * a₁ i * b) ≤ A * ((s.card:ℝ)*b*M) := by
  have hprod (i) (hi : i ∈ s) : v i * a₁ i ≤ M * A :=
    mul_le_mul (hv i hi).2 (ha i hi).2 (ha i hi).1 hM
  exact (sum_const_le hprod hb).trans_eq (by ring)

/-- Keep the individual weights even on the local error terms. -/
theorem aggregate_exact {κ : Type} {o : ι → κ → ℝ}
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hbound : ∀ i ∈ s, EventTile.Bounds μ fit w (y i) h τ L x α δ γ (a₁ i) (a₂ i) D (o i)) :
    let P := fun i I => μ.real (marks fit (h/L^6) (y i) h I)
    let N := fun i I => μ.real (cuts fit (h/L^6) (y i) h I)
    let T := Ioo 0 τ
    let S := fun i => interior L (o i)
    let F := fun i => μ.real (failure fit (h/L^6) (y i) h T w δ α (ScanBlocks.threshold L x 0))
    let b := D/L^6
    (∑ i ∈ s, v i * P i (S i)) ≤ rare (x-γ) / EventApply.shift L *
      ((∑ i ∈ s, v i * a₂ i * N i T) + ∑ i ∈ s, v i * a₂ i * b) +
      (∑ i ∈ s, v i * F i) + ∑ i ∈ s, v i * b ∧
    rare (x+γ) * EventApply.shift L *
      ((∑ i ∈ s, v i * a₁ i * N i (S i)) - ∑ i ∈ s, v i * a₁ i * b) -
      (∑ i ∈ s, v i * F i) - (∑ i ∈ s, v i * b) ≤ ∑ i ∈ s, v i * P i T := by
  intro P N T S F b
  constructor
  · rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hbound i hi).1 (hv i hi)).trans_eq (by
      dsimp only [P,N,T,S,F,b]; ring)
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact le_trans (le_of_eq (by dsimp only [P,N,T,S,F,b]; ring))
      (mul_le_mul_of_nonneg_left (hbound i hi).2 (hv i hi))

/-- Uniform error estimate. Disjointness of the full physical tiles
allows the unweighted failure bound to be used in both directions. -/
theorem aggregate [IsProbabilityMeasure μ] {κ : Type} {o : ι → κ → ℝ}
    (hf : Observable fit μ)
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α (ScanBlocks.threshold L x 0) X) (fit X))
    (hh : 0 < h) (hw : 0 < w) (hδ : 0 < δ)
    (hdis : Pairwise (Disjoint on fun i => Ioo (y i) (y i+h*τ)))
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hv : ∀ i ∈ s, v i ∈ Icc 0 M)
    (ha₁ : ∀ i ∈ s, a₁ i ∈ Icc 0 A) (ha₂ : ∀ i ∈ s, a₂ i ∈ Icc 0 A)
    (hbound : ∀ i ∈ s, EventTile.Bounds μ fit w (y i) h τ L x α δ γ (a₁ i) (a₂ i) D (o i)) :
    let P := fun i I => μ.real (marks fit (h/L^6) (y i) h I)
    let N := fun i I => μ.real (cuts fit (h/L^6) (y i) h I)
    let bad := (s.card:ℝ)*(D/L^6)*M
    let T := Ioo 0 τ
    let S := fun i => interior L (o i)
    (∑ i ∈ s, v i * P i (S i)) ≤ rare (x-γ) / EventApply.shift L *
      ((∑ i ∈ s, v i * a₂ i * N i T) + A*bad) + M*(2/δ) + bad ∧
    rare (x+γ) * EventApply.shift L *
      ((∑ i ∈ s, v i * a₁ i * N i (S i)) - A*bad) - M*(2/δ) - bad ≤ ∑ i ∈ s, v i * P i T := by
  intro P N bad T S
  have hv' := fun i hi => (hv i hi).2
  have hb : 0 ≤ D/L^6 := by positivity
  have hbad := sum_const_le hv' hb
  have hf' := EventSum.sum_prob hf hfit hh hw hδ hdis (h/L^6) s
  rw [mul_one] at hf'
  have hf'' := (sum_le hv' (p := fun i =>
    μ.real (failure fit (h/L^6) (y i) h T w δ α (ScanBlocks.threshold L x 0)))
    (fun _ _ => measureReal_nonneg)).trans (mul_le_mul_of_nonneg_left hf' hM)
  obtain ⟨hu,hl⟩ := aggregate_exact (v := v) (fun i hi => (hv i hi).1) hbound
  constructor
  · exact hu.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (sum_coeff_le hM hv ha₂ hb)) (upper_nonneg x γ L)) hf'') hbad)
  · exact le_trans (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (sum_coeff_le hM hv ha₁ hb)) (lower_nonneg x γ L)) hf'') hbad) hl

end OracleCount.Penalised.Extreme.Fast.RawEvents
