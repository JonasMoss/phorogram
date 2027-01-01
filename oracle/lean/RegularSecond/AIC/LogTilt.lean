module
public import RegularSecond.AIC.LogExpected

/-! # Quadratic approximation of the tilted likelihood scores
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c : ℝ}

/-- Quadratic approximation to score minus t times KL loss. -/
def proxy (f : ℝ → ℝ) (t : ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  linear f m X + (m-1:ℝ)/n -
    t * ((∫ x in (0:ℝ)..1, f x * log (f x)) + base f m) -
    (1+t)*quadratic f m X

private theorem tilt_error {X : Fin n → ℝ} {t d r s : ℝ} {b : Bool}
    (ht : |t| ≤ 1) (u : |test f m X - base f m - quadratic f m X| ≤ d)
    (v : |linear f m X - train b m X - quadratic f m X| ≤ d)
    (w : |s - (m-1:ℝ)/n| ≤ r) :
    |train b m X + s - t*kl f m X - proxy f t m X| ≤ 2*d + r := by
  have h := mul_le_mul ht u (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  unfold kl proxy
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp v).1,(abs_le.mp v).2,(abs_le.mp w).1,(abs_le.mp w).2]

theorem tilted_menu (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧
      (∫ X, D X ∂sampleLaw f n) ≤ 40*(n:ℝ)^(-(7/8):ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ t : ℝ, |t| ≤ 1 →
        |classical m X - t*kl f m X - proxy f t m X| ≤ D X ∧
        ∀ b : Bool, |ideal f b m X - t*kl f m X - proxy f t m X| ≤ D X := by
  filter_upwards [envelope hf hc hb,calibration hf hc hb] with n h a
  have := hf.isProbability_sample n
  obtain ⟨D,i,d,w⟩ := h
  let r := 20*(n:ℝ)^(-(7/8):ℝ)
  refine ⟨fun X => 2*D X + r,(i.const_mul 2).add (integrable_const _),?_,?_⟩
  · rw [integral_add (i.const_mul 2) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    unfold r
    linarith
  · filter_upwards [w] with X g
    intro m hm t ht
    obtain ⟨u,v⟩ := g m hm
    refine ⟨tilt_error ht u (v false) (s := (m-1:ℝ)/n) ?_,
      fun b => tilt_error ht u (v b) ((a m hm).2 b)⟩
    rw [sub_self,abs_zero]
    unfold r
    positivity

end OracleCount.RegularSecond.AIC.LogScore
