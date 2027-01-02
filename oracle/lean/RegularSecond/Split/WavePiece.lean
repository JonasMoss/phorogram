module
public import RegularSecond.Split.WaveEnvelope

/-! # Translation and normalization of the two increments -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Wave
open LineValues
variable {ψ ψ' : ℝ → ℝ} {N : ℕ} {R h a ω b β I V W D ε κ T : ℝ}

variable {ρ τ C c d : ℝ} {r r' : ℝ → ℝ}

private theorem beyond {x R d : ℝ} (hx : R + |d| < |x|) : R < |x-d| := by
  have hh := abs_add_le (x-d) d
  rw [sub_add_cancel] at hh
  linarith

private theorem smooth_shift (H : Smooth r r') (d : ℝ) :
    Smooth (fun x => r (x-d)) (fun x => r' (x-d)) := by
  obtain ⟨L,hL,hl⟩ := H.lip
  obtain ⟨R,hR,hr⟩ := H.supp
  refine ⟨fun x => ?_,⟨L,hL,fun x y => ?_⟩,R+|d|,by positivity,fun x hx => hr _ (beyond hx)⟩
  · exact (H.deriv (x-d)).comp_sub_const x d
  · simpa only [sub_sub_sub_cancel_right] using hl (x-d) (y-d)

theorem piece (hp : 0 < ρ) (hC : 0 < C) (hβ : 0 < β) (hs : β*N^2*C ≤ τ)
    (w1 : ∀ x, HasDerivAt (wave β ψ N) (r x) x)
    (w2 : Smooth r r') (w3 : ∀ x ∉ Icc (ρ/8) (ρ/4), r x = 0)
    (w4 : ∀ x, |r x| ≤ β*N^2*C) (w5 : ∫ x, r' x ^ 2 ≤ (β*N^2*C)^2)
    (h0 : ∀ x ∉ Icc (ρ/8) (ρ/4), ψ x = 0) (hd : c ≤ d) (hd' : d ≤ c+ρ/4) :
    Piece c ρ τ (fun x => r (x-d)) (fun x => r' (x-d)) ∧
    ∀ h a, 0 < h → proj (fun x => r (x-d)) h a = S β ψ N h (a-d) := by
  have far (x : ℝ) (hx : ρ/4 < |x|) : x ∉ Icc (ρ/8) (ρ/4) := fun hc => by
    rw [abs_of_nonneg (by linarith [hc.1])] at hx; linarith [hc.2]
  have hr0 (x : ℝ) (hx : ρ/4 < |x|) := w3 x (far x hx)
  have H := smooth_shift w2 d
  refine ⟨⟨H,?_,⟨ρ/8,by positivity,fun x hx => ?_⟩,fun x => (w4 _).trans hs,?_⟩,
    fun h a hh => ?_⟩
  · rw [integral_sub_right_eq_self]
    exact mean_zero w1 w2.cont (R := ρ/4) (fun x hx => by rw [wave,h0 x (far x hx)]; ring) hr0
  · refine w3 _ fun h => hx ⟨by linarith [h.1],by linarith [h.2]⟩
  · rw [integral_sub_right_eq_self (fun x => r' x ^ 2)]
    exact w5.trans (pow_le_pow_left₀ (by positivity) hs _)
  · have ht (x : ℝ) : HasDerivAt (fun y => wave β ψ N (y-d)) (r (x-d)) x :=
      (w1 (x-d)).comp_sub_const x d
    have hu (x : ℝ) (hx : ρ/4 + |d| < |x|) : r (x-d) = 0 := hr0 _ (beyond hx)
    rw [proj,bias_deriv hh ht H.cont hu,sub_sub_cancel,S]
    congr 1
    refine tsum_congr fun k => ?_
    push_cast
    rw [show a + ((k:ℝ)+1)*h - d = a-d+((k:ℝ)+1)*h by ring,
      show a + (k:ℝ)*h - d = a-d+(k:ℝ)*h by ring]

/-- Scaling the squared wave amplitude by γ/N² still gives βN² → 0. -/
theorem amplitude (hD : 0 < D) (hI : 0 < I) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∃ β > (0:ℝ), β^2 * N^2 * I = D * LineValues.scale N ∧ β*N^2*C ≤ τ := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : Tendsto (fun N : ℕ => D * √(log N / N) / I * C^2) atTop (𝓝 0) := by
    simpa using ((((hl.comp tendsto_natCast_atTop_atTop).sqrt.const_mul D).div_const I).mul_const
      (C^2))
  filter_upwards [ht.eventually_le_const (show 0 < τ^2 by positivity),eventually_ge_atTop 2]
    with N he hN
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hS := LineValues.scale_pos hN
  let β := √(D * LineValues.scale N / (N^2*I))
  have hβ : 0 < β := by unfold β; positivity
  have hb : β^2 = D * LineValues.scale N / (N^2*I) := sq_sqrt (by positivity)
  refine ⟨β,hβ,by rw [hb]; field_simp,le_of_sq_le_sq ?_ hτ.le⟩
  refine le_trans (le_of_eq ?_) he
  rw [mul_pow,mul_pow,hb,LineValues.scale,sqrt_div (log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))),
    sqrt_mul hN'.le]
  have hx := sqrt_pos.mpr hN'
  have hy := sq_sqrt hN'.le
  field_simp
  rw [hy,mul_comm]

end OracleCount.RegularSecond.Split.Wave
