module

public import Count.Replacement
public import Count.BufferBase
public import Count.Fit

/-! The cost between two buffer knots bounds the energy and amplitude
of the fitted curve in the central window, and the loss of each bin met there. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {allowed : ℝ → Prop} {B : Bins}
    {l r T d p c γ L η x : ℝ} {e : ℝ × ℝ}

theorem PartitionOn.buffer_energy (h : PartitionOn allowed B)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hcost : (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3)
    (hz : |empZ X T c l| ≤ γ)
    (hleft : p-4*L ≤ T*cdf l) (hleft' : T*cdf l < p) (hright : p+2*d < T*cdf r)
    (hd : 0 < d) (hd1 : d ≤ 1) (hη : 0 < η)
    (hγ : γ ≤ η*√d/2) (hE : 52*d^3 ≤ η^2) (hA : 52*d^2*(4*L+1) ≤ (η/2)^2) :
    HasEnergyOn (fun s => (fitCurve X B T (p+d*s)-c)/√d) 0 1 (η^2) ∧
      ∀ s ∈ Icc (0:ℝ) 1, |(fitCurve X B T (p+d*s)-c)/√d| ≤ η := by
  have hfit : HasEnergyOn (fitCurve X B T) (T*cdf l) (T*cdf r) (52*d^3) := by
    apply (h.fitCurve_energy_local X hT hn hl hlr.le hr).mono le_rfl le_rfl
    rw [← h.inside_loss X hl hlr hr hk hk']
    linarith only [hcost]
  have hr' : p+d ≤ T*cdf r := by linarith only [hright, hd]
  refine ⟨(hfit.mono hleft'.le hr' hE).rescale hd c, ?_⟩
  have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl, hlr.le.trans hr⟩
  have hstart : |fitCurve X B T (T*cdf l) - c| ≤ η*√d/2 := by
    rw [fitCurve_eq X B hT hl', h.at_knot (fun i => (hX i).1.le) hl' hk]
    exact hz.trans hγ
  intro s hs
  have hds : d*s ≤ d := mul_le_of_le_one_right hd.le hs.2
  have hs₁ : T*cdf l < p+d*s :=
    hleft'.trans_le (le_add_of_nonneg_right (mul_nonneg hd.le hs.1))
  have hs₂ : p+d*s ≤ T*cdf r := (add_le_add_right hds p).trans hr'
  have hinc := hfit.increment le_rfl hs₁ hs₂
  have hΔ : |fitCurve X B T (p+d*s) - fitCurve X B T (T*cdf l)| ≤ η*√d/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ 52*d^3 * (4*L+1) := hinc.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hleft, hds, hd1]) (by positivity))
      _ = (52*d^2*(4*L+1)) * d := by ring
      _ ≤ (η/2)^2 * d := mul_le_mul_of_nonneg_right hA hd.le
      _ = _ := by rw [div_pow, div_pow, mul_pow, sq_sqrt hd.le]; ring
  rw [abs_div, abs_of_pos (sqrt_pos.mpr hd)]
  apply (div_le_iff₀ (sqrt_pos.mpr hd)).mpr
  exact (abs_sub_le _ (fitCurve X B T (T*cdf l)) _).trans (by linarith only [hΔ, hstart])

/-- A bin containing an observation from the central window lies between
the two knots, so its cost is bounded by their total cost. -/
theorem PartitionOn.buffer_bin_cost (h : PartitionOn allowed B)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r)
    (hT : 0 < T) (hcost : (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3)
    (hleft' : T*cdf l < p) (hright : p+2*d < T*cdf r) (hd : 0 < d)
    (he : e ∈ B) (hx : x ∈ Ico e.1 e.2) (ht : T*cdf x ∈ Ioc p (p+d)) :
    (n:ℝ)*sampleLoss X e.1 e.2 ≤ 26*d^3 := by
  have hx' : x ∈ Icc (0:ℝ) 1 :=
    ⟨(h.proper _ he).1.trans hx.1, hx.2.le.trans (h.proper _ he).2.2⟩
  have hlx : l < x := (strictMonoOn_cdf.lt_iff_lt ⟨hl, hlr.le.trans hr⟩ hx').mp
    (lt_of_mul_lt_mul_left (hleft'.trans ht.1) hT.le)
  have hxr : x < r := (strictMonoOn_cdf.lt_iff_lt hx' ⟨hl.trans hlr.le, hr⟩).mp
    (lt_of_mul_lt_mul_left (by linarith only [ht.2, hright, hd]) hT.le)
  have hin : e ∈ insideBins B l r := by
    refine Finset.mem_filter.mpr ⟨he, ?_, hk' e he (hx.1.trans_lt hxr)⟩
    exact le_of_not_gt fun hel => hx.2.not_ge ((hk e he hel).trans hlx.le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) hcost
  apply Finset.single_le_sum _ hin
  intro f hf
  have hf' := (h.proper f (Finset.mem_filter.mp hf).1).2.1
  have hw := sub_pos.mpr hf'
  rw [sampleLoss, binLoss_eq hf']
  positivity

end OracleCount
