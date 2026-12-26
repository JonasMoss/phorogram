module
public import Penalised.FastOptimal
import Mathlib.Tactic

/-! Transfer of short-bin noise saturation by complementary weights. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {n : ℕ} {X : Fin n → ℝ} {Q : Measure ℝ} {D : Bins}
  {w L d M J r p K η : ℝ} {a z : ℝ × ℝ → ℝ}

def charge (Q : Measure ℝ) (X : Fin n → ℝ) (D : Bins) (d L p : ℝ)
    (z : ℝ × ℝ → ℝ) :=
  p * (total D z/d) - noise Q X D z/(d*L) -
    (2*p-1) * (total (longs D (splitAt d L)) z/d)

/-- The excess over the effective long-bin price controls both signs
of the mismatch between noise and long-bin count. -/
theorem Controls.charge_bound (hc : Controls Q X w L d M J r) (hv : Valid w D)
    (hz : ∀ e ∈ D, 0 ≤ z e ∧ z e ≤ M) (hj : AdjacentBound D z J)
    (hr : 0 ≤ r) (hd : 0 < d) (hη : 0 ≤ η) (ht : η ≤ 2*p-1) (hp : η ≤ 1-p) :
    η * |noise Q X D z/(d*L) - total (longs D (splitAt d L)) z/d| ≤
      charge Q X D d L p z + 2*(r*(1+total D z/d)) := by
  have hh := hc D hv z hz hj 1
  simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hh
  have h1 := hh.trans (add_le_add (min_le_left _ _) le_rfl)
  have h2 := hh.trans (add_le_add (min_le_right _ _) le_rfl)
  rw [add_comm (total _ _ / d) (total (shorts _ _) _ / d),← add_div,split_total] at h2
  rw [show total (shorts D (splitAt d L)) z/d =
    total D z/d - total (longs D (splitAt d L)) z/d by
      rw [eq_sub_iff_add_eq,← add_div,split_total]] at h1
  unfold charge
  let N := noise Q X D z/(d*L)
  let U := total (longs D (splitAt d L)) z/d
  let T := total D z/d
  let e := r*(1+T)
  have hs : 0 ≤ T-U-N+e := by unfold e T U N; linarith
  have hq : 0 ≤ T-2*N+2*e := by unfold e T N; linarith
  change η * |N-U| ≤ p*T-N-(2*p-1)*U+2*e
  have he : 0 ≤ e := mul_nonneg hr (add_nonneg zero_le_one
    (div_nonneg (Finset.sum_nonneg fun i hi => (hz i hi).1) hd.le))
  rcases le_total U N with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) hs,
      mul_nonneg (by linarith : 0 ≤ 1-p+η) hq,
      mul_nonneg (by linarith : 0 ≤ 1-η) he]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [mul_nonneg (by linarith : 0 ≤ 2*p-1+η) hs,
    mul_nonneg (sub_nonneg.mpr hp) hq, mul_nonneg (by linarith : 0 ≤ 1+η) he]

/-- Apply the uniform noise inequalities to the evaluation weights and
their nonnegative complement inside a multiple of the fitting weights. -/
theorem Controls.transfer (hc : Controls Q X w L d M J r) (hv : Valid w D)
    (hz : ∀ e ∈ D, 0 ≤ z e ∧ z e ≤ M) (hj : AdjacentBound D z J)
    (hb : ∀ e ∈ D, 0 ≤ K*a e-z e ∧ K*a e-z e ≤ M)
    (hk : AdjacentBound D (fun e => K*a e-z e) J)
    (hr : 0 ≤ r) (hd : 0 < d) (hη : 0 ≤ η) (ht : η ≤ 2*p-1) (hp : η ≤ 1-p) :
    η * |noise Q X D z/(d*L) - total (longs D (splitAt d L)) z/d| ≤
      K*charge Q X D d L p a + 2*r*(2+K*(total D a/d)) := by
  let b := fun e => K*a e-z e
  have h1 := hc.charge_bound hv hz hj hr hd hη ht hp
  have h2 := hc.charge_bound hv (z := b) hb hk hr hd hη ht hp
  have h3 := (mul_nonneg hη (abs_nonneg _)).trans h2
  have hsum (F : Bins) : total F b = K*total F a - total F z := by
    simp only [total,b,Finset.sum_sub_distrib,Finset.mul_sum]
  have hnoise : noise Q X D b = K*noise Q X D a - noise Q X D z := by
    simp only [noise,b,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  unfold charge at h1 h3 ⊢
  rw [hnoise,hsum,hsum] at h3
  simp only [sub_div,mul_div_assoc] at h3
  linarith only [h1,h3]

/-- The subcritical bias and noise multipliers give at least three
times the regularized fast-width benchmark. -/
theorem subcritical_factor {s : ℝ} (hs : 0 < s) :
    3 ≤ s^2 + 2/s := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hs]
  nlinarith [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ s+2 by linarith)]

/-- Limit form of the transfer estimate. Here F is the excess at the
fitting weights, R the error term and N,U the evaluation noise and count. -/
theorem saturation_limit {ι : Type*} {l : Filter ι} {N U F R : ι → ℝ}
    (hη : 0 < η) (hf : Tendsto F l (𝓝 0)) (he : Tendsto R l (𝓝 0))
    (hb : ∀ᶠ i in l, η * |N i - U i| ≤ K*F i + R i) :
    Tendsto (fun i => N i - U i) l (𝓝 0) := by
  have htop := ((hf.const_mul K).add he).div_const η
  simp only [mul_zero,add_zero,zero_div] at htop
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ htop
  filter_upwards [hb] with i hi
  exact (le_div_iff₀ hη).mpr ((mul_comm _ η).le.trans hi)

end OracleCount.Penalised.Extreme.Fast
