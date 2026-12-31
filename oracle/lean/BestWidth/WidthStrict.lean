module
public import BestWidth.GoodBlock
public import BestWidth.Identity
import Mathlib.Tactic

/-! The best score falls strictly, at a positive rate, when the least width grows. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d δ p : ℝ}

open Classical in
/-- The gain in the mean, for finitely many steps in the width. -/
theorem mean_gain {v θ : ℕ → ℝ} {n : ℕ} {M : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hpM : p/M^2 ≤ 1/10^7)
    (hθ0 : θ 0 ≤ M/10^12) (hθn : ∀ k, 0 ≤ θ k) (hθ : Antitone θ)
    (h0 : v 0 = 1) (hv : Monotone v) (hvn : v n ≤ 1+1/10^5) (hvn' : 1+1/(2*10^5) ≤ v n) :
    M^2/10^6*wiener.real {W | GoodBlock M (1/10^9) W 0}/72 ≤
      ∑ k ∈ Finset.range n, (H ((v (k+1))^(3/2:ℝ)*θ k) p 0/v (k+1)-H ((v k)^(3/2:ℝ)*θ k) p 0/v k) := by
  set P := wiener.real {W | GoodBlock M (1/10^9) W 0}
  have hv1 (k : ℕ) : 0 < v k := one_pos.trans_le (h0 ▸ hv (Nat.zero_le k))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε/(2*((n:ℝ)+1)) := by positivity
  have q0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have D := (Dom.sum (Finset.range n) fun k _ => bestAt_l1 (θ k) (hv1 (k+1)) hp q0 hε').add
    (Dom.sum (Finset.range n) fun k _ => bestAt_l1 (θ k) (hv1 k) hp q0 hε')
  obtain ⟨L,⟨Y,hY,h1,h2⟩,hL⟩ := (D.and (eventually_ge_atTop (72:ℝ))).exists
  have hL0 : 0 < L := by linarith
  set S := ∑ k ∈ Finset.range n, (H ((v (k+1))^(3/2:ℝ)*θ k) p 0/v (k+1)-H ((v k)^(3/2:ℝ)*θ k) p 0/v k)
  set N := ⌊L/36⌋₊
  have hN : 36*(N:ℝ) ≤ L := by have := Nat.floor_le (show 0 ≤ L/36 by positivity); linarith
  have hN' : L/72 ≤ N := by have := Nat.lt_floor_add_one (L/36); linarith
  have path (W : Path) : M^2/10^6*(∑ j ∈ Finset.range N, if GoodBlock M (1/10^9) W j then (1:ℝ) else 0) ≤ L*(S+Y W) := by
    have h3 := path_gain hM hp hpM hθ0 hθn hθ h0 hv hvn hvn' hN (by linarith) W
    have h4 := h1 W
    have h5 : ∑ k ∈ Finset.range n, (bestAt (θ k) (v (k+1)) p 0 L W/L-bestAt (θ k) (v k) p 0 L W/L) ≤ S+Y W := by
      refine le_trans ?_ (add_le_add le_rfl h4)
      beta_reduce
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have a1 := le_abs_self (bestAt (θ k) (v (k+1)) p 0 L W/L-H ((v (k+1))^(3/2:ℝ)*θ k) p 0/v (k+1))
      have a2 := neg_abs_le (bestAt (θ k) (v k) p 0 L W/L-H ((v k)^(3/2:ℝ)*θ k) p 0/v k)
      linarith
    rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,← sub_div,div_le_iff₀ hL0] at h5
    linarith
  have hi (j : ℕ) : Integrable (fun W => if GoodBlock M (1/10^9) W j then (1:ℝ) else 0) wiener :=
    (integrable_const (1:ℝ)).indicator (good_measurable M (1/10^9) j)
  have hI (j : ℕ) : ∫ W, (if GoodBlock M (1/10^9) W j then (1:ℝ) else 0) ∂wiener = P := by
    refine (integral_indicator_one (good_measurable M (1/10^9) j)).trans ?_
    unfold P; rw [good_mass,good_mass]
  have h3 := integral_mono ((integrable_finsetSum (Finset.range N) fun j _ => hi j).const_mul (M^2/10^6))
    (((integrable_const S).add hY).const_mul L) path
  rw [integral_const_mul,integral_finsetSum _ fun j _ => hi j,integral_const_mul] at h3
  simp only [hI,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h3
  have h4 : ∫ W, ((fun _ : Path => S)+Y) W ∂wiener = S+∫ W, Y W ∂wiener := by
    rw [integral_add' (integrable_const S) hY]; simp
  rw [h4] at h3
  have h5 : (n:ℝ)*(ε/(2*((n:ℝ)+1)))+n*(ε/(2*((n:ℝ)+1))) ≤ ε := by
    have : (n:ℝ)*(ε/(2*((n:ℝ)+1)))+n*(ε/(2*((n:ℝ)+1))) = ε*(n/((n:ℝ)+1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
  rw [Finset.card_range] at h2
  have hP : 0 ≤ M^2/10^6*P := by positivity
  have h6 := mul_le_mul_of_nonneg_left hN' hP
  have h7 : L*(M^2/10^6*P/72) ≤ L*(S+ε) := by
    calc L*(M^2/10^6*P/72) = M^2/10^6*P*(L/72) := by ring
      _ ≤ M^2/10^6*P*N := h6
      _ = M^2/10^6*(N*P) := by ring
      _ ≤ _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL0.le
  exact le_of_mul_le_mul_left h7 hL0

/-- **A larger least width costs score at a positive rate**, at every width and every price. -/
theorem width_gain (hd : 0 < d) (hp : 0 ≤ p) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), c*h ≤ bestScore d p-bestScore ((1+h)*d) p := by
  set θ₀ := d^(3/2:ℝ)
  have hθ₀ : 0 < θ₀ := by positivity
  obtain ⟨M,⟨hM,h1⟩,h2,h3⟩ := (((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (10^12*θ₀))).and
    ((eventually_ge_atTop (10^7*p+1)).and (good_pos (show (0:ℝ) < 1/10^9 by norm_num)))).exists
  set P := wiener.real {W | GoodBlock M (1/10^9) W 0}
  set c := M^2/10^6*P/72
  have hc : 0 < c := by positivity
  refine ⟨c/d,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1/10^6 by norm_num)] with h hh hh'
  have hh0 : 0 < h := hh
  have h1h : 1 < 1+h := by linarith
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 1+1/10^5 by norm_num) h1h
  have hnh : (n:ℝ)*h ≤ 1/10^5 := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ h by linarith) n
    linarith
  set v : ℕ → ℝ := fun k => (1+h)^k
  have hv0 (k : ℕ) : 1 ≤ v k := one_le_pow₀ h1h.le
  have hpos (k : ℕ) : 0 < v k := by linarith [hv0 k]
  have hmono : Monotone v := pow_right_mono₀ h1h.le
  have hpM : p/M^2 ≤ 1/10^7 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hvn' : 1+1/(2*10^5) ≤ v n := by
    have e : v n*(1+h) = (1+h)^(n+1) := (pow_succ _ _).symm
    have : v n ≤ 1+1/10^5 := hn
    nlinarith [hh'.2]
  have g := mean_gain (v := v) (θ := fun k => θ₀/(v k)^(3/2:ℝ)) (n := n) hM hp hpM
    (by simp only [v,pow_zero,Real.one_rpow,div_one]; linarith) (fun k => by have := hpos k; positivity)
    (fun j k hjk => by
      have := hpos j
      exact div_le_div_of_nonneg_left hθ₀.le (by positivity) (Real.rpow_le_rpow this.le (hmono hjk) (by norm_num)))
    (pow_zero _) hmono hn hvn'
  set Δ := bestScore d p-bestScore ((1+h)*d) p
  have term (k : ℕ) : H ((v (k+1))^(3/2:ℝ)*(θ₀/(v k)^(3/2:ℝ))) p 0/v (k+1)-
      H ((v k)^(3/2:ℝ)*(θ₀/(v k)^(3/2:ℝ))) p 0/v k = d/v k*Δ := by
    have a := hpos k
    have a' : 0 < (v k)^(3/2:ℝ) := by positivity
    have e : v (k+1) = v k*(1+h) := pow_succ _ _
    have e1 : (v (k+1))^(3/2:ℝ)*(θ₀/(v k)^(3/2:ℝ)) = ((1+h)*d)^(3/2:ℝ) := by
      rw [e,Real.mul_rpow a.le (by linarith),Real.mul_rpow (by linarith) hd.le]; field_simp; rfl
    rw [e1,mul_div_cancel₀ _ a'.ne',e]
    unfold Δ bestScore
    have : (0:ℝ) < 1+h := by linarith
    field_simp
    ring
  simp only [term] at g
  rw [← Finset.sum_mul] at g
  change c ≤ _ at g
  have s0 : 0 ≤ ∑ k ∈ Finset.range n, d/v k := Finset.sum_nonneg fun k _ => by have := hpos k; positivity
  have s1 : ∑ k ∈ Finset.range n, d/v k ≤ n*d := by
    refine (Finset.sum_le_sum fun k _ => div_le_self hd.le (hv0 k)).trans ?_
    simp
  have hΔ : 0 < Δ := by
    by_contra h4
    nlinarith [mul_nonneg s0 (sub_nonneg.mpr (not_lt.mp h4))]
  have g2 : c ≤ n*d*Δ := g.trans (mul_le_mul_of_nonneg_right s1 hΔ.le)
  have g3 : c*h ≤ d*Δ := by
    calc c*h ≤ n*d*Δ*h := mul_le_mul_of_nonneg_right g2 hh0.le
      _ = n*h*(d*Δ) := by ring
      _ ≤ 1*(d*Δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]; linarith

/-- Wherever the best score has a derivative in the width, that derivative is negative. -/
theorem width_deriv_neg {D : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (h : HasDerivAt (fun x => bestScore x p) D d) : D < 0 := by
  obtain ⟨c,hc,hg⟩ := width_gain hd hp
  have h1 : HasDerivAt (fun h : ℝ => bestScore ((1+h)*d) p) (D*d) 0 := by
    have h2 : HasDerivAt (fun h : ℝ => (1+h)*d) d 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const d
    exact HasDerivAt.comp (h₂ := fun x => bestScore x p) (0:ℝ) (by simpa using h) h2
  have h3 := (hasDerivAt_iff_tendsto_slope.mp h1).mono_left (nhdsGT_le_nhdsNE 0)
  have h4 : D*d ≤ -c := by
    refine le_of_tendsto h3 ?_
    filter_upwards [hg,self_mem_nhdsWithin] with x hx hx'
    have hx0 : 0 < x := hx'
    rw [slope_def_field,sub_zero,add_zero,one_mul,div_le_iff₀ hx0]
    linarith
  by_contra h5
  nlinarith [mul_nonneg (not_lt.mp h5) hd.le]

/-- **At price zero the best score is less than three times the loss.** -/
theorem score_lt_risk (hδ : 0 < δ) : bestScore δ 0 < 3*unitRisk δ 0 := by
  have h := width_deriv_neg hδ le_rfl (risk_free hδ)
  rw [div_lt_iff₀ (by positivity),zero_mul] at h
  linarith

end OracleCount.BestWidth
