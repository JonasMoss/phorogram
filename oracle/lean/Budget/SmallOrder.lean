module

public import Budget.SmallLower
public import Budget.SmallThin
import Mathlib.Tactic

/-! # The order of the price of few bins

`priceP_order`: P(s) - P(0) is of the order s^(5/6) for small s. The lower bound is
`priceP_order_lower`. For the upper bound a near optimal partition is thinned out to two knots per
cell of length about s^{1/3} n^{-1/3}. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.GridH1
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {n M : ℕ}

/-- The least value at the price t, for one sample. -/
theorem least_thin {N : ℕ} {t V : ℝ} {X : Fin n → ℝ} {x : ℕ → ℝ} (hMN : M = 2^N) (hn : 0 < n)
    (ht : 0 ≤ t) (hc : Cut M x) (hX : ∀ i, 0 ≤ X i)
    (hV : ∀ B, FreePartition B → n*histLoss density X B ≤ least 2 n X + 1 → ∀ β : ℝ,
      ∀ W : Finset ℕ, (∀ k ∈ W, ∃ z ∈ Ioc (0:ℝ) 1, gap X B z = β ∧ cellOf N (prim lin z) = k) →
      (W.card:ℝ) ≤ V) :
    least t n X ≤ least 0 n X + 1 + (n*(2*(1/M))^3/12 + t)*(2*V+1) := by
  have hM : 0 < M := by rw [hMN]; positivity
  obtain ⟨P, hP, h1⟩ : ∃ P, PartOn 0 1 P ∧ val 0 n (draw n X) P ≤ least 0 n X + 1 := by
    have : Nonempty {P : Bins // PartOn 0 1 P} := ⟨⟨_, .single one_pos⟩⟩
    obtain ⟨P, h⟩ := exists_lt_of_ciInf_lt (show least 0 n X < least 0 n X + 1 by linarith)
    exact ⟨P.1, P.2, by rw [← val_sum]; exact h.le⟩
  have hPf := PartOn.free.mp hP
  have hl : n*histLoss density X P ≤ least 2 n X + 1 := by
    have h2 := val_loss 0 hn X hP
    have h3 := least_mono (n := n) le_rfl (show (0:ℝ) ≤ 2 by norm_num) X
    linarith
  have hV' (W : Finset ℕ) (hW : W ⊆ Finset.range M)
      (h : ∀ k ∈ W, ∃ d ∈ P, d.1 ∈ Ioc (x k) (x (k+1))) : (W.card:ℝ) ≤ V :=
    hV P hPf hl 0 W fun k hk => by
      obtain ⟨d, hd, h2⟩ := h k hk
      have hk' := Finset.mem_range.mp (hW hk)
      subst hMN
      exact ⟨d.1, ⟨(hc.mem k).1.trans_lt h2.1, h2.2.trans (hc.mem (k+1)).2⟩,
        (gap_knot hPf hX hd).1, hc.cellOf_eq hk' h2⟩
  have hV0 : 0 ≤ V := by simpa using hV' ∅ (Finset.empty_subset _) (by simp)
  obtain ⟨Q, hQ, h2⟩ := thin_out (w := draw n X) (V := ⌊V⌋₊) hP hn hc.zero (hc.last hM)
    fun W hW h => Nat.le_floor (hV' W hW h)
  have h3 : (Q.card:ℝ) ≤ 2*V+1 := by
    have h4 : (Q.card:ℝ) ≤ 2*⌊V⌋₊+1 := by exact_mod_cast h2
    linarith [Nat.floor_le hV0]
  have h4 := hQ.value hP (L := 2*(1/M)) (by positivity) (fun k hk => (hc.length hM hk).2) t
  refine (least_le ht X hQ.part).trans (h4.trans ?_)
  exact add_le_add h1 (by gcongr)

/-- The mean increment from the price 0, for t = θ⁶. -/
theorem increment_upper : ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1/20 →
    ∀ᶠ n : ℕ in atTop, (∫ X, least (θ^6) n X ∂iidLaw (densLaw lin) n) -
      ∫ X, least 0 n X ∂iidLaw (densLaw lin) n ≤ K*θ^5*(n:ℝ)^(1/3:ℝ) := by
  have := lin_dens.prob
  obtain ⟨A₀, hA₀, hmean⟩ := least_mean
  obtain ⟨A, hA, hvis⟩ := level_visits hA₀
  refine ⟨1 + 1000001*(2*A+1), by positivity, fun θ hθ hθ₀ => ?_⟩
  filter_upwards [hmean, eventually_gt_atTop 0, large_root (max 2 (max (1/θ^2) (1/θ^5)))]
    with n hn3 hn0 hTm
  obtain ⟨T, hTdef⟩ : ∃ T, T = (n:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  rw [← hTdef] at hn3 hTm ⊢
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3⟩ := hTm
  rw [div_le_iff₀ (by positivity)] at m2 m3
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTdef]; exact root_cube n
  have hθ6 : 0 < θ^6 := by positivity
  obtain ⟨N, d, J, hTd, hs, hNJ, hr1, hr2⟩ := exists_depth m1 hn hθ m2 hθ₀
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 2^N := ⟨_, rfl⟩
  rw [← hMdef] at hr1 hr2
  have hM : 0 < M := by rw [hMdef]; positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨x, hc⟩ := exists_cut hM
  obtain ⟨H, hH, hHv⟩ := hvis n T d J (by linarith) hn hTd hs (fun X => least 2 n X + 1)
    ((least_measurable hn0 (by norm_num)).add_const 1)
    (fun X => by have := least_nonneg (s := 2) (by norm_num) X; positivity)
    ((least_integrable hn0 (by norm_num)).add (integrable_const _)) hn3
  obtain ⟨hV1, hV2, hV3⟩ := hH N hNJ
  -- the size of the added loss
  have hq : n*(2*(1/(M:ℝ)))^3/12 + θ^6 ≤ 1000001*θ^6 := by
    have h1 : n*(2*(1/(M:ℝ)))^3/12 = 2/3*(T/M)^3 := by rw [hn]; field_simp; norm_num
    have h2 : (T/(M:ℝ))^3 ≤ ((10*θ)^2)^3 := by gcongr
    have h3 : ((10*θ)^2)^3 = 1000000*θ^6 := by ring
    linarith
  have hy : √T*√((2:ℝ)^N) ≤ T/θ := by
    rw [← Real.sqrt_mul hT.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (M:ℝ) ≤ T/(50*θ^2) := by
      rw [le_div_iff₀ hM'] at hr1
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (2:ℝ)^N = M := by rw [hMdef]; push_cast; rfl
    rw [h2]
    calc T*M ≤ T*(T/(50*θ^2)) := by gcongr
      _ = 1/50*(T/θ)^2 := by field_simp
      _ ≤ (T/θ)^2 := by have := sq_nonneg (T/θ); linarith
  -- the pointwise bound and its mean
  have hpt : ∀ᵐ X ∂iidLaw (densLaw lin) n, least (θ^6) n X ≤
      least 0 n X + (1 + 1000001*θ^6*(2*H N X + 1)) := by
    filter_upwards [hHv, lin_dens.reg n] with X hX hreg
    have h1 := least_thin hMdef hn0 hθ6.le hc (fun i => (hreg.mem i).1.le)
      fun B hB hl β => hX B hB hl β N hNJ
    have h2 : 0 ≤ 2*H N X + 1 := by linarith [hV2 X]
    have h3 := mul_le_mul_of_nonneg_right hq h2
    linarith
  have i0 := least_integrable hn0 (le_refl (0:ℝ))
  have i1 : Integrable (fun X => 2*H N X + 1) (iidLaw (densLaw lin) n) :=
    (hV1.const_mul 2).add (integrable_const _)
  have i2 : Integrable (fun X => 1000001*θ^6*(2*H N X + 1)) (iidLaw (densLaw lin) n) :=
    i1.const_mul _
  have i3 : Integrable (fun X => 1 + 1000001*θ^6*(2*H N X + 1)) (iidLaw (densLaw lin) n) :=
    (integrable_const _).add i2
  have h1 := integral_mono_ae (least_integrable hn0 hθ6.le) (i0.add i3) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add i0 i3, integral_add (integrable_const _) i2, integral_const_mul,
    integral_add (hV1.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h1
  have h2 : (∫ X, H N X ∂iidLaw (densLaw lin) n) ≤ A*(T/θ) :=
    hV3.trans (mul_le_mul_of_nonneg_left hy hA)
  have h3 : 1 ≤ T/θ := by rw [le_div_iff₀ hθ]; linarith
  have h4 : 1000001*θ^6*(2*(∫ X, H N X ∂iidLaw (densLaw lin) n) + 1) ≤
      1000001*θ^6*((2*A+1)*(T/θ)) := by
    gcongr; linarith
  have h5 : 1000001*θ^6*((2*A+1)*(T/θ)) = 1000001*(2*A+1)*(θ^5*T) := by field_simp
  have h6 : (1 + 1000001*(2*A+1))*θ^5*T = θ^5*T + 1000001*(2*A+1)*(θ^5*T) := by ring
  linarith

/-- **The upper bound.** -/
theorem priceP_order_upper : ∃ K : ℝ, ∀ s, 0 < s → priceP s - sharpC ≤ K*s^(5/6:ℝ) := by
  obtain ⟨K, hK, H⟩ := increment_upper
  have hI := linI_pos
  have h1 (θ : ℝ) (hθ : 0 < θ) (hθθ : θ ≤ 1/20) :
      priceP (2/3*θ^6) - sharpC ≤ K/linI*θ^5 := by
    have ht : 0 < θ^6 := by positivity
    have h2 := (least_tendsto ht.le).sub (least_tendsto le_rfl)
    have h3 : priceG density (θ^6) - priceG density 0 ≤ K*θ^5 := by
      refine le_of_tendsto h2 ?_
      filter_upwards [H θ hθ hθθ, large_root 1] with n h4 hT
      rw [← sub_div, div_le_iff₀ (by linarith)]
      exact h4
    have h4 := (priceG_bounds ht.le).1
    rw [priceG_zero] at h3
    rw [div_mul_eq_mul_div K, le_div_iff₀ hI]
    linarith
  have hC : 0 ≤ sharpC := by rw [← priceP_zero]; exact priceP_nonneg le_rfl
  refine ⟨max (32*(K/linI)) (3*40^5), fun s hs => ?_⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = s^(1/6:ℝ) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; positivity
  have e1 : s = σ^6 := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have e2 : s^(5/6:ℝ) = σ^5 := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have e3 : s^(2/3:ℝ) = σ^4 := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  rw [e2]
  have hσ5 : 0 < σ^5 := by positivity
  rcases le_or_gt σ (1/40) with h | h
  · have h2 := h1 (2*σ) (by positivity) (by linarith)
    have h3 : priceP s ≤ priceP (2/3*(2*σ)^6) := by
      refine priceP_mono (mem_Ici.mpr hs.le) (mem_Ici.mpr (by positivity)) ?_
      rw [e1]
      have : 0 < σ^6 := by positivity
      have h4 : 2/3*(2*σ)^6 = 128/3*σ^6 := by ring
      linarith
    calc priceP s - sharpC ≤ K/linI*(2*σ)^5 := by linarith
      _ = 32*(K/linI)*σ^5 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h2 := priceP_growth hs.le
    rw [e3] at h2
    have h3 : 1 ≤ 40*σ := by linarith
    have h4 : 1 ≤ (40*σ)^5 := one_le_pow₀ h3
    have h5 : σ^4 ≤ 40*σ^5 := by
      calc σ^4 = σ^4*1 := (mul_one _).symm
        _ ≤ σ^4*(40*σ) := by gcongr
        _ = _ := by ring
    calc priceP s - sharpC ≤ 2 + σ^4 := by linarith
      _ ≤ 2*(40*σ)^5 + 40*σ^5 := by linarith
      _ ≤ 3*40^5*σ^5 := by rw [mul_pow]; nlinarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The price of few bins at small s.** P(s) - P(0) is of the order s^(5/6). -/
theorem priceP_order : ∃ c K : ℝ, 0 < c ∧
    (∀ s, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC) ∧
    ∀ s, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ) := by
  obtain ⟨c, hc, h1⟩ := priceP_order_lower
  obtain ⟨K, h2⟩ := priceP_order_upper
  exact ⟨c, K, hc, h1, h2⟩

end OracleCount.Budget
