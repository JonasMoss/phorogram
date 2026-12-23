module

public import Tolerance.Needed
public import Tolerance.Step
public import Tolerance.Steep
import Mathlib.Tactic

/-! # The number of bins within a small tolerance, lower bound

For a density that is not uniform and a tolerance τ with τ n^{2/3} → 0, every partition with loss
at most the least loss plus τ has at least c min((n/τ)^{1/5}, n^{2/3}) bins, with high probability
(`needed_small`). This is statement (L) of `oracle/notes/tolerance-general.md`. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure SharpCount Threshold

variable {f : ℝ → ℝ} {n : ℕ} {τ : ℕ → ℝ}

/-- The window length h with h⁵ T = u². -/
def winLen (u T : ℝ) : ℝ := (u^2/T)^(1/5:ℝ)

theorem winLen_facts {u T n : ℝ} (hu : 0 < u) (hT : 0 < T) (hn : n = T^3) :
    0 < winLen u T ∧ (n*winLen u T)^5 = (T^7*u)^2 ∧ (T*winLen u T)^5 = (T^2*u)^2 ∧
      winLen u T^3*√(T/winLen u T) = u ∧ √(T/winLen u T) = (n/u)^(1/5:ℝ) := by
  obtain ⟨h, hh⟩ : ∃ h, h = winLen u T := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh, winLen]; positivity
  have h5 : h^5 = u^2/T := by
    rw [hh, winLen, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h6 : h^5*T = u^2 := by rw [h5]; field_simp
  rw [← hh]
  have e1 : h^3*√(T/h) = u := by
    have h7 : 0 ≤ h^3*√(T/h) := by positivity
    refine (pow_left_inj₀ h7 hu.le two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← h6]; field_simp
  refine ⟨h0, ?_, ?_, e1, ?_⟩
  · rw [hn]; calc (T^3*h)^5 = T^14*(h^5*T) := by ring
      _ = _ := by rw [h6]; ring
  · calc (T*h)^5 = T^4*(h^5*T) := by ring
      _ = _ := by rw [h6]; ring
  · have h7 : √(T/h)^5 = n/u := by
      have h8 : 0 ≤ √(T/h)^5 := by positivity
      refine (pow_left_inj₀ h8 (by rw [hn]; positivity) two_ne_zero).mp ?_
      rw [← pow_mul, show 5*2 = 2*5 by norm_num, pow_mul, Real.sq_sqrt (by positivity), div_pow,
        div_pow, h5, hn]
      field_simp
    rw [← h7, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num

theorem root_seven (hn : 0 < n) : (n:ℝ)^(-(7/3):ℝ) = (((n:ℝ)^(1/3:ℝ))^7)⁻¹ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn'.le, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num

/-- **No partition with few bins is close to the least loss**, for tolerances above
M₁ n^{-7/3}. -/
theorem few_bins_small (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c₀ M₁ : ℝ, 0 < c₀ ∧ 0 < M₁ ∧ ∀ τ : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, M₁*(n:ℝ)^(-(7/3):ℝ) ≤ τ n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0) →
      WHP f fun n X => ∀ B, FreePartition B → histLoss f X B ≤ oracleLoss f X + τ n →
        c₀*(n/τ n)^(1/5:ℝ) < B.card := by
  classical
  have hDe := h.dens
  obtain ⟨hi, hhi0, -, hhi⟩ := exists_max h
  obtain ⟨K, c, c₂, hc, hc₂, hK, hsteep⟩ := steep_ups h hne
  have hlow (q : ℝ × ℝ) (hq : q ∈ K) : ∃ lo : ℝ, 0 < lo ∧ ∀ x ∈ Icc q.1 q.2, lo ≤ ext f x := by
    obtain ⟨k1, k2, k3, k4⟩ := hK q hq
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr k2.le)
      hDe.cont.continuousOn
    refine ⟨ext f x₀, ?_, fun x hx => hmin hx⟩
    rw [ext_eq ⟨k1.trans hx₀.1, hx₀.2.trans k3⟩]; exact k4 x₀ hx₀
  choose! lo₀ hlo₀ hlow using hlow
  obtain ⟨lo, hlo, -, hlo'⟩ := exists_common K lo₀ hlo₀
  have hspot (q : ℝ × ℝ) (hq : q ∈ K) : Spot (ext f) lo hi q.1 q.2 :=
    ⟨(hK q hq).1, (hK q hq).2.1, (hK q hq).2.2.1, hlo,
      fun x hx => (hlo' q hq).trans (hlow q hq x hx), fun x _ => hhi x⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = K.card + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = |oracleC f| + 2 := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨c₅, θ, hc₅, hθ, hstep⟩ := window_step (Λ := Λ) (c₃ := c₂/N) (c := c) (lo := lo)
    (hi := hi) hΛ0 (by positivity) hc hlo hhi0
  obtain ⟨C₆, hC₆⟩ : ∃ C₆, C₆ = 2/c₅ := ⟨_, rfl⟩
  have hC : 0 < C₆ := by rw [hC₆]; positivity
  refine ⟨θ*(1/C₆)^(1/5:ℝ), 1792^5/C₆, by positivity, by positivity, fun τ hτ hlim =>
    WHP.of_mostly fun δ hδ => ?_⟩
  have hδ' : 0 < δ/(3*N) := by positivity
  choose ρ hρ hstep using hstep _ hδ'
  obtain ⟨G, a, hG, hGs, hups⟩ := hsteep ρ hρ
  obtain ⟨e, he, hups⟩ := hups (δ/3) (by positivity)
  have hG1 (p) (hp : p ∈ G) : 0 ≤ p.1 ∧ p.2 ≤ 1 := by
    obtain ⟨-, -, q, hq, h1, h2⟩ := hG p hp
    exact ⟨(hK q hq).1.trans h1, h2.trans (hK q hq).2.2.1⟩
  have hGs' : ∑ p ∈ G, (∫ x in p.1..p.2, |(Ioc (0:ℝ) 1).indicator (deriv f) x - a p|) ≤ ρ*c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) hGs
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (hG p hp).1.le] at hx
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
      ⟨(hG1 p hp).1.trans_lt hx.1, hx.2.trans (hG1 p hp).2⟩)]
  -- the window length
  let H (n : ℕ) : ℝ := winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ))
  have hτ0 : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < τ n ∧ 1792^5 ≤ ((n:ℝ)^(1/3:ℝ))^7*(C₆*τ n) := by
    filter_upwards [hτ, eventually_gt_atTop 0] with n h1 hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    rw [root_seven hn, ← div_eq_mul_inv, div_le_iff₀ (by positivity), div_le_iff₀ hC] at h1
    refine ⟨hn, ?_, by linarith⟩
    have h2 : 0 < τ n*((n:ℝ)^(1/3:ℝ))^7*C₆ := lt_of_lt_of_le (by norm_num) h1
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h2 hC.le) (by positivity)
  have hH1 : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ 1792^2 ≤ n*H n := by
    filter_upwards [hτ0] with n ⟨hn, h1, h2⟩
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    obtain ⟨w1, w2, -⟩ := winLen_facts (mul_pos hC h1) hT (root_cube n)
    refine ⟨w1, ?_⟩
    refine le_of_pow_le_pow_left₀ (show 5 ≠ 0 by norm_num) (by positivity) ?_
    change _ ≤ ((n:ℝ)*winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ)))^5
    rw [w2, ← pow_mul, show 2*5 = 5*2 by norm_num, pow_mul]
    gcongr
  have hH2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*H n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((C₆*((n:ℝ)^(2/3:ℝ)*τ n))^2)^(1/5:ℝ)) atTop (𝓝 0) := by
      have h2 := ((hlim.const_mul C₆).pow 2).rpow_const (p := (1/5:ℝ)) (.inr (by norm_num))
      simpa using h2
    refine h1.congr' ?_
    filter_upwards [hτ0] with n ⟨hn, h2, _⟩
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    obtain ⟨w1, -, w3, -⟩ := winLen_facts (mul_pos hC h2) hT (root_cube n)
    have h3 : (C₆*((n:ℝ)^(2/3:ℝ)*τ n))^2 = ((n:ℝ)^(1/3:ℝ)*H n)^5 := by
      rw [root_sq n]; change _ = ((n:ℝ)^(1/3:ℝ)*winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ)))^5
      rw [w3]; ring
    have h4 : 0 ≤ (n:ℝ)^(1/3:ℝ)*H n := mul_nonneg hT.le w1.le
    rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul h4]; norm_num
  -- the events
  have m1 : Mostly f (K.card*(δ/(3*N))) fun n X => ∀ q ∈ K, ∀ B, FreePartition B →
      n*(∫ x in q.1..q.2, (histogram X B x - ext f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      c₂/N*(n:ℝ)^(2/3:ℝ) ≤ ups X B (pieces G ∩ Icc q.1 q.2) →
      (B.card:ℝ) ≤ θ*√((n:ℝ)^(1/3:ℝ)/H n) →
      ∀ L, (∀ Q, FreePartition Q → L ≤ lossOf (ext f) X Q) →
        c₅*H n^3*√((n:ℝ)^(1/3:ℝ)/H n) ≤ lossOf (ext f) X B - L := by
    refine Mostly.ball K fun q hq => ?_
    have h1 := hstep (ext f) _ q.1 q.2 hDe (hspot q hq) hhi G a
      (fun p hp => ⟨(hG p hp).1, (hG p hp).2.1⟩) hGs' H hH1 hH2
    rw [h.law_ext] at h1
    exact h1
  have m2 := (oracle_sure h one_pos).mostly (show 0 < δ/3 by positivity)
  refine ((m1.and hups).and m2).transfer ?_ ?_
  · have h1 : (K.card:ℝ)*(δ/(3*N)) ≤ δ/3 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), hN]
      linarith
    linarith
  filter_upwards [hτ0, hlim.eventually_le_const (show 0 < min 1 e by positivity)]
    with n ⟨hn, t1, _⟩ t2 X ⟨⟨x1, x2⟩, x3⟩ B hB hl
  by_contra! hcard
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn0 _
  obtain ⟨-, -, -, w4, w5⟩ := winLen_facts (mul_pos hC t1) hT (root_cube n)
  have hY : θ*(1/C₆)^(1/5:ℝ)*(n/τ n)^(1/5:ℝ) = θ*√((n:ℝ)^(1/3:ℝ)/H n) := by
    change _ = θ*√((n:ℝ)^(1/3:ℝ)/winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ)))
    rw [w5, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; field_simp
  rw [hY] at hcard
  have hnτ : n*τ n = ((n:ℝ)^(2/3:ℝ)*τ n)*(n:ℝ)^(1/3:ℝ) := by
    rw [mul_right_comm, ← Real.rpow_add hn0]; norm_num
  have u1 : n*histLoss f X B ≤ n*oracleLoss f X + min 1 e*(n:ℝ)^(1/3:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hl hn0.le
    rw [mul_add, hnτ] at h1
    exact h1.trans (by gcongr)
  have hex : Excess f X B e := ⟨hB, u1.trans (by gcongr; exact min_le_right _ _)⟩
  have hloss (Q : Bins) (hQ : FreePartition Q) : lossOf (ext f) X Q = histLoss f X Q := by
    rw [← hQ.histLoss_cont X hDe.cont, histLoss_ext]
  have hbud : n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) := by
    have h1 := (abs_le.mp x3).2
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (oracleC f)) hT.le
    have h3 := mul_le_mul_of_nonneg_right (min_le_left 1 e) hT.le
    rw [hΛ]; linarith
  -- one of the intervals has its share of the up-crossings
  obtain ⟨q, hq, hshare⟩ : ∃ q ∈ K, c₂/N*(n:ℝ)^(2/3:ℝ) ≤ ups X B (pieces G ∩ Icc q.1 q.2) := by
    by_contra! hno
    have h1 := x2 B hex
    have h2 := ups_le_sum K X B (fun q => pieces G ∩ Icc q.1 q.2) (A := pieces G) fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      obtain ⟨-, -, q, hq, h1, h2⟩ := hG p hp
      exact mem_iUnion₂.mpr ⟨q, hq, hx, h1.trans hxp.1, hxp.2.trans h2⟩
    have h3 := Finset.sum_le_card_nsmul K _ _ fun q hq => (hno q hq).le
    rw [nsmul_eq_mul] at h3
    have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hn0 _
    have h4 : (K.card:ℝ)*(c₂/N*(n:ℝ)^(2/3:ℝ)) < c₂*(n:ℝ)^(2/3:ℝ) := by
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ hR
      rw [← mul_div_assoc, div_lt_iff₀ hN0, hN]; linarith
    linarith
  obtain ⟨k1, k2, k3, -⟩ := hK q hq
  have hfin := x1 q hq B hB (by
      refine le_trans ?_ hbud
      rw [loss_ext k1 k2.le k3]
      exact mul_le_mul_of_nonneg_left (loss_interval h X hB k1 k2.le k3) hn0.le) hshare hcard
    (oracleLoss f X) fun Q hQ => by rw [hloss Q hQ]; exact oracleLoss_le f X hQ
  rw [hloss B hB, mul_assoc] at hfin
  change c₅*(winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ))^3 *
    √((n:ℝ)^(1/3:ℝ)/winLen (C₆*τ n) ((n:ℝ)^(1/3:ℝ)))) ≤ _ at hfin
  rw [w4, ← mul_assoc, hC₆, mul_div_cancel₀ _ hc₅.ne'] at hfin
  linarith

/-- **The number of bins within a small tolerance.** Let f be a density that is not uniform. For
every M there is a constant c > 0, depending on f and M only, such that for every sequence τ > 0
with n^{2/3} τ → 0, with probability tending to one, the least number of bins of a partition with
loss at most the least loss plus τ is at least c min((n/τ)^{1/5}, n^{2/3}), and at least c n^{2/3}
if τ ≤ M n^{-7/3}. -/
theorem needed_small (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0) →
      WHP f fun n X =>
        c*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤ leastBins f X (τ n) ∧
        (τ n ≤ M*(n:ℝ)^(-(7/3):ℝ) → c*(n:ℝ)^(2/3:ℝ) ≤ leastBins f X (τ n)) := by
  obtain ⟨c₀, M₁, hc₀, hM₁, hmain⟩ := few_bins_small h hne
  -- (n/(m n^{-7/3}))^{1/5} = m^{-1/5} n^{2/3}
  have hpow (n : ℕ) (hn : 0 < n) (m : ℝ) (hm : 0 < m) :
      (n/(m*(n:ℝ)^(-(7/3):ℝ)))^(1/5:ℝ) = (1/m)^(1/5:ℝ)*(n:ℝ)^(2/3:ℝ) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : n/(m*(n:ℝ)^(-(7/3):ℝ)) = 1/m*(n:ℝ)^(10/3:ℝ) := by
      rw [Real.rpow_neg hn0.le, show (10/3:ℝ) = 1+7/3 by norm_num, Real.rpow_add hn0, Real.rpow_one]
      field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, a = min 1 ((1/M₁)^(1/5:ℝ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min 1 ((1/max M 1)^(1/5:ℝ)) := ⟨_, rfl⟩
  have hM' : 0 < max M 1 := one_pos.trans_le (le_max_right _ _)
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_left _ _
  have hb1 : b ≤ 1 := by rw [hb]; exact min_le_left _ _
  refine ⟨c₀*a*b, by positivity, fun τ hτ hlim => ?_⟩
  have h1 := hmain (fun n => max (τ n) (M₁*(n:ℝ)^(-(7/3):ℝ)))
    (Eventually.of_forall fun n => le_max_right _ _) (by
      have h2 : Tendsto (fun n : ℕ => M₁*(n:ℝ)^(-(5/3):ℝ)) atTop (𝓝 0) := by
        have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 5/3 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul M₁
        simpa using this
      have h3 := hlim.add h2
      rw [add_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
        ((hτ n).le.trans (le_max_left _ _))) ?_ h3
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have h4 : (n:ℝ)^(2/3:ℝ)*(M₁*(n:ℝ)^(-(7/3):ℝ)) = M₁*(n:ℝ)^(-(5/3):ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hn0]; norm_num
      rw [← h4, ← mul_add]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (hτ n).le)
  refine WHP.of_mostly fun δ hδ => (h1.mostly hδ).transfer le_rfl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X hX
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hn0 _
  have hτn := hτ n
  obtain ⟨B, hB, hc, hl⟩ := leastBins_spec f X hτn
  have h2 := hX B hB (hl.trans (by gcongr; exact le_max_left _ _))
  rw [hc] at h2
  have h3 : a*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤
      (n/max (τ n) (M₁*(n:ℝ)^(-(7/3):ℝ)))^(1/5:ℝ) := by
    have h0 : 0 ≤ min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) := le_min (by positivity) hR.le
    rcases le_total (M₁*(n:ℝ)^(-(7/3):ℝ)) (τ n) with h4 | h4
    · rw [max_eq_left h4]
      exact (mul_le_of_le_one_left h0 ha1).trans (min_le_left _ _)
    · rw [max_eq_right h4, hpow n hn M₁ hM₁]
      exact mul_le_mul (by rw [ha]; exact min_le_right _ _) (min_le_right _ _) h0 (by positivity)
  have h4 : c₀*a*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤ leastBins f X (τ n) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h3 hc₀.le).trans h2.le
  refine ⟨le_trans ?_ h4, fun hle => le_trans ?_ h4⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hb1) ?_
    exact le_min (by positivity) hR.le
  · rw [mul_assoc (c₀*a)]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (mul_le_of_le_one_left hR.le hb1)) (by positivity)
    have h5 : τ n ≤ max M 1*(n:ℝ)^(-(7/3):ℝ) := hle.trans (by gcongr; exact le_max_left _ _)
    calc b*(n:ℝ)^(2/3:ℝ) ≤ (1/max M 1)^(1/5:ℝ)*(n:ℝ)^(2/3:ℝ) := by
          gcongr; rw [hb]; exact min_le_right _ _
      _ = (n/(max M 1*(n:ℝ)^(-(7/3):ℝ)))^(1/5:ℝ) := (hpow n hn _ hM').symm
      _ ≤ _ := by gcongr

end OracleCount.Tolerance
