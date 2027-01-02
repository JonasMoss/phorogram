module

public import MenuLower.Main
public import MeshExcess.Order
public import GridGeneral.Risk
import Mathlib.Tactic

/-! # The excess of a menu over free knots, for menus of l n^(1/3) knots

`excess_order`: let f be a density in H¹[0,1] that is not uniform, and G = ⌊l n^(1/3)⌋. For large l,
and then for all large n, the mean loss with the G equal cells exceeds the mean loss with free knots
by at most K (nG)^(-1/2), and with any other menu of G knots by at least c (nG)^(-1/2). Here l is
fixed before n. The range where l grows with n is not covered. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk GeneralPilot GridGeneral ScoreWeight

variable {f : ℝ → ℝ}

/-- One point, with equal cells of width 1/l. -/
theorem point_even {a b κ K l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hκ : 0 ≤ κ)
    (hK : 0 ≤ K) (h : ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2) (hl : 1 ≤ l) :
    gridC a b (1/l) ≤ sharpC * (b*a)^(2/3:ℝ) + (κ * (b + a^2) + K*a^2)/√l := by
  have hl0 : 0 < l := by linarith
  have hs : 0 < √l := Real.sqrt_pos.2 hl0
  have hs1 : 1 ≤ √l := Real.one_le_sqrt.2 hl
  have hs2 : √l^2 = l := Real.sq_sqrt hl0.le
  obtain ⟨S, hS⟩ : ∃ S, S = b^(1/3:ℝ) * a^(2/3:ℝ) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ by positivity
  have hS2 : S*√S = √b*a := by
    have e1 : (S*√S)^2 = b*a^2 := by
      rw [mul_pow, Real.sq_sqrt hS0, ← pow_succ, hS, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_mul ha]
      norm_num
    have e2 : (√b*a)^2 = b*a^2 := by rw [mul_pow, Real.sq_sqrt hb]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 (e1.trans e2.symm)
  have hS3 : S*√S ≤ b + a^2 := by
    rw [hS2]; nlinarith [sq_nonneg (√b - a), Real.sq_sqrt hb, sq_nonneg a]
  have hKl : K/l^2*a^2 ≤ K*a^2/√l := by
    have : √l ≤ l^2 := by nlinarith
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hs this
  have main : gridC a b (1/l) ≤ sharpC * (b*a)^(2/3:ℝ) + κ*(S*√S)/√l + K/l^2*a^2 := by
    rcases hS0.eq_or_lt with h0 | h0
    · have := point_up ha hb hab hκ hK h one_pos hl0 (by rw [← hS, ← h0]; linarith) le_rfl
      rw [← hS, ← h0] at this
      simpa [← h0] using this
    · have := point_up ha hb hab hκ hK h (div_pos hl0 h0) hl0
        (by rw [← hS]; exact (div_mul_cancel₀ l h0.ne').le) le_rfl
      rw [← hS, Real.sqrt_div' _ h0.le] at this
      have h1 : 0 < √S := Real.sqrt_pos.2 h0
      have e : κ/(√l/√S)*S = κ*(S*√S)/√l := by field_simp
      rwa [e] at this
  have h2 : κ*(S*√S)/√l ≤ κ*(b+a^2)/√l :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 hκ) hs.le
  rw [add_div]
  linarith

/-- The limiting loss with l n^(1/3) equal cells. -/
theorem even_upper (h : H1Density f) : ∃ K > 0, ∀ l : ℝ, 1 ≤ l →
    ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l) ≤ freeConst f + K/√l := by
  obtain ⟨c₁, c₂, hc, hφ⟩ := MeshExcess.mesh_excess_order
  have hc₂ : 0 ≤ c₂ := by
    have := (hφ 1 le_rfl).1.trans (hφ 1 le_rfl).2
    rw [Real.sqrt_one, div_one, div_one] at this
    exact hc.le.trans this
  obtain ⟨K, hK, h2⟩ := excess_up (r₀ := 1) hc₂ fun r _ hr => (hφ r hr).2
  have hf : Integrable f unitVol := Integrable.congr (h.dens.cont.intervalIntegrable 0 1).1
    ((GridGeneral.ext_ae f).mono fun x hx => hx.1)
  have i1 := (freeW_int h).const_mul sharpC
  have i2 : Integrable (fun x => c₂*(f x + |deriv f x|^2) + K*|deriv f x|^2) unitVol :=
    ((hf.add (sq_int h)).const_mul c₂).add ((sq_int h).const_mul K)
  have h0 : 0 ≤ ∫ x, (c₂*(f x + |deriv f x|^2) + K*|deriv f x|^2) ∂unitVol :=
    integral_nonneg_of_ae ((h1_ae h).mono fun x hx => by
      have := hx.1; change 0 ≤ c₂*(f x + |deriv f x|^2) + K*|deriv f x|^2; positivity)
  refine ⟨(∫ x, (c₂*(f x + |deriv f x|^2) + K*|deriv f x|^2) ∂unitVol) + 1, by positivity,
    fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  have e := integral_add i1 (i2.div_const (√l))
  rw [integral_const_mul, ← freeConst_eq, integral_div] at e
  have h3 : ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l) ≤
      ∫ x, (sharpC * freeW f x + (c₂*(f x + |deriv f x|^2) + K*|deriv f x|^2)/√l) ∂unitVol := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_of_nonneg (μ := unitVol) ?_ (i1.add (i2.div_const _)) ?_
    · exact (h1_ae h).mono fun x hx => gridC_nonneg _ hx.1 (one_div_pos.2 hl0).le
    · exact (h1_ae h).mono fun x hx => point_even (abs_nonneg _) hx.1 hx.2 hc₂ hK h2 hl
  refine h3.trans (e.le.trans ?_)
  gcongr
  linarith

/-- **The order of the excess for l n^(1/3) allowed knots.** `gridLoss` is the least loss over the
histograms with knots in {0, 1/G, …, 1}, `knotLoss` over those with knots in M ∪ {0,1}, and
`oracleLoss` over all histograms. M is chosen before the sample is seen. -/
theorem excess_order (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ G : ℕ, G = ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ →
        ∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤ K/√(n*G) ∧
        ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
          c/√(n*G) ≤ ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n -
            ∫ X, oracleLoss f X ∂sampleLaw f n := by
  obtain ⟨c, hc, hlow⟩ := menu_lower
  obtain ⟨K, hK, hup⟩ := even_upper h
  have hJ := scoreJ_pos h hne
  obtain ⟨u, hu⟩ : ∃ u, u = c * (scoreJ f)^(3/2:ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ mul_pos hc (Real.rpow_pos_of_pos hJ _)
  refine ⟨u/4, K+1, by positivity, by positivity, ?_⟩
  filter_upwards [hlow f h (u/4) (by positivity), eventually_ge_atTop 1] with l h1 hl
  have hl0 : 0 < l := by linarith
  have hs : 0 < √l := Real.sqrt_pos.2 hl0
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun n : ℕ => (⌊l * (n:ℝ)^(1/3:ℝ)⌋₊:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl0.le).comp ht
  have h2 := (grid_critical_risk h hl0 hG).eventually_lt_const
    ((hup l hl).trans_lt (show _ < freeConst f + K/√l + 1/2/√l by
      have : 0 < 1/2/√l := by positivity
      linarith))
  have h3 := oracle_tendsto h
  have hp : 0 < min (1/2) (u/4)/√l := div_pos (lt_min (by norm_num) (by positivity)) hs
  have h4 := h3.eventually_const_lt (sub_lt_self _ hp)
  have h5 := h3.eventually_lt_const (lt_add_of_pos_right _ hp)
  filter_upwards [h1, h2, h4, h5, ht.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n h1 h2 h4 h5 hn1 hn G hGn
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨t, htn⟩ : ∃ t, t = (n:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := htn ▸ by positivity
  have hn3 : (n:ℝ) = t^3 := by
    rw [htn, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hn2 : (n:ℝ)^(2/3:ℝ) = t^2 := by
    rw [htn, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  change freeConst f - _ < _ at h4
  change _ < freeConst f + _ at h5
  rw [← htn] at h1 hn1 hGn
  rw [← htn, ← hGn, hn2] at h2
  rw [hn2] at h1 h4 h5
  have hlt : 1 ≤ l*t := by nlinarith
  have g1 : (G:ℝ) ≤ l*t := hGn ▸ Nat.floor_le (by positivity)
  have g2 : l*t/4 ≤ G := by
    have := Nat.lt_floor_add_one (l*t)
    rw [← hGn] at this
    have h1G : (1:ℝ) ≤ G := by
      exact_mod_cast (hGn ▸ Nat.floor_pos.2 hlt : 0 < G)
    linarith
  have hG0 : (0:ℝ) < G := by nlinarith
  -- the two sides of √(nG) ≈ t²√l
  have r1 : √((n:ℝ)*G) ≤ t^2*√l := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hl0.le, hn3]
    calc t^3*G ≤ t^3*(l*t) := by gcongr
      _ = _ := by ring
  have r2 : t^2*√l ≤ 2*√((n:ℝ)*G) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt hl0.le, Real.sq_sqrt (by positivity), hn3]
    calc (t^2)^2*l = 4*(t^3*(l*t/4)) := by ring
      _ ≤ 4*(t^3*G) := by gcongr
      _ = _ := by ring
  have r0 : 0 < √((n:ℝ)*G) := Real.sqrt_pos.2 (by positivity)
  have ht2 : 0 < t^2 := by positivity
  have m1 : min (1/2) (u/4)/√l ≤ 1/2/√l := div_le_div_of_nonneg_right (min_le_left _ _) hs.le
  have m2 : min (1/2) (u/4)/√l ≤ u/4/√l := div_le_div_of_nonneg_right (min_le_right _ _) hs.le
  refine ⟨?_, fun M hM hcard => ?_⟩
  · have h6 : t^2 * (∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
        (K+1)/√l := by
      have : (K+1)/√l = K/√l + 1/2/√l + 1/2/√l := by ring
      rw [mul_sub, this]
      change _ < freeConst f + _ + _ at h2
      unfold freeConst at *
      linarith
    rw [← le_div_iff₀' ht2, div_div] at h6
    refine h6.trans (div_le_div_of_nonneg_left (by positivity) r0 ?_)
    linarith
  · have h7 := h1 M hM ((Nat.cast_le.2 hcard).trans g1)
    rw [← hu] at h7
    have h6 : u/2/√l ≤ t^2 * (∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n -
        ∫ X, oracleLoss f X ∂sampleLaw f n) := by
      have : (u-u/4)/√l = u/2/√l + u/4/√l := by ring
      rw [mul_sub]
      rw [this] at h7
      unfold freeConst at *
      linarith
    rw [← div_le_iff₀' ht2, div_div] at h6
    refine le_trans ?_ h6
    rw [div_le_div_iff₀ r0 (by positivity)]
    have := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ u/4)
    linarith

/-- The hypotheses hold for the density 1/2 + x. -/
example : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ G : ℕ, G = ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ →
        ∫ X, gridLoss density X G ∂sampleLaw density n -
          ∫ X, oracleLoss density X ∂sampleLaw density n ≤ K/√(n*G) ∧
        ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
          c/√(n*G) ≤ ∫ X, knotLoss density X (M ∪ {0,1}) ∂sampleLaw density n -
            ∫ X, oracleLoss density X ∂sampleLaw density n :=
  excess_order density_h1 fun h => by
    have := h 0 (by norm_num)
    norm_num [density] at this

end OracleCount.MenuLower
