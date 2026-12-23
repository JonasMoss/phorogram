module

public import CountClt.EnvelopeCurve
public import CountClt.EnvelopeNoise
public import AlmostSure.Costs
public import SharpRisk.MassVar
public import H1Counts.Public
import Mathlib.Tactic

/-! # The envelope of the number of bins in a window

Lemma 6 of `oracle/notes/clt-lean.md`, in the Poisson model. In a window [x,z) all counts of the
problems on all subintervals [a,c) that are not too short have one bound Y (`envelope`). The moment
of order q of Y is at most M q times (n^{2/3}(z-x))^q. The proof compares with a partition into
cells of order n^{-1/3}. This bounds the energy of the curve of the minimizer, and the up-crossings
in each cell bound the count. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f : ℝ → ℝ} {n m K : ℕ} {w : Batch} {a b c l r x y z T lo hi Λ δ ℓ : ℝ} {P Q : Bins}

/-! ### Sequences of knots -/

/-- A point between the first and the last knot lies in some step. -/
theorem exists_cell {t : ℕ → ℝ} {N : ℕ} (h0 : t 0 ≤ y) (h1 : y < t N) :
    ∃ i < N, t i ≤ y ∧ y < t (i+1) := by
  induction N with
  | zero => exact absurd h0 h1.not_ge
  | succ N ih =>
    by_cases h : y < t N
    · obtain ⟨i, hi, h2⟩ := ih h
      exact ⟨i, hi.trans N.lt_succ_self, h2⟩
    · exact ⟨N, N.lt_succ_self, not_lt.mp h, h1⟩

theorem seqBins_partOn {t : ℕ → ℝ} (hm : Monotone t) (h0 : t 0 = a) (h1 : t K = c) :
    PartOn a c (seqBins t K) := by
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
    exact ⟨h0 ▸ hm (Nat.zero_le i), hlt, h1 ▸ hm (Finset.mem_range.mp hi)⟩
  · intro e he d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
    rcases lt_trichotomy i j with h | rfl | h
    · exact .inr (.inl (hm h))
    · exact .inl rfl
    · exact .inr (.inr (hm h))
  · intro y hy
    obtain ⟨i, hi, h2, h3⟩ := exists_cell (h0 ▸ hy.1) (h1 ▸ hy.2)
    exact ⟨(t i, t (i+1)), Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h2.trans_lt h3⟩, rfl⟩, h2, h3⟩

/-- Knots close to an end of [a,c] move to this end. -/
def snap (a c δ y : ℝ) : ℝ := if y < a+δ then a else if c-δ < y then c else y

/-- A partition of [a,c) near the grid x, x+ℓ, …, without short bins. -/
theorem snap_grid (hδ : 0 < δ) (hℓ : 2*δ ≤ ℓ) (hac : 2*δ ≤ c-a) (hxa : x ≤ a)
    (hcz : c ≤ x + K*ℓ) : Monotone (fun j : ℕ => snap a c δ (x + j*ℓ)) ∧
      snap a c δ (x + (0:ℕ)*ℓ) = a ∧ snap a c δ (x + K*ℓ) = c ∧
      (∀ j : ℕ, snap a c δ (x + j*ℓ) ∈ Icc a c) ∧
      ∀ j : ℕ, snap a c δ (x + j*ℓ) < snap a c δ (x + (j+1:ℕ)*ℓ) →
        δ ≤ snap a c δ (x + (j+1:ℕ)*ℓ) - snap a c δ (x + j*ℓ) ∧
        x + j*ℓ - δ ≤ snap a c δ (x + j*ℓ) ∧
        snap a c δ (x + (j+1:ℕ)*ℓ) ≤ x + (j+1:ℕ)*ℓ + δ := by
  refine ⟨monotone_nat_of_le_succ fun j => ?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · push_cast; unfold snap; split_ifs <;> nlinarith
  · unfold snap; rw [ite_eq_left (by push_cast; linarith)]
  · unfold snap; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  · unfold snap; split_ifs <;> constructor <;> linarith
  · push_cast; unfold snap
    split_ifs <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ### The law of a density -/

instance densLaw_null : NullSingletonClass (densLaw f) := by unfold densLaw; infer_instance

theorem densLaw_mass (h : H1Density f) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (densLaw f).real (Ico l r) = ∫ x in l..r, f x := by
  rw [← h.law_ext, densLaw_Ico h.dens hl hlr hr, prim_sub h.dens.cont]
  refine intervalIntegral.integral_congr fun x hx => ext_eq ?_
  rw [uIcc_of_le hlr] at hx
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

theorem densLaw_time (h : H1Density f) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    lawTime (densLaw f) r - lawTime (densLaw f) l = ∫ x in l..r, f x := by
  have := h.prob
  rw [← densLaw_mass h hl hlr hr, lawTime, cdf_eq_real, cdf_eq_real,
    measureReal_congr Ico_ae_eq_Ioc, ← Iic_union_Ioc_eq_Iic hlr,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]

/-- The bounds for the density that the constants depend on. -/
structure Bounds (f : ℝ → ℝ) (lo hi Λ : ℝ) : Prop where
  lo_pos : 0 < lo
  low : ∀ x ∈ Icc (0:ℝ) 1, lo ≤ f x
  high : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi
  lip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)

theorem Bounds.mass (h : Bounds f lo hi Λ) (hf : Continuous f) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : lo*(r-l) ≤ ∫ x in l..r, f x ∧ (∫ x in l..r, f x) ≤ hi*(r-l) := by
  have hI (u : ℝ) : (∫ _ in l..r, u) = u*(r-l) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  constructor
  · rw [← hI]
    exact intervalIntegral.integral_mono_on hlr intervalIntegrable_const (hf.intervalIntegrable _ _)
      fun x hx => h.low x ⟨hl.trans hx.1, hx.2.trans hr⟩
  · rw [← hI]
    exact intervalIntegral.integral_mono_on hlr (hf.intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => h.high x ⟨hl.trans hx.1, hx.2.trans hr⟩

theorem Bounds.slope (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) :
    MinSlope (lawTime (densLaw f)) lo :=
  ⟨h.lo_pos, fun x y hx hxy hy => by
    rw [densLaw_time hd hx hxy hy]; exact (h.mass hf hx hxy hy).1⟩

theorem Bounds.free_le (h : Bounds f lo hi Λ) (hf : Continuous f) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : freeCost f n l r ≤ n * (Λ^2*(r-l)^3) := by
  refine (freeCost_le_const hf n le_rfl hlr le_rfl (f l)).trans
    (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
  have h1 : (∫ x in l..r, (f x - f l)^2) ≤ ∫ _ in l..r, (Λ*(r-l))^2 := by
    refine intervalIntegral.integral_mono_on hlr
      (((hf.sub continuous_const).pow 2).intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => ?_
    have h2 := h.lip l x hl hx.1 (hx.2.trans hr)
    have h3 := h.lip l r hl hlr hr
    have h4 : Λ*(x-l) ≤ Λ*(r-l) := by
      rcases hx.1.eq_or_lt with h5 | h5
      · rw [← h5, sub_self, mul_zero]; exact (abs_nonneg _).trans h3
      · have h6 : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (sub_pos.mpr h5)
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) h6
    rw [← sq_abs (f x - f l)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h4) 2
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### One window at a fixed sample size -/

/-- Constant term, and factor of the squared noise, in the cost of one cell. -/
def cellConst (Λ b : ℝ) : ℝ := 27*Λ^2*b^3 + 4/b

/-- Moment bounds of the contribution of one cell, in units n^{1/3}. -/
def envCell (lo hi Λ b : ℝ) (k : ℕ) : ℝ :=
  2^(k-1) * (√(2*b*hi)^k * windowBound k + 2^(k-1) *
    ((30*√(2*b*hi)/lo*(16/b))^k * Tube.momentBound 2 (√(6*b*hi)+1) (2*k) +
      (30*√(2*b*hi)/lo*cellConst Λ b)^k))

/-- The cost of a bin whose length is between b/(2T) and 3b/T. -/
theorem cell_cost (h : Bounds f lo hi Λ) (hf : Continuous f) (hb : 0 < b) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hl : 0 ≤ l) (hr : r ≤ 1) (h1 : b/(2*T) ≤ r-l) (h2 : r-l ≤ 3*b/T)
    {U : ℝ} (hU : |(cnt w l r : ℝ) - n * ∫ x in l..r, f x| ≤ T*(2*U+1)) :
    binCost f n w (l,r) ≤ cellConst Λ b + 16/b*U^2 := by
  have h3 : 0 < r-l := lt_of_lt_of_le (by positivity) h1
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  rw [binCost_eq hf hn0 w (sub_pos.mp h3), prim_sub hf]
  have h4 : (n:ℝ) * (Λ^2*(r-l)^3) ≤ 27*Λ^2*b^3 := by
    have h5 := pow_le_pow_left₀ h3.le h2 3
    calc (n:ℝ) * (Λ^2*(r-l)^3) ≤ T^3*(Λ^2*(3*b/T)^3) := by rw [hn]; gcongr
      _ = _ := by field_simp; ring
  have h5 : ((cnt w l r : ℝ) - n * ∫ x in l..r, f x)^2 / (n*(r-l)) ≤ 4/b + 16/b*U^2 := by
    rw [div_le_iff₀ (by rw [hn]; positivity), ← sq_abs]
    have h6 := pow_le_pow_left₀ (abs_nonneg _) hU 2
    have h7 : T^2*b/2 ≤ n*(r-l) := by
      calc T^2*b/2 = T^3*(b/(2*T)) := by field_simp
        _ ≤ _ := by rw [hn]; gcongr
    calc _ ≤ (T*(2*U+1))^2 := h6
      _ ≤ T^2*(2 + 8*U^2) := by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg (2*U-1))]
      _ = (4/b + 16/b*U^2)*(T^2*b/2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h6 := h.free_le (n := n) hf hl (sub_pos.mp h3).le hr
  unfold cellConst; linarith

/-- The grid of cells of a window. -/
theorem exists_grid (hb : 0 < b) (hT : 0 < T) (h : b/T ≤ z-x) :
    ∃ (K : ℕ) (ℓ : ℝ), 0 < K ∧ x + K*ℓ = z ∧ b/T ≤ ℓ ∧ ℓ ≤ 2*(b/T) := by
  have hu : 0 < b/T := by positivity
  have h1 : 1 ≤ (z-x)/(b/T) := (one_le_div hu).mpr h
  have hK : 0 < ⌊(z-x)/(b/T)⌋₊ := Nat.floor_pos.mpr h1
  have hK' : (1:ℝ) ≤ ⌊(z-x)/(b/T)⌋₊ := by exact_mod_cast hK
  have h2 := Nat.floor_le (zero_le_one.trans h1)
  have h3 := Nat.lt_floor_add_one ((z-x)/(b/T))
  rw [le_div_iff₀ hu] at h2
  rw [div_lt_iff₀ hu] at h3
  refine ⟨_, (z-x)/⌊(z-x)/(b/T)⌋₊, hK, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by linarith)]; ring
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **The envelope at one sample size.** -/
theorem envelope_at (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) (hb : 0 < b)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hlarge : 1 ≤ lo*b*T^2) (hx : 0 ≤ x) (hz : z ≤ 1)
    (hxz : b/T ≤ z-x) :
    ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
        (fun q => (T^2*(z-x)/b)^q * envCell lo hi Λ b q) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → c ≤ z → b/T ≤ c-a →
        ∀ m ∈ winCounts f n a c w, (m:ℝ) ≤ Y w := by
  have := hd.prob
  have hT0 : 0 < T := by linarith
  have hlo := h.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  set G := lawTime (densLaw f) with hG
  have hS := h.slope hf hd
  obtain ⟨K, ℓ, hK, hKz, hℓ1, hℓ2⟩ := exists_grid hb hT0 hxz
  have hu : 0 < b/T := by positivity
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hℓ0 : 0 < ℓ := hu.trans_le hℓ1
  set δ := b/(2*T) with hδ
  have hδ2 : 2*δ = b/T := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by positivity
  let y (j : ℕ) : ℝ := x + j*ℓ
  have hy0 : y 0 = x := by simp [y]
  have hyK : y K = z := hKz
  have hys (j : ℕ) : y (j+1) = y j + ℓ := by simp only [y]; push_cast; ring
  have hym : Monotone y := monotone_nat_of_le_succ fun j => by rw [hys]; linarith
  have hyI (j : ℕ) (hj : j ≤ K) : 0 ≤ y j ∧ y j ≤ 1 :=
    ⟨hx.trans (hy0 ▸ hym (Nat.zero_le j)), (hyK ▸ hym hj).trans hz⟩
  let S := √(2*b*hi)
  -- the up-crossings of one cell
  have hups (j : ℕ) (hj : j < K) : ∃ V : Batch → ℝ,
      Moments (poissonSample (densLaw f) n) V windowBound ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ v s k C E, HasEnergyOn v (G (y j)) (G (y (j+1))) E →
        UpSet G n C w v (G (y j)) s k → (∀ t ∈ s, t ∈ Ico (y j) (y (j+1))) →
          (s.card:ℝ) ≤ T*S*(V w + 30*E) := by
    have h1 := hyI j hj.le
    have h2 := hyI (j+1) hj
    have h3 : y j ≤ y (j+1) := hym (Nat.le_succ j)
    have h4 := h.mass hf h1.1 h3 h2.2
    have h5 : y (j+1) - y j = ℓ := by rw [hys]; ring
    rw [h5] at h4
    have h6 : 1 ≤ ((n:ℝ≥0):ℝ) * (densLaw f).real (Ico (y j) (y (j+1))) := by
      rw [densLaw_mass hd h1.1 h3 h2.2, NNReal.coe_natCast, hn]
      calc 1 ≤ lo*b*T^2 := hlarge
        _ = T^3*(lo*(b/T)) := by field_simp
        _ ≤ T^3*(lo*ℓ) := by gcongr
        _ ≤ _ := by gcongr; exact h4.1
    obtain ⟨V, hV, hw⟩ := poisson_window_cdf (densLaw f) n h6
    refine ⟨V, hV, ?_⟩
    filter_upwards [hw] with w hw v s k C E hE hU hs
    refine (hw v s k C E hE (by simpa using hU) hs).trans
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (hV.nonneg w) (by linarith [hE.nonneg])))
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      densLaw_mass hd h1.1 h3 h2.2, NNReal.coe_natCast, hn]
    calc _ ≤ T^3*(hi*(2*(b/T))) := by gcongr; exact h4.2.trans (by gcongr)
      _ = _ := by field_simp
  -- the noise in the neighbourhood of one cell
  have hnoise (j : ℕ) (hj : j < K) : ∃ U : Batch → ℝ,
      Moments (poissonSample (densLaw f) n) U (Tube.momentBound 2 (√(6*b*hi)+1)) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → y j - δ ≤ l →
        r ≤ y (j+1) + δ → |(cnt w l r : ℝ) - n * ∫ x in l..r, f x| ≤ T*(2*U w + 1) := by
    have h1 := hyI j hj.le
    have h2 := hyI (j+1) hj
    have h3 := hys j
    have hp0 : 0 ≤ max 0 (y j - δ) := le_max_left _ _
    have hq1 : min 1 (y (j+1) + δ) ≤ 1 := min_le_left _ _
    have hpq : max 0 (y j - δ) < min 1 (y (j+1) + δ) :=
      max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have h4 := h.mass hf hp0 hpq.le hq1
    have h5 : min 1 (y (j+1) + δ) - max 0 (y j - δ) ≤ 3*(b/T) := by
      have := le_max_right 0 (y j - δ)
      have := min_le_right 1 (y (j+1) + δ)
      linarith
    have h6 : 2*(T*∫ x in max 0 (y j - δ)..min 1 (y (j+1) + δ), f x) ≤ 6*b*hi := by
      calc _ ≤ 2*(T*(hi*(3*(b/T)))) := by gcongr; exact h4.2.trans (by gcongr)
        _ = _ := by field_simp; norm_num
    obtain ⟨U, hU, hw⟩ := exists_noise (densLaw f) (A := √(6*b*hi)+1) hT hn
      (hS.lt hp0 hpq hq1) (by
        rw [densLaw_time hd hp0 hpq.le hq1]
        linarith [Real.sqrt_le_sqrt h6])
    refine ⟨U, hU, ?_⟩
    filter_upwards [hw] with w hw l r hl hlr hr hl' hr'
    have := hw l r (max_le hl hl') hlr (le_min hr hr')
    rwa [densLaw_time hd hl hlr hr] at this
  choose! V hV hVw using hups
  choose! U hU hUw using hnoise
  let Z (j : ℕ) (w : Batch) : ℝ := S * V j w +
    (30*S/lo*(16/b) * U j w ^ 2 + 30*S/lo*cellConst Λ b)
  have hC0 : 0 ≤ cellConst Λ b := by unfold cellConst; positivity
  have hZ (j : ℕ) (hj : j < K) : Moments (poissonSample (densLaw f) n) (Z j)
      (envCell lo hi Λ b) :=
    ((hV j hj).const_mul (Real.sqrt_nonneg _)).add
      (((hU j hj).sq.const_mul (by positivity)).add (Moments.const (by positivity)))
  have hB (q : ℕ) : 0 ≤ envCell lo hi Λ b q :=
    (integral_nonneg fun w => pow_nonneg ((hZ 0 hK).nonneg w) q).trans ((hZ 0 hK).le q)
  have hB0 : 1 ≤ envCell lo hi Λ b 0 := by simpa using (hZ 0 hK).le 0
  refine ⟨fun w => T * ∑ j ∈ Finset.range K, Z j w,
    ((Moments.sum hB0 hZ).const_mul hT0.le).weaken fun q => ?_, ?_⟩
  · rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ q) (hB q)
    rw [le_div_iff₀ hb]
    have h1 : K*(b/T) ≤ z-x := by nlinarith
    calc T*K*b = T^2*(K*(b/T)) := by field_simp
      _ ≤ _ := by gcongr
  have hVw' := ae_ball_iff (to_countable (Iio K)) |>.mpr hVw
  have hUw' := ae_ball_iff (to_countable (Iio K)) |>.mpr hUw
  filter_upwards [hVw', hUw'] with w hV1 hU1 a c hxa hcz hac m hm
  have hac0 : a < c := by linarith
  obtain ⟨σ, P, hP, rfl⟩ := (mem_winCounts hf hn0 hac0).mp hm
  -- the cost of the minimizer
  obtain ⟨t1, t2, t3, t4, t5⟩ := snap_grid (K := K) (x := x) (a := a) (c := c) hδ0
    (hδ2.trans_le hℓ1) (hδ2.trans_le hac) hxa (hcz.trans_eq hKz.symm)
  have hcost : markCost f n w σ P ≤
      ∑ j ∈ Finset.range K, (cellConst Λ b + 16/b * U j w ^ 2) := by
    refine (hP.best _ (seqBins_partOn t1 t2 t3)).trans ?_
    rw [winCost, seqBins_sum t1 _ fun x => by simp [binCost]]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rcases (t1 (Nat.le_succ j)).eq_or_lt with h1 | h1
    · have : binCost f n w (snap a c δ (x + j*ℓ), snap a c δ (x + (j+1:ℕ)*ℓ)) = 0 := by
        simp only at h1
        rw [← h1]; simp [binCost]
      rw [this]; positivity
    · obtain ⟨h2, h3, h4⟩ := t5 j h1
      have h5 := t4 j
      have h6 := t4 (j+1)
      have h7 := hys j
      refine cell_cost h hf hb hT0 hn (by linarith [h5.1]) (by linarith [h6.2]) h2 ?_
        (hU1 j hj _ _ (by linarith [h5.1]) h1.le (by linarith [h6.2]) h3 h4)
      have : 3*b/T = 3*(b/T) := by ring
      simp only [y] at h7
      linarith
  -- the up-crossings
  have hca : 0 ≤ a := hx.trans hxa
  have hc1 : c ≤ 1 := hcz.trans hz
  obtain ⟨s, k, C, hs, hsI, -, hU2⟩ := exists_upSet hf hn0 hS
    (fun x y hx hxy hy => densLaw_time hd hx hxy hy) hP.part hP.right hca hc1
  classical
  let E (j : ℕ) : ℝ := 1/lo * (n * ∫ x in y j..y (j+1), markErr f n w σ P x ^ 2)
  have h1 : s ⊆ (Finset.range K).biUnion fun j => s.filter fun t => t ∈ Ico (y j) (y (j+1)) := by
    intro t ht
    have h2 := hsI t ht
    obtain ⟨j, hj, h3⟩ := exists_cell (t := y) (N := K) (y := t) (by rw [hy0]; linarith [h2.1])
      (by rw [hyK]; linarith [h2.2])
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨ht, h3⟩⟩
  have h2 : (s.card:ℝ) ≤ ∑ j ∈ Finset.range K, T*S*(V j w + 30*E j) := by
    refine (Nat.cast_le.mpr ((Finset.card_le_card h1).trans Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    exact hV1 j hj _ _ k C _ (timeCurve_energy hS (continuous_lawTime _).continuousOn
      (markErr_int hf) (markErr_sq_int hf hP.part) (hyI j hj.le).1 (hym (Nat.le_succ j))
      (hyI (j+1) hj).2) ((hU2 _).mono le_rfl (Finset.filter_subset _ _))
      fun t ht => (Finset.mem_filter.mp ht).2
  have h3 : ∑ j ∈ Finset.range K, E j ≤ 1/lo * markCost f n w σ P := by
    unfold E
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
      (markErr_sq_int hf hP.part).intervalIntegrable]
    exact markErr_cost hf hP.part (hym (Nat.zero_le K))
  have hTS : 0 ≤ T*S := mul_nonneg hT0.le (Real.sqrt_nonneg _)
  rw [← hs]
  calc (s.card:ℝ) ≤ _ := h2
    _ = T*S*∑ j ∈ Finset.range K, V j w + 30*(T*S)*∑ j ∈ Finset.range K, E j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ T*S*∑ j ∈ Finset.range K, V j w + 30*(T*S)*(1/lo *
        ∑ j ∈ Finset.range K, (cellConst Λ b + 16/b * U j w ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 1/lo)
      gcongr
      exact h3.trans this
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Z]; ring

/-! ### The statements for all large sample sizes -/

/-- A positive Lipschitz density has the bounds. -/
theorem exists_bounds (hf : Continuous f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hlip : ∃ Λ : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)) :
    ∃ lo hi Λ, Bounds f lo hi Λ := by
  obtain ⟨Λ, hΛ⟩ := hlip
  obtain ⟨u, hu, hu'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  obtain ⟨v, -, hv'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  exact ⟨f u, f v, Λ, hpos u hu, fun x hx => hu' hx, fun x hx => hv' hx, hΛ⟩

/-- **Lemma 6 (envelope).** Poisson model. For all windows [x,z) of length at least b n^{-1/3}
there is a variable Y with ‖Y‖_q ≤ C_q n^{2/3}(z-x). Almost surely Y bounds both extreme counts of
every problem on [a,c) inside [x,z), if c-a is at least b n^{-1/3}. -/
theorem envelope (hf : Continuous f) (hd : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hlip : ∃ Λ : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)) (hb : 0 < b) :
    ∃ M : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, ∀ x z, 0 ≤ x → z ≤ 1 → b*(n:ℝ)^(-(1/3):ℝ) ≤ z-x →
      ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
          (fun q => M q * ((n:ℝ)^(2/3:ℝ)*(z-x))^q) ∧
        ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → c ≤ z → b*(n:ℝ)^(-(1/3):ℝ) ≤ c-a →
          ∀ win, IsWin win → win f n a c w ≤ Y w := by
  obtain ⟨lo, hi, Λ, h⟩ := exists_bounds hf hpos hlip
  have hlo := h.lo_pos
  refine ⟨fun q => envCell lo hi Λ b q / b^q, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 1, h1.eventually_ge_atTop (1/(lo*b)),
    eventually_gt_atTop 0] with n hT1 hT2 hn0 x z hx hz hxz
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT0 : 0 < T := by linarith
  have e1 : (n:ℝ) = T^3 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ)^(2/3:ℝ) = T^2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e3 : b*(n:ℝ)^(-(1/3):ℝ) = b/T := by rw [Real.rpow_neg hn'.le, hT]; rfl
  rw [e3] at hxz ⊢
  have h2 : 1 ≤ lo*b*T^2 := by
    rw [div_le_iff₀ (by positivity)] at hT2
    have h3 : T ≤ T^2 := le_self_pow₀ hT1 two_ne_zero
    calc 1 ≤ T*(lo*b) := hT2
      _ ≤ T^2*(lo*b) := by gcongr
      _ = _ := by ring
  obtain ⟨Y, hY, hw⟩ := envelope_at h hf hd hb hT1 e1 h2 hx hz hxz
  refine ⟨Y, hY.weaken fun q => le_of_eq ?_, ?_⟩
  · rw [e2, div_pow]; ring
  filter_upwards [hw] with w hw a c ha hc hac win hwin
  have hac0 : a < c := sub_pos.mp (lt_of_lt_of_le (by positivity) hac)
  have h3 := win_mem hf hn0 hac0 w
  rcases hwin with rfl | rfl
  · exact hw a c ha hc hac _ h3.1
  · exact hw a c ha hc hac _ h3.2

/-- **Lemma 6 for a row of k blocks**, each of length at most B n^{-1/3}. The bound Y has
‖Y‖_q ≤ C_q k n^{1/3}. -/
theorem envelope_row (hf : Continuous f) (hd : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hlip : ∃ Λ : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)) (hb : 0 < b) (B : ℝ) :
    ∃ M : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (y : ℕ → ℝ), 0 ≤ y 0 → y k ≤ 1 →
      (∀ j < k, y (j+1) - y j ≤ B*(n:ℝ)^(-(1/3):ℝ)) → b*(n:ℝ)^(-(1/3):ℝ) ≤ y k - y 0 →
      ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
          (fun q => M q * (k*(n:ℝ)^(1/3:ℝ))^q) ∧
        ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, y 0 ≤ a → c ≤ y k →
          b*(n:ℝ)^(-(1/3):ℝ) ≤ c-a → ∀ win, IsWin win → win f n a c w ≤ Y w := by
  obtain ⟨M, hM⟩ := envelope hf hd hpos hlip hb
  have := hd.prob
  refine ⟨fun q => |M q| * |B|^q, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hM hn0 k y h0 h1 h2 h3
  obtain ⟨Y, hY, hw⟩ := hM _ _ h0 h1 h3
  refine ⟨Y, hY.weaken fun q => ?_, hw⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h4 : y k - y 0 ≤ k*(B*(n:ℝ)^(-(1/3):ℝ)) := by
    rw [← Finset.sum_range_sub y k]
    refine (Finset.sum_le_sum fun j hj => h2 j (Finset.mem_range.mp hj)).trans (by simp)
  have h5 : 0 ≤ y k - y 0 := le_trans (by positivity) h3
  have e1 : (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  have h6 : (n:ℝ)^(2/3:ℝ)*(y k - y 0) ≤ |B| * (k*(n:ℝ)^(1/3:ℝ)) := by
    calc (n:ℝ)^(2/3:ℝ)*(y k - y 0) ≤ (n:ℝ)^(2/3:ℝ)*(k*(|B| * (n:ℝ)^(-(1/3):ℝ))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
          gcongr
          exact le_abs_self B
      _ = |B| * (k*((n:ℝ)^(2/3:ℝ)*(n:ℝ)^(-(1/3):ℝ))) := by ring
      _ = _ := by rw [e1]
  calc M q * ((n:ℝ)^(2/3:ℝ)*(y k - y 0))^q ≤ |M q| * (|B| * (k*(n:ℝ)^(1/3:ℝ)))^q := by
        gcongr
        exact le_abs_self _
    _ = _ := by rw [mul_pow]; ring

end OracleCount.CLT
