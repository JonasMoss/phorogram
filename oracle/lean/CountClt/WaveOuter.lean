module

public import CountClt.OuterCuts
public import CountClt.Stops
public import CountClt.Wave
public import CountClt.Covariance
import Mathlib.Tactic

/-! # The mean count for the density with the wave

Steps 1 and 2 of the lower bound for the variance, section 7 of `oracle/notes/clt-lean.md`. The data
have the density f(1+h), where h is the wave on one window. The mean count on [0,1) is at most the
sum of the mean counts on both sides of the window, for data with density f, plus
(C L/R + G) n^{1/3} (`wave_outer`). The constant C does not depend on R. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {q : ℕ → ℝ} {L n i j : ℕ} {m κ b x : ℝ} {A : Set ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

theorem seg_memLp (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (r : ℝ≥0) : MemLp (seg win f n u v) 2 (poissonSample μ r) := by
  refine (size_memLp r).mono (seg_meas hw hf hn u v).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (seg_nonneg hw hf hn u v w), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact seg_le hw hf hn u v w

theorem seg_int (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (r : ℝ≥0) : Integrable (seg win f n u v) (poissonSample μ r) :=
  (seg_memLp hw hf hn u v μ r).integrable one_le_two

/-! ### The law with the wave -/

namespace HalfCells

/-- The integral from the start of the window to the end of a cell is zero. -/
theorem wave_cells (h : HalfCells f q L m) (hf : Continuous f) (hj : j ≤ L) :
    ∫ x in q 0..q (2*j), f x * wave q L κ x = 0 := by
  have hI (a b : ℝ) := (wave_int_mul hf q L κ).intervalIntegrable (a := a) (b := b)
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => q (2*j)) (n := j)
    fun j _ => hI (q (2*j)) (q (2*(j+1)))
  simp only [mul_zero] at this
  rw [← this]
  exact Finset.sum_eq_zero fun i hi =>
    h.wave_cell hf ((Finset.mem_range.mp hi).trans_le hj)

/-- The integral of the wave from 0 to x is between 0 and κm. -/
theorem wave_prim (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f) (hκ : 0 ≤ κ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hm : 0 ≤ m) :
    0 ≤ ∫ t in (0:ℝ)..x, f t * wave q L κ t ∧ ∫ t in (0:ℝ)..x, f t * wave q L κ t ≤ κ*m := by
  have hI (a b : ℝ) := (wave_int_mul hf q L κ).intervalIntegrable (a := a) (b := b)
  have hF (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hκm : 0 ≤ κ*m := mul_nonneg hκ hm
  rcases le_total x (q 0) with h1 | h1
  · rw [h.wave_side hx (.inl h1)]; exact ⟨le_rfl, hκm⟩
  have e0 : ∫ t in (0:ℝ)..x, f t * wave q L κ t = ∫ t in q 0..x, f t * wave q L κ t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (q 0)) (hI (q 0) x),
      h.wave_side h.left (.inl le_rfl), zero_add]
  rw [e0]
  rcases le_or_gt (q (2*L)) x with h2 | h2
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (q (2*L))) (hI _ _),
      h.wave_total hf, h.wave_side h2 (.inr le_rfl), add_zero]
    exact ⟨le_rfl, hκm⟩
  obtain ⟨i, hi, h3⟩ := exists_cell h1 h2
  have hqi := h.mem hi.le
  have p1 : 0 ≤ ∫ t in q i..x, f t := intervalIntegral.integral_nonneg h3.1 fun t ht =>
    hd.nonneg t ⟨hqi.1.trans ht.1, ht.2.trans hx1⟩
  have p2 : ∫ t in q i..x, f t ≤ m := by
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hF (q i) x) (hF x (q (i+1)))
    rw [h.mass i hi] at h4
    have : 0 ≤ ∫ t in x..q (i+1), f t := intervalIntegral.integral_nonneg h3.2.le fun t ht =>
      hd.nonneg t ⟨hx.trans ht.1, ht.2.trans (h.mem hi).2⟩
    linarith
  have p3 := mul_le_mul_of_nonneg_left p2 hκ
  have p4 := mul_nonneg hκ p1
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (q (2*j))) (hI _ _),
      h.wave_cells hf (by omega), h.wave_inner hi le_rfl h3.1 h3.2.le, pow_mul]
    norm_num
    exact ⟨p4, p3⟩
  · have hi' : 2*j < 2*L := by omega
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (q (2*j))) (hI _ _),
      h.wave_cells hf (by omega),
      ← intervalIntegral.integral_add_adjacent_intervals (hI _ (q (2*j+1))) (hI _ _),
      h.wave_inner hi' le_rfl (h.lt _ hi').le le_rfl, h.wave_inner hi le_rfl h3.1 h3.2.le,
      h.mass _ hi', pow_succ, pow_mul]
    norm_num
    constructor <;> linarith

theorem waveLaw_drift (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hm : 0 ≤ m) (hx : x ∈ Icc (0:ℝ) 1) :
    |(waveLaw (densLaw f) (wave q L κ)).real (Ico 0 x) - (densLaw f).real (Ico 0 x)| ≤ κ*m := by
  have := hd.prob
  have hκ' : |κ| ≤ 1 := by rwa [abs_of_nonneg hκ]
  have := h.waveLaw_prob hf hd hκ'
  have : NullSingletonClass (densLaw f) := densLaw_null
  have e (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] :
      ρ.real (Ico 0 x) = lawTime ρ x - lawTime ρ 0 := by
    rw [measureReal_congr Ico_ae_eq_Ioc, lawTime, cdf_eq_real, cdf_eq_real,
      ← Iic_union_Ioc_eq_Iic hx.1, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      add_sub_cancel_left]
  rw [e, h.waveLaw_time hf hd hκ' le_rfl hx.1 hx.2, densLaw_mass hd le_rfl hx.1 hx.2,
    add_sub_cancel_left]
  obtain ⟨h1, h2⟩ := h.wave_prim hf hd hκ hx.1 hx.2 hm
  rwa [abs_of_nonneg h1]

theorem waveLaw_same (h : HalfCells f q L m) (hA : Disjoint A (Ico (q 0) (q (2*L)))) :
    SameOn A (waveLaw (densLaw f) (wave q L κ)) (densLaw f) := by
  intro S hS hs
  rw [measureReal_def, measureReal_def, waveLaw, withDensity_apply _ hS,
    setLIntegral_congr_fun hS (g := fun _ => 1) fun x hx => ?_, setLIntegral_one]
  simp [h.wave_out (κ := κ) fun h' => disjoint_left.mp hA (hs hx) h']

end HalfCells

/-! ### The mean count -/

/-- **The mean count of [u,v) with the wave.** The window of the wave is [q 0, q (2L)). Outside the
window the data keep the density f. -/
theorem wave_outer_part (hr : Regular f) (hb : 0 < b) (hS : SideCuts f b) :
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∃ G : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ) (q : ℕ → ℝ) (m u v : ℝ),
      0 < L → HalfCells f q L m → 1/2 ≤ (n:ℝ)^(1/3:ℝ)*m → (n:ℝ)^(1/3:ℝ)*m ≤ 1 →
      0 ≤ u → v ≤ 1 → (u = q 0 ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(q 0 - u)) →
      (q (2*L) = v ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(v - q (2*L))) → ∀ win, IsWin win →
      ∫ w, seg win f n u v w ∂poissonSample
          (waveLaw (densLaw f) (wave q L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n ≤
        (∫ w, seg win f n u (q 0) w ∂poissonSample (densLaw f) n) +
          (∫ w, seg win f n (q (2*L)) v w ∂poissonSample (densLaw f) n) +
          (C*(L/R) + G)*(n:ℝ)^(1/3:ℝ) := by
  have hf := hr.cont
  have hd := hr.h1
  have := hd.prob
  obtain ⟨C, hC⟩ := wave_few hf hd hr.pos hr.lip (b := b/4) (by positivity)
  refine ⟨C, fun R hR => ?_⟩
  obtain ⟨M, hM⟩ := hC R hR
  obtain ⟨C₀, c, hC₀, hc, hS⟩ := hS ((R:ℝ)^16)
  obtain ⟨G, hG0, hG⟩ := level_sum (C := 2*C₀+1) (M := |M (2*1)| * (4*b)^(2*1)) hc 1
  refine ⟨G, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hM, hS, h1.eventually_ge_atTop ((R:ℝ)^16), eventually_gt_atTop 0]
    with n hM hS hT1 hn L q m u v hL hq hm1 hm2 hu hv hq0 hq1 win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e3 (B : ℝ) : B*(n:ℝ)^(-(1/3):ℝ) = B/(n:ℝ)^(1/3:ℝ) := by rw [Real.rpow_neg hn'.le]; rfl
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  simp only [e2, e3] at hM hS
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hm0 : 0 ≤ m := by
    by_contra h2
    have := mul_nonpos_of_nonneg_of_nonpos hT0.le (not_le.mp h2).le
    linarith
  set κ := (R:ℝ)^16/T
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := div_le_one_of_le₀ hT1 hT0.le
  have hκ' : |κ| ≤ 1 := by rwa [abs_of_nonneg hκ0]
  have hνp := hq.waveLaw_prob hf hd hκ'
  set ν := waveLaw (densLaw f) (wave q L κ) with hνd
  have hν : ν ≤ 2 • densLaw f := waveLaw_le _ fun x => (hq.wave_abs x).trans hκ'
  have hdrift : ∀ x ∈ Icc (0:ℝ) 1,
      |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * T^2 ≤ (R:ℝ)^16 := by
    intro x hx
    calc _ ≤ κ*m*T^2 := by gcongr; exact hq.waveLaw_drift hf hd hκ0 hκ1 hm0 hx
      _ = (R:ℝ)^16*(T*m) := by simp only [κ]; field_simp
      _ ≤ (R:ℝ)^16*1 := by gcongr
      _ = _ := mul_one _
  have hp := fun (k : ℕ) (y : ℕ → ℝ) hy hs => hS k y hy ν hν hdrift hs
  -- the rows
  have hqq : q 0 < q (2*L) := (hq.lt 0 (by omega)).trans_le (hq.mono (by omega) le_rfl)
  have q0 := hq.left
  have q1 := hq.right
  obtain ⟨NL, yL, l0, l1, hyL⟩ := exists_row (n := n) hb hn hu (hqq.le.trans q1) hq0
  obtain ⟨NR, yR, r0, r1, hyR⟩ := exists_row (n := n) hb hn (q0.trans hqq.le) hv hq1
  have sL : SameOn (Ico (yL 0) (yL NL)) ν (densLaw f) := by
    rw [l0, l1]; exact hq.waveLaw_same (Ico_disjoint_Ico_same)
  have sR : SameOn (Ico (yR 0) (yR NR)) ν (densLaw f) := by
    rw [r0, r1]; exact hq.waveLaw_same (Ico_disjoint_Ico_same).symm
  let F (k : ℕ) : Set Batch := if k = 0 then univ else
    {w | ∀ κ, ¬ LeftCut f n yL NL k w κ} ∪ {w | ∀ κ, ¬ RightCut f n yR NR k w κ}
  let N := max NL NR + 1
  have hFN : F N = ∅ := by
    have h2 : F N = {w | ∀ κ, ¬ LeftCut f n yL NL N w κ} ∪
      {w | ∀ κ, ¬ RightCut f n yR NR N w κ} := ite_eq_right (Nat.succ_ne_zero _)
    rw [h2]
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    rcases hω with hω | hω
    · exact hω _ (.inl ⟨by simp only [N]; omega, rfl⟩)
    · exact hω _ (.inl ⟨by simp only [N]; omega, rfl⟩)
  have hFp (k : ℕ) : (poissonSample ν n).real (F k) ≤ (2*C₀+1)*Real.exp (-(c*√k)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine measureReal_le_one.trans ?_
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      linarith
    · simp only [F, ite_eq_right hk.ne']
      refine (measureReal_union_le _ _).trans ?_
      have h2 := left_cut_likely hyL hb hC₀.le sL hp k
      have h3 := right_cut_likely hyR hb hC₀.le sR hp k
      linarith [Real.exp_pos (-(c*√k))]
  -- the envelopes
  obtain ⟨Yin, i1, i2, i3, i4⟩ := hM L q m hL hq hm1 hm2
  have mR (i j : ℕ) (hij : i ≤ j) (hj : j ≤ NR) := row_mono hyR hb hij hj
  have mL (i j : ℕ) (hij : i ≤ j) (hj : j ≤ NL) := row_mono hyL hb hij hj
  have out (k : ℕ) := i4 (yL (NL-k)) (yR (min k NR))
    (hu.trans (by rw [← l0]; exact mL _ _ (Nat.zero_le _) (by omega)))
    (by rw [← l1]; exact mL _ _ (by omega) le_rfl)
    (by rw [← r0]; exact mR _ _ (Nat.zero_le _) (min_le_right _ _))
    (le_trans (by rw [← r1]; exact mR _ _ (min_le_right _ _) le_rfl) hv)
  choose Yout o1 o2 using out
  let A (k i : ℕ) : ℝ := |M i| * (4*b)^i*(((k:ℝ)+1)*T)^i
  have hY (k : ℕ) : Moments (poissonSample ν n) (Yout k) (A k) := by
    refine (o1 k).weaken fun i => ?_
    have h2 := (row_length hyL (i := NL-k) (j := NL) (by omega) le_rfl).2
    have h3 := (row_length hyR (i := 0) (j := min k NR) (Nat.zero_le _) (min_le_right _ _)).2
    rw [l1] at h2
    rw [r0] at h3
    have h4 : (NL:ℝ) - (NL-k:ℕ) ≤ k := by
      have : NL ≤ (NL-k) + k := by omega
      have : (NL:ℝ) ≤ (NL-k:ℕ) + k := by exact_mod_cast this
      linarith
    have h5 : ((min k NR : ℕ):ℝ) ≤ k := by exact_mod_cast min_le_left _ _
    have p1 : 0 ≤ q 0 - yL (NL-k) := by
      rw [← l1]; exact sub_nonneg.mpr (mL _ _ (by omega) le_rfl)
    have p2 : 0 ≤ yR (min k NR) - q (2*L) := by
      rw [← r0]; exact sub_nonneg.mpr (mR _ _ (Nat.zero_le _) (min_le_right _ _))
    have h6 : T^2*((q 0 - yL (NL-k)) + (yR (min k NR) - q (2*L))) ≤ 4*b*(((k:ℝ)+1)*T) := by
      have h7 : T*(q 0 - yL (NL-k)) ≤ 2*b*k := h2.trans (by gcongr)
      have h8 : T*(yR (min k NR) - q (2*L)) ≤ 2*b*k := h3.trans (by
        push_cast at h5 ⊢; rw [sub_zero]; gcongr)
      calc _ = (T*(q 0 - yL (NL-k)) + T*(yR (min k NR) - q (2*L)))*T := by ring
        _ ≤ (2*b*k + 2*b*k)*T := by gcongr
        _ ≤ (4*b*(k+1))*T := by gcongr; nlinarith
        _ = _ := by ring
    calc _ ≤ |M i| * (T^2*((q 0 - yL (NL-k)) + (yR (min k NR) - q (2*L))))^i := by
          gcongr; exact le_abs_self _
      _ ≤ |M i| * (4*b*(((k:ℝ)+1)*T))^i := by gcongr
      _ = _ := by simp only [A]; rw [mul_pow]; ring
  -- the excess
  let Y := i1.aestronglyMeasurable.mk Yin
  have mY : Measurable Y := i1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have eY : Yin =ᵐ[poissonSample ν n] Y := i1.aestronglyMeasurable.ae_eq_mk
  let X (w : Batch) : ℝ := seg win f n u v w - seg win f n u (q 0) w - seg win f n (q (2*L)) v w
  let D (w : Batch) : ℝ := max (X w - Y w) 0
  have mD : Measurable D := ((((seg_meas hw hf hn _ _).sub (seg_meas hw hf hn _ _)).sub
    (seg_meas hw hf hn _ _)).sub mY).max measurable_const
  obtain ⟨d1, d2⟩ := levels mD one_ne_zero (fun k _ => hY k) hFN (fun k _ => hFp k) (h := 0)
    (fun k _ => by
      filter_upwards [o2 k, eY] with w hk hYw hF
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd (by simp [F]) hF
      simp only [F, ite_eq_right hk0.ne', mem_union, mem_ofPred_eq, not_or, not_forall,
        not_not] at hF
      obtain ⟨⟨x, hx⟩, z, hz⟩ := hF
      have s1 := outer_split hyL hyR hb (by rw [l0]; exact hu) (by rw [r1]; exact hv)
        (by rw [l1, r0]; exact hqq.le) hx hz hw hf hn
      obtain ⟨u1, u2, u3⟩ := hx.range hyL hb
      obtain ⟨v1, v2, v3⟩ := hz.range hyR hb
      rw [l0, l1, r0, r1] at s1
      rw [l1] at u2 u3
      rw [r0] at v1 v3
      have s2 := seg_nonneg hw hf hn x (q 0) w
      have s3 := seg_nonneg hw hf hn (q (2*L)) z w
      have s4 := hk x z u1 u2 (u3.imp_right fun h => by rwa [div_le_iff₀' hT0]) v1 v2
        (v3.imp_right fun h => by rwa [div_le_iff₀' hT0]) win hw
      rw [seg_pos (u2.trans_lt (hqq.trans_le v1))] at s1
      have s5 := (hY k).nonneg w
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ s5
      simp only [X]
      rw [← hYw]
      linarith)
    (fun k _ hk w hw => by
      obtain rfl : k = 0 := by omega
      exact absurd (by simp [F]) hw)
  have d3 := d2.trans (hG N T hT0.le)
  have iD : Integrable D (poissonSample ν n) := by
    refine d1.congr (ae_of_all _ fun w => ?_)
    simp only [pow_one]; exact abs_of_nonneg (le_max_right _ _)
  have d4 : ∫ w, D w ∂poissonSample ν n ≤ G*T := by
    rw [pow_one] at d3
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => ?_))) d3
    simp only [pow_one]; exact (abs_of_nonneg (le_max_right _ _)).symm
  have iY : Integrable Y (poissonSample ν n) := i1.congr eY
  have d5 : ∫ w, Y w ∂poissonSample ν n ≤ C*(L/R)*T := by rw [← integral_congr_ae eY]; exact i3
  have m1 : ∫ w, seg win f n u (q 0) w ∂poissonSample ν n =
      ∫ w, seg win f n u (q 0) w ∂poissonSample (densLaw f) n :=
    (hq.waveLaw_same Ico_disjoint_Ico_same).mean measurableSet_Ico n (seg_field hw hf hn _ _)
  have m2 : ∫ w, seg win f n (q (2*L)) v w ∂poissonSample ν n =
      ∫ w, seg win f n (q (2*L)) v w ∂poissonSample (densLaw f) n :=
    (hq.waveLaw_same Ico_disjoint_Ico_same.symm).mean measurableSet_Ico n
      (seg_field hw hf hn _ _)
  have iL := seg_int hw hf hn u (q 0) ν n
  have iR := seg_int hw hf hn (q (2*L)) v ν n
  have key : ∫ w, seg win f n u v w ∂poissonSample ν n ≤
      ∫ w, ((seg win f n u (q 0) w + seg win f n (q (2*L)) v w) + (Y w + D w))
        ∂poissonSample ν n := by
    refine integral_mono (seg_int hw hf hn u v ν n) ((iL.add iR).add (iY.add iD)) fun w => ?_
    have := le_max_left (X w - Y w) 0
    simp only [D, X] at this ⊢
    linarith
  rw [integral_add (f := fun w => seg win f n u (q 0) w + seg win f n (q (2*L)) v w)
    (g := fun w => Y w + D w) (iL.add iR) (iY.add iD), integral_add iL iR, integral_add iY iD,
    m1, m2] at key
  linarith

/-- **The mean count of [0,1) with the wave.** -/
theorem wave_outer (hr : Regular f) (hb : 0 < b) (hS : SideCuts f b) :
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∃ G : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ) (q : ℕ → ℝ) (m : ℝ),
      0 < L → HalfCells f q L m → 1/2 ≤ (n:ℝ)^(1/3:ℝ)*m → (n:ℝ)^(1/3:ℝ)*m ≤ 1 →
      (0 = q 0 ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(q 0 - 0)) →
      (q (2*L) = 1 ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(1 - q (2*L))) → ∀ win, IsWin win →
      ∫ w, seg win f n 0 1 w ∂poissonSample
          (waveLaw (densLaw f) (wave q L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n ≤
        (∫ w, seg win f n 0 (q 0) w ∂poissonSample (densLaw f) n) +
          (∫ w, seg win f n (q (2*L)) 1 w ∂poissonSample (densLaw f) n) +
          (C*(L/R) + G)*(n:ℝ)^(1/3:ℝ) := by
  obtain ⟨C, hC⟩ := wave_outer_part hr hb hS
  refine ⟨C, fun R hR => ?_⟩
  obtain ⟨G, hG⟩ := hC R hR
  refine ⟨G, ?_⟩
  filter_upwards [hG] with n hG L q m hL hq hm1 hm2 hq0 hq1 win hw
  exact hG L q m 0 1 hL hq hm1 hm2 le_rfl le_rfl hq0 hq1 win hw

end OracleCount.CLT
