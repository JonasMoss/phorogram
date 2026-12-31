import CountCurve.CurveEnds
import CountCurve.Row
import Penalised.ClockDrift

/-! # The sum over the blocks tends to the curve -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {c p q : ℝ} {w : ℕ → ℝ} {J : ℕ}

/-- The number of blocks of J units, with a strip of between J and 2J units left over. -/
def blocks (w : ℝ) (J : ℕ) : ℕ := ⌊1/(w*J)⌋₊ - 1

def node (w : ℝ) (J i : ℕ) : ℝ := i*(w*J)

theorem node_succ (w : ℝ) (J i : ℕ) : node w J (i+1) = node w J i + w*J := by
  unfold node; push_cast; ring

theorem strip_len {w : ℝ} (hw : 0 < w) (hJ : 0 < J) (h : w*J ≤ 1) :
    w*J ≤ 1 - node w J (blocks w J) ∧ 1 - node w J (blocks w J) < 2*(w*J) := by
  have hd : 0 < w*J := by positivity
  have h1 : 1 ≤ ⌊1/(w*J)⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hd]; linarith)
  have h2 := Nat.floor_le (show 0 ≤ 1/(w*J) by positivity)
  have h3 := Nat.lt_floor_add_one (1/(w*J))
  rw [le_div_iff₀ hd] at h2
  rw [div_lt_iff₀ hd] at h3
  unfold node blocks
  rw [Nat.cast_sub h1, Nat.cast_one]
  constructor <;> nlinarith

theorem node_le {w : ℝ} (hw : 0 < w) {i j : ℕ} (h : i ≤ j) : node w J i ≤ node w J j := by
  unfold node; gcongr

/-- The nearest point of [0,1]. -/
def clip01 (y : ℝ) : ℝ := max 0 (min y 1)

/-- The derivative, extended to the line. -/
def der (f : ℝ → ℝ) (y : ℝ) : ℝ := derivWithin f (Icc 0 1) (clip01 y)

/-- The scaled slope. -/
def sl (f : ℝ → ℝ) (c y : ℝ) : ℝ := √(c^3/ext f y) * der f y

theorem clip_cont : Continuous clip01 := by unfold clip01; fun_prop

theorem ext_cont (h : FactorFour.Density f) : Continuous (ext f) :=
  h.smooth.continuousOn.comp_continuous clip_cont clip_mem

theorem ext_pos (h : FactorFour.Density f) (y : ℝ) : 0 < ext f y := h.pos _ (clip_mem y)

theorem der_cont (h : FactorFour.Density f) : Continuous (der f) :=
  (h.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
    clip_cont clip_mem

theorem clip_eq {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : clip01 y = y := by
  rw [clip01, min_eq_left hy.2, max_eq_right hy.1]

theorem clip_clip (y : ℝ) : clip01 (clip01 y) = clip01 y := clip_eq (clip_mem y)

theorem exists_profile (h : FactorFour.Density f) (c : ℝ) :
    ∃ m M Θ, Profile (sl f c) (ext f) m M Θ := by
  have h1 := ext_cont h
  have h2 : Continuous (sl f c) := ((continuous_const.div h1 fun y => (ext_pos h y).ne').sqrt).mul
    (der_cont h)
  have hper : ∀ y, ext f y = ext f (clip01 y) := fun y => (ext_eq (clip_mem y)).symm
  have hper' : ∀ y, sl f c y = sl f c (clip01 y) := fun y => by
    simp only [sl, der, clip_clip, ← hper]
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (h1.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (h1.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h2.continuousOn (s := Icc (0:ℝ) 1))
  exact ⟨ext f a, ext f b, B, h2, h1, ext_pos h a, fun y => (hper y) ▸ hmin (clip_mem y),
    fun y => (hper y) ▸ hmax (clip_mem y), fun y => (hper' y) ▸ hB _ (clip_mem y)⟩

/-- The slope of a block is the scaled derivative at one of its points. -/
theorem blockSlope_eq (h : FactorFour.Density f) (n : ℕ) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w)
    (hJ : 0 < J) (hr : x+w*J ≤ 1) : ∃ ξ ∈ Icc x (x+w*J),
      blockSlope f n x w J = √(n*w^3/ext f x) * der f ξ := by
  have hd : 0 < w*J := by positivity
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith⟩
  have hdf : DifferentiableOn ℝ f (Icc 0 1) := h.smooth.differentiableOn (by norm_num)
  have hI : Icc x (x+w*J) ⊆ Icc 0 1 := Icc_subset_Icc hx hr
  obtain ⟨y, hy, hyd⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Icc 0 1))
    (show x < x+w*J by linarith) (hdf.continuousOn.mono hI) fun y hy =>
      ((hdf y (hI (Ioo_subset_Icc_self hy))).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds (hx.trans_lt hy.1) (hy.2.trans_le hr))
  refine ⟨y, Ioo_subset_Icc_self hy, ?_⟩
  have hac := h.h1.ac.mono (show uIcc x (x+w*J) ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]; exact hI)
  rw [blockSlope, cellAverage, hac.integral_deriv_eq_sub, ← hyd, ext_eq hx1, der]
  rw [clip_eq (hI (Ioo_subset_Icc_self hy))]

theorem cube_limit (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => n*(w n)^3) atTop (𝓝 (c^3)) := by
  refine (hw.pow 3).congr' (Eventually.of_forall fun n => ?_)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem width_zero (hc : 0 < c) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto w atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [width_window hc (half_pos hδ) hw] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.1]
  exact hn.2.2.1.trans_lt (half_lt_self hδ)

/-- The mean of the sum of the least block costs. -/
def blockSum (f : ℝ → ℝ) (n : ℕ) (w p q : ℝ) (J : ℕ) : ℝ :=
  w * ∑ i : Fin (blocks w J), f (node w J i) *
    mean (blockSlope f n (node w J i) w J) (p / f (node w J i)) q J

theorem riemann_sum (h : FactorFour.Density f) (hc : 0 < c) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {G : ℝ × ℝ → ℝ}
    (hG : Continuous G) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |w n * ∑ i : Fin (blocks (w n) J), f (node (w n) J i) *
        (J * G (blockSlope f n (node (w n) J i) (w n) J, p / f (node (w n) J i))) -
      ∫ y in (0:ℝ)..1, ext f y * G (sl f c y, p / ext f y)| ≤ ε := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have hM : 0 < M := (P.F_pos 0).trans_le (P.high 0)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((der_cont h).continuousOn (s := Icc (0:ℝ) 1))
  let Φ : ℝ × ℝ × ℝ → ℝ := fun x =>
    x.2.1 * (G (√(x.1/x.2.1) * x.2.2, p/x.2.1))
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 (c^3+1) ×ˢ Icc m M ×ˢ Icc (-D) D
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hΦ : ContinuousOn Φ K := by
    have g1 : ContinuousOn (fun x : ℝ × ℝ × ℝ => x.1/x.2.1) K :=
      continuousOn_fst.div (continuous_fst.comp continuous_snd).continuousOn
        fun x hx => (P.pos.trans_le hx.2.1.1).ne'
    have g2 : ContinuousOn (fun x : ℝ × ℝ × ℝ => p/x.2.1) K :=
      continuousOn_const.div (continuous_fst.comp continuous_snd).continuousOn
        fun x hx => (P.pos.trans_le hx.2.1.1).ne'
    have g3 : ContinuousOn (fun x : ℝ × ℝ × ℝ => (√(x.1/x.2.1) * x.2.2, p/x.2.1)) K :=
      (g1.sqrt.mul (continuous_snd.comp continuous_snd).continuousOn).prodMk g2
    have g4 := hG.comp_continuousOn g3
    exact (continuous_fst.comp continuous_snd).continuousOn.mul g4
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ) (ε/2) (half_pos hε)
  obtain ⟨r1, hr1, hu1⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (ext_cont h).continuousOn) r hr
  obtain ⟨r2, hr2, hu2⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (der_cont h).continuousOn) r hr
  let ψ := fun y => ext f y * G (sl f c y, p / ext f y)
  have hψ : Continuous ψ := P.height_cont.mul (hG.comp (P.slope_cont.prodMk
    (continuous_const.div P.height_cont fun y => (P.F_pos y).ne')))
  obtain ⟨C, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn (s := Icc (0:ℝ) 1))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hCb 0 ⟨le_rfl, zero_le_one⟩)
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hlen : Tendsto (fun n => w n*J) atTop (𝓝 0) := by
    simpa using (width_zero hc hw).mul_const (J:ℝ)
  have hu3 := Metric.tendsto_nhds.mp (cube_limit hw) (min r 1) (by positivity)
  filter_upwards [width_window hc zero_lt_one hw, hu3, hlen.eventually (gt_mem_nhds
    (show 0 < min (min r1 r2) (min 1 (ε/(4*(C+1)))) by positivity))] with n hn hcub hsmall
  have hwn := hn.2.1
  have hd : 0 < w n*J := by positivity
  obtain ⟨s12, s3⟩ := lt_min_iff.mp hsmall
  obtain ⟨s1, s2⟩ := lt_min_iff.mp s12
  obtain ⟨s3, s4⟩ := lt_min_iff.mp s3
  obtain ⟨u1, u2⟩ := lt_min_iff.mp hcub
  obtain ⟨t1, t2⟩ := strip_len hwn hJ s3.le
  set g := blocks (w n) J
  let v : ℕ → ℝ := fun i => f (node (w n) J i) *
    (J * G (blockSlope f n (node (w n) J i) (w n) J, p / f (node (w n) J i)))
  have hv : ∀ i < g, |w n * v i - ∫ y in node (w n) J i..node (w n) J (i+1), ψ y| ≤
      ε/2*(w n*J) := by
    intro i hi
    have x0 : 0 ≤ node (w n) J i := by unfold node; positivity
    have x1 : node (w n) J i + w n*J ≤ 1 := by
      rw [← node_succ]
      have := node_le (J := J) hwn (Nat.succ_le_of_lt hi)
      linarith
    set x := node (w n) J i
    have xm : x ∈ Icc (0:ℝ) 1 := ⟨x0, by linarith⟩
    obtain ⟨ξ, hξ, hs⟩ := blockSlope_eq h n x0 hwn hJ x1
    have ξm : ξ ∈ Icc (0:ℝ) 1 := ⟨x0.trans hξ.1, hξ.2.trans x1⟩
    let a : ℝ × ℝ × ℝ := (n*(w n)^3, ext f x, der f ξ)
    have ha : a ∈ K := by
      rw [Real.dist_eq] at u2
      refine ⟨⟨by positivity, by linarith [(abs_lt.mp u2).2]⟩, ⟨P.low x, P.high x⟩, ?_⟩
      exact abs_le.mp (hD ξ ξm)
    have e1 : w n * v i = (w n*J) * Φ a := by
      simp only [v, Φ, a, x, hs, ext_eq xm]
      field_simp
    have e2 : ∀ y ∈ Icc x (x+w n*J), |Φ a - ψ y| ≤ ε/2 := by
      intro y hy
      have ym : y ∈ Icc (0:ℝ) 1 := ⟨x0.trans hy.1, hy.2.trans x1⟩
      let b : ℝ × ℝ × ℝ := (c^3, ext f y, der f y)
      have hb : b ∈ K := ⟨⟨by positivity, by simp only [b]; linarith⟩, ⟨P.low y, P.high y⟩,
        abs_le.mp (hD y ym)⟩
      have hab : dist a b < r := by
        refine max_lt u1 (max_lt ?_ ?_)
        · exact hu1 x xm y ym (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
        · exact hu2 ξ ξm y ym (by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hξ.1, hξ.2])
      exact (hu a ha b hb hab).le
    rw [node_succ, e1]
    have e3 : (w n*J) * Φ a = ∫ _ in x..x+w n*J, Φ a := by simp
    rw [e3, ← intervalIntegral.integral_sub intervalIntegrable_const (hψ.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) fun y hy => ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hy
      exact e2 y (Ioc_subset_Icc_self hy)
    · rw [add_sub_cancel_left, abs_of_pos hd]
  have hs1 : ∑ i ∈ Finset.range g, ∫ y in node (w n) J i..node (w n) J (i+1), ψ y =
      ∫ y in (0:ℝ)..node (w n) J g, ψ y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hψ.intervalIntegrable _ _]
    simp [node]
  have hs2 : ∫ y in (0:ℝ)..1, ψ y = (∫ y in (0:ℝ)..node (w n) J g, ψ y) +
      ∫ y in node (w n) J g..1, ψ y :=
    (intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable _ _)
      (hψ.intervalIntegrable _ _)).symm
  have hs3 : |∫ y in node (w n) J g..1, ψ y| ≤ ε/2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun y hy => hCb y ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hy
      exact ⟨le_trans (by unfold node; positivity) hy.1.le, hy.2⟩
    rw [abs_of_nonneg (by linarith)]
    rw [lt_div_iff₀ (by positivity)] at s4
    nlinarith
  have hs4 : w n * ∑ i : Fin g, f (node (w n) J i) *
      (J * G (blockSlope f n (node (w n) J i) (w n) J, p / f (node (w n) J i))) =
      ∑ i ∈ Finset.range g, w n * v i := by
    rw [Finset.mul_sum, Finset.sum_range]
  rw [hs4]
  change |_ - ∫ y in (0:ℝ)..1, ψ y| ≤ ε
  rw [hs2, ← hs1, ← sub_sub, ← Finset.sum_sub_distrib]
  have hs5 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
    hv i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs5
  have hs6 : (g:ℝ)*(ε/2*(w n*J)) ≤ ε/2 := by
    have : (g:ℝ)*(w n*J) ≤ 1 := by unfold node at t1; linarith
    nlinarith
  exact (abs_sub _ _).trans (by linarith)

theorem riemann (h : FactorFour.Density f) (hc : 0 < c) (hq : |q| ≤ 1/2) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |blockSum f n (w n) p q J - curveAt (sl f c) (ext f) p q J| ≤ ε := by
  have hJ' : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  filter_upwards [riemann_sum h hc hJ hw (G := fun x => mean x.1 x.2 q J / J)
    ((mean_cont hq J).div_const _) p hε] with n hn
  have e : blockSum f n (w n) p q J = w n * ∑ i : Fin (blocks (w n) J), f (node (w n) J i) *
      (J * (mean (blockSlope f n (node (w n) J i) (w n) J) (p / f (node (w n) J i)) q J / J)) := by
    unfold blockSum
    congr 1
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e]; exact hn

/-- The blocks have slopes and heights in fixed bounds, whatever their length. -/
theorem slopes_bounded (h : FactorFour.Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) : ∃ m M Θ : ℝ, 0 < m ∧ 0 < M ∧
    0 ≤ Θ ∧ ∀ᶠ n in atTop, ∀ (J : ℕ) (x : ℝ), 0 < J → 0 ≤ x → x + w n*J ≤ 1 →
      m ≤ f x ∧ f x ≤ M ∧ |blockSlope f n x (w n) J| ≤ Θ := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((der_cont h).continuousOn (s := Icc (0:ℝ) 1))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨m, M, √((c^3+1)/m)*D, P.pos, (P.F_pos 0).trans_le (P.high 0), by positivity, ?_⟩
  filter_upwards [width_window hc zero_lt_one hw, (cube_limit hw).eventually
    (gt_mem_nhds (show c^3 < c^3+1 by linarith))] with n hn hcub J x hJ hx hr
  have hwn := hn.2.1
  have hd : 0 < w n*J := by positivity
  have xm : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith⟩
  have l1 := P.low x
  have l2 := P.high x
  obtain ⟨ξ, hξ, hs⟩ := blockSlope_eq h n hx hwn hJ hr
  rw [ext_eq xm] at l1 l2
  refine ⟨l1, l2, ?_⟩
  rw [hs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ext_eq xm]
  have := P.pos
  gcongr
  exact hD ξ ⟨hx.trans hξ.1, hξ.2.trans hr⟩

end OracleCount.CountCurve
