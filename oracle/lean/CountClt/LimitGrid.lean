module

public import CountClt.LimitUniform
public import CountClt.LimitUnits
public import CountClt.Normal
import Mathlib.Tactic

/-! # The variance of the sum over a grid

Section 10.5 of `oracle/notes/clt-lean.md`, with windows of equal probability. The variance of the
sum over the windows is the sum of the variances (`HalfGrid.varP_eq`), and the same for the
covariance with the sample size. If a statistic of a window with L units is close to v L units of
mass, the sum over the grid is close to v n (`grid_limit`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {lo hi Λ q ε : ℝ} {k n : ℕ} {p : ℕ → ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Sums over the windows -/

theorem HalfGrid.own (r : HalfGrid f q k p) (hf : Continuous f) (hn : 0 < n) (hw : IsWin win)
    (a : Fin (2*k)) :
    Measurable[countField (HalfGrid.region p (2*k) a)] (HalfGrid.centred win f n p (2*k) a) :=
  ((hw.measurable hf hn (r.lt a.2)).sub_const _).mono (countField_mono subset_union_left) le_rfl

/-- The variance of the sum over the windows. -/
theorem HalfGrid.varP_eq (r : HalfGrid f q k p) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (hw : IsWin win) :
    varP (densLaw f) n (HalfGrid.centred win f n p (2*k)) =
      (∑ j ∈ Finset.range (2*k), Var[win f n (p j) (p (j+1)); poissonSample (densLaw f) n])/n := by
  have hi : iIndepFun (HalfGrid.centred win f n p (2*k)) (poissonSample (densLaw f) n) :=
    (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le (field_iIndep _ _ r.region_disj)
      fun a => (r.own hf hn hw a).comap_le)
  have m (a : Fin (2*k)) := four_two (hw.four (μ := densLaw f) hf hn (r.lt a.2))
  have e : total (HalfGrid.centred win f n p (2*k)) =
      ∑ a, HalfGrid.centred win f n p (2*k) a := by
    funext w; rw [total, Finset.sum_apply]
  have m' (a : Fin (2*k)) : MemLp (HalfGrid.centred win f n p (2*k) a) 2
      (poissonSample (densLaw f) n) := (m a).sub (memLp_const _)
  rw [varP, e, IndepFun.variance_sum (fun a _ => m' a)
    fun a _ b _ hab => hi.indepFun hab,
    ← Fin.sum_univ_eq_sum_range fun j => Var[win f n (p j) (p (j+1)); poissonSample (densLaw f) n]]
  congr 1
  exact Finset.sum_congr rfl fun a _ => variance_sub_const (m a).aestronglyMeasurable _

/-- The covariance of the sum over the windows with the sample size. -/
theorem HalfGrid.covP_eq (r : HalfGrid f q k p) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (hw : IsWin win) :
    covP (densLaw f) n (HalfGrid.centred win f n p (2*k)) =
      (∑ j ∈ Finset.range (2*k),
        cov[win f n (p j) (p (j+1)), fun w => (w.1:ℝ); poissonSample (densLaw f) n])/n := by
  have m (a : Fin (2*k)) := four_two (hw.four (μ := densLaw f) hf hn (r.lt a.2))
  have mN := four_two (size_facts (μ := densLaw f) (n := n)).1
  have e : total (HalfGrid.centred win f n p (2*k)) =
      ∑ a, HalfGrid.centred win f n p (2*k) a := by
    funext w; rw [total, Finset.sum_apply]
  have m' (a : Fin (2*k)) : MemLp (HalfGrid.centred win f n p (2*k) a) 2
      (poissonSample (densLaw f) n) := (m a).sub (memLp_const _)
  rw [covP, e, covariance_sum_left m' mN,
    ← Fin.sum_univ_eq_sum_range fun j =>
      cov[win f n (p j) (p (j+1)), fun w => (w.1:ℝ); poissonSample (densLaw f) n]]
  congr 1
  exact Finset.sum_congr rfl fun a _ =>
    covariance_sub_const_left ((m a).integrable one_le_two) _

/-! ### Lengths of the windows -/

/-- The probability of a window by the rectangle at its left end. -/
theorem HalfGrid.rect (r : HalfGrid f q k p) (hb : Bounds f lo hi Λ) (hf : Continuous f) {j : ℕ}
    (hj : j < 2*k) :
    |f (p j)*(p (j+1) - p j) - 1/(2*k:ℝ)| ≤ Λ*(p (j+1) - p j)*(p (j+1) - p j) := by
  have h0 := r.lt hj
  have e : f (p j)*(p (j+1) - p j) - 1/(2*k:ℝ) = ∫ x in p j..p (j+1), (f (p j) - f x) := by
    rw [intervalIntegral.integral_sub (by simp) (hf.intervalIntegrable _ _), r.step j hj,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p j) (b := p (j+1))
    (f := fun x => f (p j) - f x) (C := Λ*(p (j+1) - p j)) fun x hx => by
      rw [uIoc_of_le h0.le] at hx
      have h2 := hb.lip (p j) x (r.mem hj.le).1 hx.1.le (hx.2.trans (r.mem hj).2)
      have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (sub_pos.mpr hx.1)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hΛ)
  rw [abs_of_pos (sub_pos.mpr h0), Real.norm_eq_abs] at h1
  rwa [e]

/-- The sum of the rectangles is close to 1. -/
theorem HalfGrid.rect_sum (r : HalfGrid f q k p) (hb : Bounds f lo hi Λ) (hf : Continuous f)
    (hk : 0 < k) : |∑ j ∈ Finset.range (2*k), f (p j)*(p (j+1) - p j) - 1| ≤ Λ/(lo*(2*k)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlo := hb.lo_pos
  have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hb.lip 0 1 le_rfl zero_le_one le_rfl)
  have e1 : ∑ j ∈ Finset.range (2*k), (1/(2*k:ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  have e2 : ∑ j ∈ Finset.range (2*k), (p (j+1) - p j) = 1 := by
    rw [Finset.sum_range_sub, r.one, r.zero, sub_zero]
  have hgap (j) (hj : j < 2*k) : p (j+1) - p j ≤ 1/(lo*(2*k)) := by
    have := (r.gap hb hf hj).1
    rw [le_div_iff₀ (by positivity)] at this ⊢; linarith
  calc |∑ j ∈ Finset.range (2*k), f (p j)*(p (j+1) - p j) - 1|
      = |∑ j ∈ Finset.range (2*k), (f (p j)*(p (j+1) - p j) - 1/(2*k:ℝ))| := by
        rw [Finset.sum_sub_distrib, e1]
    _ ≤ ∑ j ∈ Finset.range (2*k), Λ*(1/(lo*(2*k)))*(p (j+1) - p j) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj := Finset.mem_range.mp hj
        have := sub_pos.mpr (r.lt hj)
        refine (r.rect hb hf hj).trans ?_
        gcongr
        exact hgap j hj
    _ = _ := by rw [← Finset.mul_sum, e2]; ring

/-- The length of a window in local units, from the unit of probability. -/
theorem HalfGrid.unit_len (r : HalfGrid f q k p) (hb : Bounds f lo hi Λ) (hf : Continuous f)
    (hk : 0 < k) {j : ℕ} (hj : j < 2*k) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    |(p (j+1) - p j)/ℓ*((2*k)*(f (p j)*ℓ)) - 1| ≤ Λ/(lo^2*(2*k)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlo := hb.lo_pos
  have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hb.lip 0 1 le_rfl zero_le_one le_rfl)
  have h0 := sub_pos.mpr (r.lt hj)
  have h1 := r.rect hb hf hj
  have h2 : p (j+1) - p j ≤ 1/(lo*(2*k)) := by
    have := (r.gap hb hf hj).1
    rw [le_div_iff₀ (by positivity)] at this ⊢; linarith
  set d := p (j+1) - p j
  have e : d/ℓ*((2*k)*(f (p j)*ℓ)) - 1 = (2*k)*(f (p j)*d - 1/(2*k:ℝ)) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*k)]
  calc (2*k)*|f (p j)*d - 1/(2*k:ℝ)| ≤ (2*k)*(Λ*(1/(lo*(2*k)))*(1/(lo*(2*k)))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by field_simp

/-! ### The limit of a sum over the grid -/

/-- One window: the statistic is about v units of mass for each unit of length. -/
theorem window_part {F G N x L v ϑ ε : ℝ} (hN : 0 < N) (hϑ : 0 ≤ ϑ)
    (h1 : |x - L| ≤ ε) (h2 : |F/N - G| ≤ ε) (h3 : |G - v*L| ≤ ϑ*L) :
    |F - v*(N*x)| ≤ ϑ*(N*x) + ε*(1+ϑ+|v|)*N := by
  have h4 : |F/N - v*x| ≤ ϑ*x + ε*(1+ϑ+|v|) := by
    have e : F/N - v*x = (F/N - G) + (G - v*L) + v*(L - x) := by ring
    have h5 : |v*(L-x)| ≤ |v| * ε := by
      rw [abs_mul, abs_sub_comm L]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h6 : ϑ*L ≤ ϑ*(x+ε) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h1).1]) hϑ
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) h5).trans
      ?_)
    linarith
  have e : F - v*(N*x) = N*(F/N - v*x) := by field_simp
  rw [e, abs_mul, abs_of_pos hN]
  calc N*|F/N - v*x| ≤ N*(ϑ*x + ε*(1+ϑ+|v|)) := by gcongr
    _ = _ := by ring

/-- **The sum over a grid.** Φ is a statistic of a window. For windows with L units, A ≤ L ≤ B, it
is about v L units of mass, up to ϑ L. Then the sum over the grid is about v n, up to ϑ n. -/
theorem grid_limit (h : Smooth f g) {Φ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ} {A B : ℝ} {α β : ℕ → ℝ}
    (hA : 0 < A) (hα : Tendsto α atTop (𝓝 A)) (hβ : Tendsto β atTop (𝓝 B))
    (hG : ∀ L, A ≤ L → L ≤ B → ∀ u v, WinSeq f g L u v →
      Tendsto (fun n => Φ n (u n) (v n)/unitMass f g n (u n)) atTop (𝓝 (G L)))
    {v ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hv : ∀ L, A ≤ L → L ≤ B → |G L - v*L| ≤ ϑ*L)
    {k : ℕ → ℕ} {p : ℕ → ℕ → ℝ} (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n))
    (hk : Tendsto (fun n => (k n:ℝ)) atTop atTop)
    (hx : ∀ᶠ n in atTop, ∀ j < 2*k n, α n ≤ (p n (j+1) - p n j)/unitLen f g n (p n j) ∧
      (p n (j+1) - p n j)/unitLen f g n (p n j) ≤ β n) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(∑ j ∈ Finset.range (2*k n), Φ n (p n j) (p n (j+1)))/n - v| ≤ ϑ + ε := by
  obtain ⟨lo, hi, Λ, hb⟩ := h.sloped.bounds h.cont
  have hlo := hb.lo_pos
  have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hb.lip 0 1 le_rfl zero_le_one le_rfl)
  obtain ⟨c, C, hc, hC, hu⟩ := h.unit_bounds
  -- the errors
  obtain ⟨e₁, he₁, h1⟩ : ∃ e₁ : ℝ, 0 < e₁ ∧ e₁*(1+ϑ+|v|) ≤ ε/2*(A/2) := by
    refine ⟨ε/2*(A/2)/(1+ϑ+|v|), by positivity, le_of_eq ?_⟩
    field_simp
  have hd : Tendsto (fun n => (ϑ + ε/2 + |v|)*(Λ/(lo*(2*k n)))) atTop (𝓝 0) := by
    have := ((hk.const_mul_atTop (show 0 < lo*2 by positivity)).const_div_atTop Λ).const_mul
      (ϑ + ε/2 + |v|)
    simpa only [mul_zero, mul_assoc] using this
  have hU := uniform_win (f := f) (g := g) (G := G)
    (Φ := fun n u v => Φ n u v/unitMass f g n u)
    ((eventually_gt_atTop 0).mono fun n hn x hx => h.unitLen_pos hn hx)
    (fun e he => by
      filter_upwards [scale_tendsto.eventually_ge_atTop (C/e), eventually_gt_atTop 0]
        with n hn hn0 x hx
      have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
      refine (hu n hn0 x hx).1.2.trans ?_
      rw [div_le_iff₀ hT]
      rwa [div_le_iff₀ he, mul_comm] at hn) hA hα hβ hG he₁
  filter_upwards [hU, hp, hx, hk.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hd.eventually_le_const (show 0 < ε/2 by positivity),
    hα.eventually_const_le (show A/2 < A by linarith)] with n hU r hx hk0 hn hd hαn
  have hk0 : 0 < k n := by exact_mod_cast hk0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set s := ∑ j ∈ Finset.range (2*k n), f (p n j)*(p n (j+1) - p n j)
  have hs : |s - 1| ≤ Λ/(lo*(2*k n)) := r.rect_sum hb h.cont hk0
  -- one window
  have key (j) (hj : j ∈ Finset.range (2*k n)) :
      |Φ n (p n j) (p n (j+1)) - v*(n*(f (p n j)*(p n (j+1) - p n j)))| ≤
        (ϑ + ε/2)*(n*(f (p n j)*(p n (j+1) - p n j))) := by
    have hj := Finset.mem_range.mp hj
    have hm := r.mem hj.le
    obtain ⟨a1, a2⟩ := hx j hj
    obtain ⟨L, hAL, hLB, b1, b2⟩ := hU _ _ hm.1 (r.lt hj) (r.mem hj).2 a1 a2
    have hℓ := h.unitLen_pos hn hm
    have hN := h.unitMass_pos hn hm
    have h2 := window_part hN hϑ b1 b2 (hv L hAL hLB)
    have e : unitMass f g n (p n j)*((p n (j+1) - p n j)/unitLen f g n (p n j)) =
        n*(f (p n j)*(p n (j+1) - p n j)) := by
      rw [unitMass]; field_simp
    rw [e] at h2
    refine h2.trans ?_
    have h3 : e₁*(1+ϑ+|v|)*unitMass f g n (p n j) ≤
        ε/2*(n*(f (p n j)*(p n (j+1) - p n j))) := by
      rw [← e]
      calc _ ≤ ε/2*(A/2)*unitMass f g n (p n j) := by gcongr
        _ = ε/2*(unitMass f g n (p n j)*(A/2)) := by ring
        _ ≤ _ := by gcongr ε/2*(unitMass f g n (p n j)*?_); exact hαn.trans a1
    linarith
  -- the sum
  have h4 : |∑ j ∈ Finset.range (2*k n), Φ n (p n j) (p n (j+1)) - v*(n*s)| ≤
      (ϑ + ε/2)*(n*s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)
  set S := ∑ j ∈ Finset.range (2*k n), Φ n (p n j) (p n (j+1))
  have h5 : |S/n - v*s| ≤ (ϑ + ε/2)*s := by
    have e : S/n - v*s = (S - v*(n*s))/n := by field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    linarith
  have e : S/n - v = (S/n - v*s) + v*(s-1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h6 := (abs_le.mp hs).2
  have h7 : |v| * |s-1| ≤ |v| * (Λ/(lo*(2*k n))) := by gcongr
  have h8 : (ϑ+ε/2)*s ≤ (ϑ+ε/2)*(1+Λ/(lo*(2*k n))) := by gcongr; linarith
  linarith

/-- Bounds for the number of windows give bounds for their lengths in local units. -/
theorem grid_len (h : Smooth f g) {k : ℕ → ℕ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) (hk : Tendsto (fun n => (k n:ℝ)) atTop atTop)
    {A B : ℝ} (hB : 0 < B)
    (h1 : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, 2*A*((2*k n)*(f x*unitLen f g n x)) ≤ 1)
    (h2 : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, 1 ≤ B*((2*k n)*(f x*unitLen f g n x))) :
    ∀ᶠ n in atTop, ∀ j < 2*k n, A ≤ (p n (j+1) - p n j)/unitLen f g n (p n j) ∧
      (p n (j+1) - p n j)/unitLen f g n (p n j) ≤ 2*B := by
  obtain ⟨lo, hi, Λ, hb⟩ := h.sloped.bounds h.cont
  have hlo := hb.lo_pos
  have hd : Tendsto (fun n => Λ/(lo^2*(2*k n))) atTop (𝓝 0) := by
    simpa only [mul_assoc] using
      (hk.const_mul_atTop (show 0 < lo^2*2 by positivity)).const_div_atTop Λ
  filter_upwards [hp, h1, h2, hk.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hd.eventually_le_const one_half_pos] with n r h1 h2 hk0 hn hd j hj
  have hk0 : 0 < k n := by exact_mod_cast hk0
  have hm := r.mem hj.le
  have hℓ := h.unitLen_pos hn hm
  have h3 := abs_le.mp ((r.unit_len hb h.cont hk0 hj hℓ).trans hd)
  have h1 := h1 _ hm
  have h2 := h2 _ hm
  have hx : 0 < (p n (j+1) - p n j)/unitLen f g n (p n j) := div_pos (sub_pos.mpr (r.lt hj)) hℓ
  set x := (p n (j+1) - p n j)/unitLen f g n (p n j)
  set m := (2*k n)*(f (p n j)*unitLen f g n (p n j))
  have hm0 : 0 < m := pos_of_mul_pos_right (one_pos.trans_le h2) hB.le
  constructor
  · refine le_of_mul_le_mul_right ?_ hm0
    linarith [h3.1]
  · refine le_of_mul_le_mul_right ?_ hm0
    linarith [h3.2]

/-- The variance over the grid, if the variance of windows with L units is about v L. -/
theorem grid_var {V : ℝ → ℝ} (hw : IsWin win) (h : Smooth f g)
    (hV : ∀ L, 0 < L → ∀ u v, WinSeq f g L u v →
      Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
        unitMass f g n (u n)) atTop (𝓝 (V L))) {v ϑ L₁ : ℝ} (hL₁ : 0 < L₁) (hϑ : 0 < ϑ)
    (hv : ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) {k : ℕ → ℕ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/C ≤ k n ∧ ∀ x ∈ Icc (0:ℝ) 1,
      2*L₁*(2*k n)*(f x*unitLen f g n x) ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      |varP (densLaw f) n (HalfGrid.centred win f n (p n) (2*k n)) - v| ≤ 2*ϑ := by
  have := h.prob
  obtain ⟨c, C', hc, hC', hu⟩ := h.unit_bounds
  obtain ⟨lo, hi, Λ, hb⟩ := h.sloped.bounds h.cont
  have hlo := hb.lo_pos
  have hk0 : Tendsto (fun n => (k n:ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (hk.mono fun n h => h.1) (scale_tendsto.atTop_div_const hC)
  have hx := grid_len h hp hk0 (A := L₁) (B := C/(2*lo*c)) (by positivity)
    (hk.mono fun n h x hx => by have := h.2 x hx; linarith) (by
      filter_upwards [hk, eventually_gt_atTop 0] with n hk hn x hx
      have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have a1 := (hu n hn x hx).1.1
      have a2 := hb.low x hx
      set T := (n:ℝ)^(1/3:ℝ)
      calc 1 = C/(2*lo*c)*((2*(T/C))*(lo*(c/T))) := by field_simp
        _ ≤ _ := by have a3 := h.pos hx; gcongr; exact hk.1)
  have key := grid_limit h (Φ := fun n u v => Var[win f n u v; poissonSample (densLaw f) n])
    (G := V) hL₁ tendsto_const_nhds tendsto_const_nhds
    (fun L h1 _ u v hs => hV L (hL₁.trans_le h1) u v hs) hϑ.le (v := v) (fun L h1 _ => by
      have hL : 0 < L := hL₁.trans_le h1
      have e : V L - v*L = (V L/L - v)*L := by field_simp
      rw [e, abs_mul, abs_of_pos hL]
      exact mul_le_mul_of_nonneg_right (hv L h1) hL.le) hp hk0 hx hϑ
  filter_upwards [key, hp, eventually_gt_atTop 0] with n h1 r hn
  rw [r.varP_eq h.cont hn hw]
  linarith

/-- The covariance over the grid with the sample size is of smaller order. -/
theorem grid_cov (hw : IsWin win) (h : Smooth f g)
    (hV : ∀ L, 0 < L → ∀ u v, WinSeq f g L u v → Tendsto (fun n : ℕ =>
      cov[win f n (u n) (v n), fun w => (w.1:ℝ); poissonSample (densLaw f) n]/unitMass f g n (u n))
      atTop (𝓝 0)) {k : ℕ → ℕ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, HalfGrid f q (k n) (p n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/C ≤ k n ∧ (k n : ℝ) ≤ C*(n:ℝ)^(1/3:ℝ)) :
    Tendsto (fun n => covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*k n)))
      atTop (𝓝 0) := by
  have := h.prob
  obtain ⟨c, C', hc, hC', hu⟩ := h.unit_bounds
  obtain ⟨lo, hi, Λ, hb⟩ := h.sloped.bounds h.cont
  have hlo := hb.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  have hk0 : Tendsto (fun n => (k n:ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (hk.mono fun n h => h.1) (scale_tendsto.atTop_div_const hC)
  have hx := grid_len h hp hk0 (A := 1/(4*C*hi*C')) (B := C/(2*lo*c)) (by positivity)
    (by
      filter_upwards [hk, eventually_gt_atTop 0] with n hk hn x hx
      have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have a1 := (hu n hn x hx).1.2
      have a2 := hb.high x hx
      have a3 := (h.unitLen_pos hn hx).le
      have a4 := (h.pos hx).le
      set T := (n:ℝ)^(1/3:ℝ)
      calc _ ≤ 2*(1/(4*C*hi*C'))*((2*(C*T))*(hi*(C'/T))) := by gcongr; exact hk.2
        _ = 1 := by field_simp; norm_num) (by
      filter_upwards [hk, eventually_gt_atTop 0] with n hk hn x hx
      have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have a1 := (hu n hn x hx).1.1
      have a2 := hb.low x hx
      set T := (n:ℝ)^(1/3:ℝ)
      calc 1 = C/(2*lo*c)*((2*(T/C))*(lo*(c/T))) := by field_simp
        _ ≤ _ := by have a3 := h.pos hx; gcongr; exact hk.1)
  have hA : 0 < 1/(4*C*hi*C') := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have key := grid_limit h (Φ := fun n u v =>
      cov[win f n u v, fun w => (w.1:ℝ); poissonSample (densLaw f) n])
    (G := fun _ => 0) hA tendsto_const_nhds tendsto_const_nhds
    (fun L h1 _ u v hs => hV L (hA.trans_le h1) u v hs) le_rfl (v := 0) (fun L _ _ => by simp)
    hp hk0 hx (half_pos hε)
  filter_upwards [key, hp, eventually_gt_atTop 0] with n h1 r hn
  rw [r.covP_eq h.cont hn hw, Real.dist_eq]
  linarith

end OracleCount.CLT
