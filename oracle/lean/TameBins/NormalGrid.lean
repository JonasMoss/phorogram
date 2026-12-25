module

public import CountClt.LimitPieces
public import CountClt.PiecesGrid
public import CountClt.Transfer
public import TameBins.NormalLocal
import CountClt.PiecesCutter
import CountClt.DefectVar
import CountClt.Envelope
import Mathlib.Tactic

/-!
# A grid in a window of the unit interval

f is a density on [0,1] with finitely many smooth pieces, and the window is [0,b). The window is cut
into blocks of about L units. The centred counts of the blocks satisfy the hypotheses of
`outside_limit` (`grid_share`), with a variance of nearly v P(window) and a small covariance
(`grid_sums`). The count of the window differs little from their sum (`grid_rest`).
`transfer_window` takes this from the Poisson model to a fixed size of the sample.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT OracleCount.AlmostSure GeneralPilot

/-! ### From the Poisson model to a fixed size -/

/-- The largest atom of a Poisson law with a mean of at least δ n. -/
theorem atom_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ≥0,
    δ*n ≤ r → ∀ k : ℕ, (poissonMeasure r).real {k} ≤ C * (poissonMeasure (n:ℝ≥0)).real {n} := by
  obtain ⟨C, hC, h⟩ := poisson_atom_bounds
  refine ⟨C*(√(2/δ)*C), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/δ),
    eventually_gt_atTop 0] with n hn hn0 r hr k
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h1 : 1 ≤ (r:ℝ) := by
    rw [div_le_iff₀ hδ] at hn; linarith
  set m := ⌊(r:ℝ)⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr h1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmr : (r:ℝ) < m + 1 := Nat.lt_floor_add_one _
  have h2 := (h m hm).2 r (by linarith [Nat.floor_le r.coe_nonneg]) k
  have h3 : (poissonMeasure (m:ℝ≥0)).real {m} ≤ 1/√m := by
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast,
      div_le_div_iff₀ (by exact_mod_cast m.factorial_pos) (by positivity), one_mul]
    refine le_trans ?_ (Stirling.le_factorial_stirling m)
    have e : (m/Real.exp 1:ℝ)^m = Real.exp (-m) * m^m := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]; ring
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
    have := Real.two_le_pi
    nlinarith
  have h4 := (h n hn0).1
  have h5 : √n ≤ √(2/δ)*√m := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  set p := (poissonMeasure (n:ℝ≥0)).real {n}
  have h6 : 1/√m ≤ √(2/δ)*C*p := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm')]
    calc 1 ≤ C*√n*p := h4
      _ ≤ C*(√(2/δ)*√m)*p := by gcongr
      _ = _ := by ring
  calc _ ≤ C*(1/√m) := h2.trans (by gcongr)
    _ ≤ C*(√(2/δ)*C*p) := by gcongr
    _ = _ := by ring

/-- **From the Poisson model to a fixed size of the sample**, for a statistic of the data in a set
that does not have the full probability. -/
theorem transfer_window {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Set ℝ), MeasurableSet S → δ ≤ 1 - μ.real S →
      ∀ X : Batch → ℝ, Measurable[countField S] X → (∀ w, 0 ≤ X w) →
        Integrable X (poissonSample μ n) →
        ∫ x, X (draw n x) ∂iidLaw μ n ≤ C * ∫ w, X w ∂poissonSample μ n := by
  obtain ⟨C, hC, h⟩ := atom_bound hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn μ _ S hS hδS X hX h0 hi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (poissonMeasure (n:ℝ≥0)).real {n} := by
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast]; positivity
  have hr : (((n:ℝ≥0) * (μ Sᶜ).toNNReal : ℝ≥0) : ℝ) = n * (1-μ.real S) := by
    push_cast
    rw [← measureReal_def, probReal_compl_eq_one_sub hS]
  rw [local_density μ hS hX hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (h0 w) (by positivity))
    (hi.const_mul C) (ae_of_all _ fun w => ?_)
  simp only
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (h0 w)
  refine (div_le_iff₀ hpos).mpr ((measureReal_mono ?_).trans
    (h _ (by rw [hr, mul_comm δ]; gcongr) (n - countIn S w)))
  intro l hl
  simp only [mem_ofPred, mem_singleton_iff] at hl ⊢; omega

/-! ### The grid -/

/-- The row 0 < b < 1. -/
def row (b : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then b else 1

variable {f : ℝ → ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {v b L : ℝ} {n K : ℕ} {p : ℕ → ℝ}
  {r : ℕ → ℕ} {r₀ : ℕ}

/-- The centred counts of the blocks in the window, and zero for the other blocks. -/
def blocks (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) (R K : ℕ)
    (a : Fin K) (w : Batch) : ℝ := if a.1 < R then HalfGrid.centred win f n p K a w else 0

/-- The blocks in the window. -/
def inner (R K : ℕ) : Finset (Fin K) := Finset.univ.filter fun a => a.1 < R

theorem sum_inner {R K : ℕ} (hR : R ≤ K) (Φ : ℕ → ℝ) :
    ∑ a ∈ inner R K, Φ a = ∑ j ∈ Finset.range R, Φ j := by
  rw [inner, Finset.sum_filter, Fin.sum_univ_eq_sum_range fun j => if j < R then Φ j else 0,
    ← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem total_blocks {R K : ℕ} (hR : R ≤ K) (w : Batch) : total (blocks win f n p R K) w =
    ∑ j ∈ Finset.range R, win f n (p j) (p (j+1)) w -
      ∑ j ∈ Finset.range R, ∫ v, win f n (p j) (p (j+1)) v ∂poissonSample (densLaw f) n := by
  rw [← Finset.sum_sub_distrib, ← sum_inner hR, inner, Finset.sum_filter]
  rfl

/-- The facts about the grid. -/
structure InGrid (n : ℕ) (L b : ℝ) (K : ℕ) (p : ℕ → ℝ) (R : ℕ) : Prop where
  le : R ≤ K
  zero : p 0 = 0
  eq : p R = b
  cuts : Cuts p K
  block : ∀ j < K, IsBlock n L (p j) (p (j+1))
  many : b*(n:ℝ)^(1/3:ℝ) ≤ 2*L*R
  few : L*R ≤ (n:ℝ)^(1/3:ℝ)

theorem inGrid (g : IsGrid n L 2 (row b) K p r) (hL : 0 < L) : InGrid n L b K p (r 1) := by
  have c := g.cuts hL (by simp [row]) (by simp [row])
  have e : p (r 1) = b := by rw [g.eq 1 (by norm_num)]; simp [row]
  have h1 := row_length g.block (Nat.zero_le (r 1)) (g.le (i := 1) (by norm_num))
  rw [c.zero, e, sub_zero, Nat.cast_zero, sub_zero] at h1
  have hb : b ≤ 1 := e ▸ (c.mem (g.le (i := 1) (by norm_num))).2
  refine ⟨g.le (by norm_num), c.zero, e, c, g.block, by linarith [h1.2], h1.1.trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) hb

theorem exists_inGrid (hb : b ∈ Ioo (0:ℝ) 1) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ (K : ℕ) (p : ℕ → ℝ) (r : ℕ → ℕ), IsGrid n L 2 (row b) K p r :=
  exists_isGrid hL (by simp [row]) (by simp [row]) fun i hi => by
    interval_cases i <;> simp [row, hb.1, hb.2]

/-- The mass of the blocks. -/
theorem InGrid.mass (g : InGrid n L b K p r₀) (hd : H1Density f) (hf : Continuous f) :
    Normal.mass (densLaw f) (HalfGrid.region p K) (inner r₀ K) = ∫ x in (0:ℝ)..b, f x := by
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  rw [Normal.mass, Finset.sum_congr rfl fun a _ => g.cuts.region_mass hd a,
    sum_inner g.le fun j => ∫ x in p j..p (j+1), f x,
    intervalIntegral.sum_integral_adjacent_intervals fun j _ => hI _ _, g.zero, g.eq]

/-- The variance of the sum is the sum of the variances, and the same for the covariance. -/
theorem InGrid.sums (g : InGrid n L b K p r₀) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (hw : IsWin win) :
    varP (densLaw f) n (blocks win f n p r₀ K) =
      (∑ j ∈ Finset.range r₀, Var[win f n (p j) (p (j+1)); poissonSample (densLaw f) n])/n ∧
    covP (densLaw f) n (blocks win f n p r₀ K) = (∑ j ∈ Finset.range r₀,
      cov[win f n (p j) (p (j+1)), fun w => (w.1:ℝ); poissonSample (densLaw f) n])/n := by
  set P := poissonSample (densLaw f) n
  have lt (j) (hj : j < r₀) := g.cuts.lt j (hj.trans_le g.le)
  have m (j) (hj : j < r₀) : MemLp (win f n (p j) (p (j+1))) 2 P :=
    four_two (hw.four (μ := densLaw f) hf hn (lt j hj))
  have mN := four_two (size_facts (μ := densLaw f) (n := n)).1
  have ms : MemLp (fun w => ∑ j ∈ Finset.range r₀, win f n (p j) (p (j+1)) w) 2 P :=
    memLp_finsetSum _ fun j hj => m j (Finset.mem_range.mp hj)
  have e : total (blocks win f n p r₀ K) = fun w => ∑ j ∈ Finset.range r₀,
      win f n (p j) (p (j+1)) w - ∑ j ∈ Finset.range r₀, ∫ v, win f n (p j) (p (j+1)) v ∂P :=
    funext fun w => total_blocks g.le w
  have e2 : (fun w => ∑ j ∈ Finset.range r₀, win f n (p j) (p (j+1)) w) =
      ∑ j ∈ Finset.range r₀, win f n (p j) (p (j+1)) := by
    funext w; rw [Finset.sum_apply]
  constructor
  · rw [varP, e, variance_sub_const ms.aestronglyMeasurable, e2, IndepFun.variance_sum
      fun j hj => m j (Finset.mem_range.mp hj)]
    intro i hi j hj hij
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    refine fun_indep (U := Ico (p i) (p (i+1))) (V := Ico (p j) (p (j+1))) ?_
      (hw.measurable hf hn (lt i hi)) (hw.measurable hf hn (lt j hj))
    have key {i j : ℕ} (h : i < j) (hj : j < r₀) :
        Disjoint (Ico (p i) (p (i+1))) (Ico (p j) (p (j+1))) := by
      rw [disjoint_left]
      intro x hx hx'
      exact (hx.2.trans_le (g.cuts.mono h (hj.le.trans g.le))).not_ge hx'.1
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key h hj
    · exact (key h hi).symm
  · rw [covP, e, covariance_sub_const_left (ms.integrable one_le_two), e2,
      covariance_sum_left' (fun j hj => m j (Finset.mem_range.mp hj)) mN]

/-- A sum with few bad terms. -/
theorem sum_bad {N R : ℕ} {J : Finset ℕ} {Φ m : ℕ → ℝ} {q ϑ : ℝ} (hm : ∀ j < N, 0 ≤ m j)
    (hϑ : 0 ≤ ϑ) (hq : 0 ≤ q) (h1 : ∀ j < N, j ∉ J → |Φ j - v*m j| ≤ ϑ*m j)
    (h2 : ∀ j < N, j ∈ J → |Φ j - v*m j| ≤ q) (hJ : J.card ≤ R) :
    |∑ j ∈ Finset.range N, Φ j - v*∑ j ∈ Finset.range N, m j| ≤
      ϑ*∑ j ∈ Finset.range N, m j + R*q := by
  classical
  have key (j) (hj : j ∈ Finset.range N) :
      |Φ j - v*m j| ≤ ϑ*m j + if j ∈ J then q else 0 := by
    have hj := Finset.mem_range.mp hj
    split_ifs with h
    · linarith [h2 j hj h, mul_nonneg hϑ (hm j hj)]
    · rw [add_zero]; exact h1 j hj h
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have h5 : ((Finset.range N).filter fun j => j ∈ J).card ≤ R :=
    (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2).trans hJ
  have h6 : (((Finset.range N).filter fun j => j ∈ J).card : ℝ) ≤ R := by exact_mod_cast h5
  have := mul_le_mul_of_nonneg_right h6 hq
  linarith

/-- **The variance and the covariance of the sum.** -/
theorem grid_sums (hr : Regular f) (hw : IsWin win) (h : LongClose f win v 0 1) {ϑ : ℝ}
    (hϑ : 0 < ϑ) : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L, L₁ ≤ L → ∀ᶠ n : ℕ in atTop, ∀ K p R,
      InGrid n L b K p R →
        |varP (densLaw f) n (blocks win f n p R K) - v*∫ x in (0:ℝ)..b, f x| ≤ ϑ ∧
        |covP (densLaw f) n (blocks win f n p R K)| ≤ ϑ := by
  have := hr.h1.prob
  obtain ⟨lo, hi, Λ, hb⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  obtain ⟨E, h⟩ := h
  obtain ⟨A, hA, h⟩ := h (ϑ/2) (by positivity)
  refine ⟨max 1 A, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLA : A ≤ L := (le_max_right _ _).trans hL
  obtain ⟨D, hD, hvar⟩ := crude_var hr one_pos (2*L)
  have hT1 : Tendsto (fun n : ℕ => D/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    scale_tendsto.const_div_atTop D
  have hT2 : Tendsto (fun n : ℕ => hi*(2*L)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    scale_tendsto.const_div_atTop _
  have z1 : Tendsto (fun n : ℕ => E.card*(D/(n:ℝ)^(1/3:ℝ) + |v| * (hi*(2*L)/(n:ℝ)^(1/3:ℝ))))
      atTop (𝓝 0) := by
    simpa using (hT1.add (hT2.const_mul |v|)).const_mul (E.card:ℝ)
  have z2 : Tendsto (fun n : ℕ => E.card*√(D/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) := by
    simpa using hT1.sqrt.const_mul (E.card:ℝ)
  filter_upwards [h (2*L), hvar, eventually_gt_atTop 0, z1.eventually_le_const (half_pos hϑ),
    z2.eventually_le_const (half_pos hϑ)] with n h hvar hn z1 z2 K p R g
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have eT : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := (units hn).2.1
  set T := (n:ℝ)^(1/3:ℝ)
  let m (j : ℕ) : ℝ := n*∫ x in p j..p (j+1), f x
  have hI (a b : ℝ) := hr.cont.intervalIntegrable (μ := volume) a b
  have hsum : ∑ j ∈ Finset.range R, m j = n*∫ x in (0:ℝ)..b, f x := by
    simp only [m]
    rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun j _ => hI _ _,
      g.zero, g.eq]
  have memb (j) (hj : j < R) := g.block j (hj.trans_le g.le)
  have lt (j) (hj : j < R) := g.cuts.lt j (hj.trans_le g.le)
  have hlen (j) (hj : j < R) : L ≤ (p (j+1) - p j)*T ∧ (p (j+1) - p j)*T ≤ 2*L := by
    obtain ⟨-, -, a1, a2⟩ := memb j hj
    rw [mul_comm] at a1 a2; exact ⟨a1, a2⟩
  have hb1 : ∫ x in (0:ℝ)..b, f x ≤ 1 := by
    have b1 : b ∈ Icc (0:ℝ) 1 := g.eq ▸ g.cuts.mem g.le
    rw [← hr.h1.mass, ← intervalIntegral.integral_add_adjacent_intervals (hI 0 b) (hI b 1)]
    have := intervalIntegral.integral_nonneg (μ := volume) b1.2 fun x (hx : x ∈ Icc b 1) =>
      (hr.pos x ⟨b1.1.trans hx.1, hx.2⟩).le
    linarith
  have hmj (j) (hj : j < R) : 0 ≤ m j ∧ m j ≤ hi*(2*L)/T*n := by
    obtain ⟨a0, a1, -, -⟩ := memb j hj
    obtain ⟨c1, c2⟩ := hb.mass hr.cont a0 (lt j hj).le a1
    have c3 := sub_pos.mpr (lt j hj)
    have hlo := hb.lo_pos
    refine ⟨mul_nonneg hn'.le (le_trans (by positivity) c1), ?_⟩
    have c4 : p (j+1) - p j ≤ 2*L/T := (le_div_iff₀ hT).mpr (hlen j hj).2
    calc m j ≤ n*(hi*(2*L/T)) := by simp only [m]; gcongr; exact c2.trans (by gcongr)
      _ = _ := by ring
  have hmono : ∀ i j, i ≤ j → j ≤ R → p i ≤ p j := fun i j h1 h2 => g.cuts.mono h1 (h2.trans g.le)
  -- few blocks contain a point of E
  let p' (j : ℕ) : ℝ := p (min j R)
  have hp' : Monotone p' := fun i j hij => hmono _ _ (min_le_min_right R hij) (min_le_right _ _)
  obtain ⟨J, hJ, hgood⟩ := few_bad hp' E R
  have hgood (j) (hj : j < R) (hjJ : j ∉ J) : ∀ e ∈ E, ¬(p j < e ∧ e < p (j+1)) := by
    have := hgood j hj hjJ
    simp only [p', min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] at this
    exact this
  have hcl (j) (hj : j < R) (hjJ : j ∉ J) := h (p j) (p (j+1)) (memb j hj).1 (lt j hj)
    (memb j hj).2.1 (hgood j hj hjJ) (hLA.trans (hlen j hj).1) (hlen j hj).2
  have hbad (j) (hj : j < R) := hvar (p j) (p (j+1)) (memb j hj).1 (lt j hj)
    (memb j hj).2.1 (hL1.trans (hlen j hj).1) (hlen j hj).2 win hw
  have eD : D*T^2 = D/T*n := by rw [eT]; field_simp
  obtain ⟨s1, s2⟩ := g.sums hr.cont hn hw
  constructor
  · have h1 := sum_bad (v := v) (R := E.card) (m := m)
      (Φ := fun j => Var[win f n (p j) (p (j+1)); poissonSample (densLaw f) n])
      (fun j hj => (hmj j hj).1) (half_pos hϑ).le
      (by positivity : 0 ≤ D/T*n + |v| * (hi*(2*L)/T*n))
      (fun j hj hjJ => (hcl j hj hjJ).1) (fun j hj _ => by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (variance_nonneg _ _), ← eD]; exact hbad j hj
        · rw [abs_mul, abs_of_nonneg (hmj j hj).1]; gcongr; exact (hmj j hj).2) hJ
    rw [hsum] at h1
    rw [s1]
    set S := ∑ j ∈ Finset.range R, Var[win f n (p j) (p (j+1)); poissonSample (densLaw f) n]
    set q := ∫ x in (0:ℝ)..b, f x
    have e : S/n - v*q = (S - v*(n*q))/n := by field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ ≤ ϑ/2*(n*1) + E.card*(D/T*n + |v| * (hi*(2*L)/T*n)) := by gcongr
      _ = (ϑ/2 + E.card*(D/T + |v| * (hi*(2*L)/T)))*n := by ring
      _ ≤ ϑ*n := by gcongr; linarith
  · have h1 := sum_bad (v := 0) (R := E.card) (m := m)
      (Φ := fun j => cov[win f n (p j) (p (j+1)), fun w => (w.1:ℝ);
        poissonSample (densLaw f) n]) (fun j hj => (hmj j hj).1) (half_pos hϑ).le
      (by positivity : 0 ≤ √(D/T)*n)
      (fun j hj hjJ => by rw [zero_mul, sub_zero]; exact (hcl j hj hjJ).2)
      (fun j hj _ => by
        obtain ⟨s1, -, s2⟩ := size_facts (μ := densLaw f) (n := n)
        rw [zero_mul, sub_zero]
        refine (abs_cov_le (four_two (hw.four hr.cont hn (lt j hj))) (four_two s1)).trans ?_
        rw [s2, ← Real.sqrt_mul (variance_nonneg _ _)]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc _ ≤ D*T^2*n := by gcongr; exact hbad j hj
          _ = _ := by rw [eD]; ring) hJ
    rw [hsum, zero_mul, sub_zero] at h1
    rw [s2, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ ≤ ϑ/2*(n*1) + E.card*(√(D/T)*n) := by gcongr
      _ = (ϑ/2 + E.card*√(D/T))*n := by ring
      _ ≤ ϑ*n := by gcongr; linarith

end TameBins.Normal
