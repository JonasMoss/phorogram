module

public import AlmostSure.Costs
public import SharpRisk.MassVar
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-! # The regular event is almost certain (Lemma 3)

A count in a fixed interval is a sum of independent indicators. The exponential moment gives a
bound for intervals with ends on the grid of mesh 1/n. A general interval lies between two grid
intervals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {l r s t M q v : ℝ}

/-! ### One interval -/

theorem exp_le_quad (hs : |s| ≤ 1) : Real.exp s ≤ 1 + s + s^2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
  linarith

/-- The count of a sample as a sum. -/
theorem cnt_sum (X : Fin n → ℝ) (l r : ℝ) :
    (cnt (draw n X) l r : ℝ) = ∑ i, (Ico l r).indicator (fun _ => (1:ℝ)) (X i) := by
  classical
  simp only [cnt, countIn, draw, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X i ∈ Ico l r <;> simp [h]

theorem cnt_draw_measurable (n : ℕ) (l r : ℝ) :
    Measurable fun X : Fin n → ℝ => (cnt (draw n X) l r : ℝ) := by
  simp_rw [cnt_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_Ico).comp (measurable_pi_apply i)

theorem exp_cnt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : |s| ≤ 1) :
    ∫ X, Real.exp (s * (cnt (draw n X) l r - n * μ.real (Ico l r))) ∂iidLaw μ n ≤
      Real.exp (n * μ.real (Ico l r) * s^2) := by
  set p := μ.real (Ico l r) with hp
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  have h1 (X : Fin n → ℝ) : Real.exp (s * (cnt (draw n X) l r - n * p)) =
      Real.exp (-(s*(n*p))) * ∏ i, Real.exp (s * I (X i)) := by
    rw [← Real.exp_sum, ← Real.exp_add, cnt_sum, ← Finset.mul_sum]
    congr 1; ring
  have h2 : ∫ x, Real.exp (s * I x) ∂μ = 1 + p * (Real.exp s - 1) := by
    have h3 (x : ℝ) : Real.exp (s * I x) =
        1 + (Ico l r).indicator (fun _ => Real.exp s - 1) x := by
      by_cases h : x ∈ Ico l r <;> simp [I, h]
    simp_rw [h3]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ico),
      integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
    simp [hp]
  simp_rw [h1]
  have h6 := integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) fun x => Real.exp (s * I x)
  rw [integral_const_mul, iidLaw, h6, h2, Fintype.card_fin]
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have h4 : 1 + p * (Real.exp s - 1) ≤ Real.exp (p * (s + s^2)) := by
    have := Real.add_one_le_exp (p * (s + s^2))
    nlinarith [mul_le_mul_of_nonneg_left (exp_le_quad hs) hp0]
  have h5 : 0 ≤ 1 + p * (Real.exp s - 1) := by
    nlinarith [mul_nonneg hp0 (Real.exp_pos s).le]
  calc _ ≤ Real.exp (-(s*(n*p))) * Real.exp (p * (s + s^2)) ^ n := by gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

theorem exp_cnt_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (s c : ℝ) :
    Integrable (fun X => Real.exp (s * (cnt (draw n X) l r - c))) (iidLaw μ n) := by
  have hm := cnt_draw_measurable n l r
  refine Integrable.of_bound
    (Real.measurable_exp.comp ((hm.sub_const c).const_mul s)).aestronglyMeasurable
    (Real.exp (|s| * (n + |c|)))
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left ?_ _)) (abs_nonneg _)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast cnt_le (draw n X) l r

/-- Both tails of one count. -/
theorem cnt_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    (iidLaw μ n).real {X | t ≤ |cnt (draw n X) l r - n * μ.real (Ico l r)|} ≤
      2 * Real.exp (-(s*t) + n * μ.real (Ico l r) * s^2) := by
  have key (u : ℝ) (hu : u = s ∨ u = -s) :
      (iidLaw μ n).real {X | s*t ≤ u * (cnt (draw n X) l r - n * μ.real (Ico l r))} ≤
        Real.exp (-(s*t) + n * μ.real (Ico l r) * s^2) := by
    have hu1 : |u| ≤ 1 := by rcases hu with rfl | rfl <;> simpa [abs_of_nonneg hs]
    have hu2 : u^2 = s^2 := by rcases hu with rfl | rfl <;> ring
    have h1 := measure_ge_le_exp_mul_mgf (μ := iidLaw μ n)
      (X := fun X => u * (cnt (draw n X) l r - n * μ.real (Ico l r))) (t := 1) (s*t) zero_le_one
      (by simpa only [one_mul] using exp_cnt_integrable μ u _)
    refine h1.trans ?_
    rw [Real.exp_add, ← hu2]
    simp only [mgf, one_mul, neg_mul]
    gcongr
    exact exp_cnt μ hu1
  have hsub : {X : Fin n → ℝ | t ≤ |cnt (draw n X) l r - n * μ.real (Ico l r)|} ⊆
      {X | s*t ≤ s * (cnt (draw n X) l r - n * μ.real (Ico l r))} ∪
      {X | s*t ≤ -s * (cnt (draw n X) l r - n * μ.real (Ico l r))} := by
    intro X hX
    rcases le_abs.mp (mem_ofPred.mp hX) with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h hs)
    · refine Or.inr ?_
      have := mul_le_mul_of_nonneg_left h hs
      simp only [mem_ofPred]; linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [key s (Or.inl rfl), key (-s) (Or.inr rfl)]

/-! ### From the grid to all intervals -/

theorem prim_le (h : Dens f g) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) : prim f r - prim f l ≤ M * (r - l) := by
  rw [prim_sub h.cont]
  refine (intervalIntegral.integral_mono_on hlr (h.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun x hx => hM x ⟨hl.trans hx.1, hx.2.trans hr⟩).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Counts with ends i/n and j/n are close to their means. -/
def GridReg (f : ℝ → ℝ) (n : ℕ) (q : ℝ) (w : Batch) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → q ≤ (j:ℝ) - i →
    |cnt w (i/n) (j/n) - n * (prim f (j/n) - prim f (i/n))| < √(q * (j-i)) / 4

theorem GridReg.regAt (h : Dens f g) {w : Batch} (hn : 0 < n)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM0 : 0 ≤ M) (hq : 1 ≤ q)
    (hv : q + 2 ≤ n * v) (hv' : 16 * M^2 ≤ q * (n * v)) (hG : GridReg f n q w) :
    RegAt f n v q w := by
  intro l r hl hr hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : n * v ≤ n * (r - l) := mul_le_mul_of_nonneg_left hlr hn'.le
  have hlr0 : l ≤ r := by
    by_contra hc
    nlinarith [mul_pos hn' (sub_pos.mpr (not_le.mp hc))]
  -- the grid points around l and r
  set i := ⌊n*l⌋₊ with hi
  set j := ⌈n*r⌉₊ with hj
  have hnl : 0 ≤ n*l := by positivity
  have hnr : 0 ≤ n*r := by nlinarith
  have i1 : (i:ℝ) ≤ n*l := Nat.floor_le hnl
  have i2 : n*l < i + 1 := Nat.lt_floor_add_one _
  have j1 : n*r ≤ j := Nat.le_ceil _
  have j2 : (j:ℝ) < n*r + 1 := Nat.ceil_lt_add_one hnr
  have hjn : j ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hij : i + 2 ≤ j := by
    have : (i:ℝ) + 2 ≤ j := by linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
  have hk' : (j:ℝ) = k + 1 := by rw [hk]; push_cast; ring
  have pi : (i:ℝ)/n ≤ l := by rw [div_le_iff₀ hn']; linarith
  have pi' : l ≤ ((i+1:ℕ):ℝ)/n := by rw [le_div_iff₀ hn']; push_cast; linarith
  have pj : r ≤ (j:ℝ)/n := by rw [le_div_iff₀ hn']; linarith
  have pk : (k:ℝ)/n ≤ r := by rw [div_le_iff₀ hn']; linarith
  have pi0 : (0:ℝ) ≤ (i:ℝ)/n := by positivity
  have pj1 : (j:ℝ)/n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hjn
  set m := n * (r - l) with hm
  have hm' : m = n*r - n*l := mul_sub _ _ _
  have hqm : 0 ≤ q*m := mul_nonneg (by linarith) (by linarith)
  have hroot : 2*M ≤ √(q*m) / 2 := by
    have : 4*M ≤ √(q*m) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hthree : √(q*(3*m)) ≤ 2 * √(q*m) := 
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hqm]; linarith⟩
  -- the outer and the inner interval
  have up := (abs_lt.mp (hG i j (by omega) hjn (by linarith))).2
  have up2 : √(q*(j-i)) ≤ √(q*(3*m)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have lo := (abs_lt.mp (hG (i+1) k (by omega) (by omega) (by push_cast; linarith))).1
  have lo2 : √(q*(k-(i+1:ℕ))) ≤ √(q*(3*m)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by push_cast; linarith) (by linarith))
  have c1 : (cnt w l r : ℝ) ≤ cnt w (i/n) (j/n) := by exact_mod_cast cnt_mono pi pj
  have c2 : (cnt w ((i+1:ℕ)/n) (k/n) : ℝ) ≤ cnt w l r := by exact_mod_cast cnt_mono pi' pk
  -- the means
  have m1 := prim_le h hM pi0 pi (hlr0.trans hr)
  have m2 := prim_le h hM (hl.trans hlr0) pj pj1
  have m3 := prim_le h hM hl pi' (by
    rw [div_le_one hn']; exact_mod_cast (show i+1 ≤ n by omega))
  have m4 := prim_le h hM (by positivity) pk hr
  have e1 : n * (l - (i:ℝ)/n) ≤ 1 := by rw [mul_sub, mul_div_cancel₀ _ hn'.ne']; linarith
  have e2 : n * ((j:ℝ)/n - r) ≤ 1 := by rw [mul_sub, mul_div_cancel₀ _ hn'.ne']; linarith
  have e3 : n * (((i+1:ℕ):ℝ)/n - l) ≤ 1 := by
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne']; push_cast; linarith
  have e4 : n * (r - (k:ℝ)/n) ≤ 1 := by rw [mul_sub, mul_div_cancel₀ _ hn'.ne']; linarith
  have step {a b x : ℝ} (h1 : b - a ≤ M * x) (h2 : n * x ≤ 1) : n * b - n * a ≤ M := by
    have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h4 := mul_le_mul_of_nonneg_left h2 hM0
    linarith
  have s1 := step m1 e1
  have s2 := step m2 e2
  have s3 := step m3 e3
  have s4 := step m4 e4
  have hfin : |(cnt w l r : ℝ) - n * (prim f r - prim f l)| ≤ √(q*m) := by
    rw [abs_le]; constructor <;> linarith
  calc _ = |(cnt w l r : ℝ) - n * (prim f r - prim f l)|^2 := (sq_abs _).symm
    _ ≤ √(q*m)^2 := by gcongr
    _ = q*m := Real.sq_sqrt hqm

/-- The grid condition fails with small probability. -/
theorem grid_prob (h : Dens f g) (hn : 0 < n) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hq : 1 ≤ q) : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ (n+1)^2 * (2 * Real.exp (-(1/(64*M) * q))) ∧
      ∀ X ∈ E, GridReg f n q (draw n X) := by
  classical
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ q ≤ (p.2:ℝ) - p.1
  let D (p : ℕ × ℕ) : Set (Fin n → ℝ) := {X | √(q * (p.2-p.1)) / 4 ≤
    |cnt (draw n X) (p.1/n) (p.2/n) - n * (prim f (p.2/n) - prim f (p.1/n))|}
  have hD (p) : MeasurableSet (D p) :=
    measurableSet_le measurable_const 
      (continuous_abs.measurable.comp ((cnt_draw_measurable n _ _).sub_const _))
  refine ⟨(⋃ p ∈ S, D p)ᶜ, (Finset.measurableSet_biUnion _ fun p _ => hD p).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * Real.exp (-(1/(64*M) * q))) fun p hp => ?_).trans ?_)
    · obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
      have hpn : p.2 ≤ n := by
        have := Finset.mem_range.mp (Finset.mem_product.mp hp1).2; omega
      have hle : (p.1:ℝ)/n ≤ p.2/n := by gcongr
      have h01 : (p.2:ℝ)/n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hpn
      set m : ℝ := p.2 - p.1 with hm
      have hm0 : 0 < m := by linarith
      have hmass := densLaw_Ico h (by positivity) hle h01
      have hle2 := prim_le h hM (by positivity) hle h01
      have h3 : n * (prim f (p.2/n) - prim f (p.1/n)) ≤ M * m := by
        have := mul_le_mul_of_nonneg_left hle2 hn'.le
        calc _ ≤ _ := this
          _ = M * m := by field_simp; exact hm.symm
      set s := √(q/m) / (8*M) with hs
      have hs2 : s^2 = q/m / (64*M^2) := by
        rw [hs, div_pow, Real.sq_sqrt (by positivity)]; ring
      have hroot : √(q/m) * √(q*m) = q := by
        rw [← Real.sqrt_mul (by positivity), show q/m*(q*m) = q^2 by field_simp,
          Real.sqrt_sq (by linarith)]
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one (by positivity)]
        have : √(q/m) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hm0).mpr hp3)
        linarith
      have h4 := cnt_tail (n := n) (l := p.1/n) (r := p.2/n) (densLaw f) (by positivity) hs1
        (√(q*m)/4)
      rw [hmass] at h4
      refine h4.trans ?_
      gcongr
      have h5 : s * (√(q*m)/4) = q/(32*M) := by
        calc _ = (√(q/m) * √(q*m)) / (32*M) := by rw [hs]; field_simp; ring
          _ = _ := by rw [hroot]
      have h6 : n * (prim f (p.2/n) - prim f (p.1/n)) * s^2 ≤ q/(64*M) := by
        calc _ ≤ M * m * s^2 := by gcongr
          _ = _ := by rw [hs2]; field_simp
      rw [h5]
      have h7 : q/(32*M) = 2 * (q/(64*M)) := by field_simp; ring
      have h8 : 1/(64*M)*q = q/(64*M) := by ring
      linarith
    · rw [nsmul_eq_mul]
      gcongr
      have : S.card ≤ (n+1)*(n+1) := (Finset.card_filter_le _ _).trans (by simp)
      calc (S.card:ℝ) ≤ ((n+1)*(n+1) : ℕ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
  · intro X hX i j hij hj hq'
    by_contra hc
    refine hX (mem_iUnion₂.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨?_, hij, hq'⟩, not_lt.mp hc⟩)
    simp only [Finset.mem_product, Finset.mem_range]; omega

/-! ### Lemma 3 -/

theorem poly_exp_bdd {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n:ℝ)^5 * Real.exp (-(c * (n:ℝ)^(1/75:ℝ))) ≤ B := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/75:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 375 c hc).comp h1
  obtain ⟨B, hB⟩ := h2.bddAbove_range
  refine ⟨B, le_trans ?_ (hB ⟨0, rfl⟩), fun n => ?_⟩
  · simp only [Function.comp]; positivity
  · refine le_of_eq_of_le ?_ (hB ⟨n, rfl⟩)
    simp only [Function.comp]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), show (1/75*375:ℝ) = (5:ℕ) by norm_num,
      Real.rpow_natCast, neg_mul]

/-- Lemma 3. The constant depends on the bound for the density only. -/
theorem reg_prob (M : ℝ) : ∃ C : ℝ, ∀ f g : ℝ → ℝ, Dens f g → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) →
    ∀ n : ℕ, 0 < n → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ C / (n:ℝ)^3 ∧ ∀ X ∈ E, RegSample f n (draw n X) := by
  set A := max M 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  obtain ⟨B, hB0, hB⟩ := poly_exp_bdd (c := 1/(64*A)) (by positivity)
  refine ⟨(64*A^3)^3 + 8*B, fun f g h hM n hn => ?_⟩
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM' : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ A := fun x hx => (hM x hx).trans (le_max_left _ _)
  by_cases hsmall : (n:ℝ) < 64*A^3
  · refine ⟨∅, .empty, ?_, fun X hX => hX.elim⟩
    refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    have : (n:ℝ)^3 ≤ (64*A^3)^3 := by gcongr
    linarith
  rw [not_lt] at hsmall
  set q := (n:ℝ)^(1/75:ℝ) with hq
  set y := (n:ℝ)^(1/3:ℝ) with hy
  have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
  have hqy : q ≤ y := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hy3 : y^3 = n := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hy0 : 0 < y := by positivity
  have hyA : 4*A ≤ y := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hy0.le ?_
    rw [hy3]; linarith
  have hnv : (n:ℝ) * (n:ℝ)^(-(1/3):ℝ) = y^2 := by
    rw [Real.rpow_neg hn'.le, ← hy, ← hy3]; field_simp
  obtain ⟨E, hE, hE1, hE2⟩ := grid_prob h hn hM' hA1 hq1
  refine ⟨E, hE, hE1.trans ?_, fun X hX => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (2*(n:ℝ))^2 * (2 * Real.exp (-(1/(64*A)*q))) * n^3 := by gcongr; linarith
      _ = 8 * ((n:ℝ)^5 * Real.exp (-(1/(64*A)*q))) := by ring
      _ ≤ 8 * B := by gcongr; exact hB n
      _ ≤ _ := by linarith [pow_nonneg (by positivity : 0 ≤ 64*A^3) 3]
  · refine (hE2 X hX).regAt h hn hM' (by linarith) hq1 ?_ ?_
    · rw [hnv]; nlinarith
    · rw [hnv]
      calc 16*A^2 = (4*A)^2 := by ring
        _ ≤ y^2 := by gcongr
        _ ≤ q*y^2 := le_mul_of_one_le_left (by positivity) hq1

/-- Lemma 3 for one density, in the form used for the almost sure statements. -/
theorem reg_sure (h : Dens f g) : Sure f fun n X => RegSample f n (draw n X) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (0:ℝ) 1) h.cont.continuousOn
  obtain ⟨C, hC⟩ := reg_prob M
  refine ⟨|C|, (eventually_gt_atTop 0).mono fun n hn => ?_⟩
  obtain ⟨E, hE, h1, h2⟩ := hC f g h (fun x hx => hM ⟨x, hx, rfl⟩) n hn
  refine ⟨E, hE, h1.trans ?_, h2⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc C/(n:ℝ)^3 ≤ |C|/(n:ℝ)^3 := by gcongr; exact le_abs_self C
    _ ≤ |C|/(n:ℝ)^2 := by gcongr; norm_num

end OracleCount.AlmostSure
