module

public import PriceLimit.OneList
import Mathlib.Tactic

/-! # Wild intervals (B3)

An interval of 4^i b cells is wild if the path moves in it by more than 4 log(e/τ) roots of its
length. Outside a set of small probability the wild intervals of all sizes contain together few
blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d : ℝ} {b I M i k n : ℕ}

/-- The k-th interval of 4^i b cells is wild. -/
def Wild (d : ℝ) (b i : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop := ∃ x, k*(4^i*b) ≤ x ∧
  x ≤ (k+1)*(4^i*b) ∧ 4*lgt (b*d)*√(4^i*b*d) < |path d g x - path d g (k*(4^i*b))|

theorem one_le_lgt {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 1 ≤ lgt τ := by
  unfold lgt; linarith [Real.log_nonpos h0 h1]

theorem exp_neg_lgt {τ : ℝ} (h0 : 0 < τ) : Real.exp (-lgt τ) = τ * Real.exp (-1) := by
  rw [lgt, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log h0]

theorem wild_measurable (d : ℝ) (b i k : ℕ) : MeasurableSet {g | Wild d b i g k} := by
  have : {g | Wild d b i g k} = ⋃ x ∈ Finset.Icc (k*(4^i*b)) ((k+1)*(4^i*b)),
      {g | 4*lgt (b*d)*√(4^i*b*d) < |path d g x - path d g (k*(4^i*b))|} := by
    ext g; simp only [Wild, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop, and_assoc]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((path_measurable d x).sub (path_measurable d _)))

/-- Wild intervals of a shifted path. -/
theorem wild_shft (d : ℝ) (b i k r : ℕ) (g : ℕ → ℝ) :
    Wild d b i (shft (r*(4^i*b)) g) k ↔ Wild d b i g (r+k) := by
  have h (x y : ℕ) : path d (shft (r*(4^i*b)) g) x - path d (shft (r*(4^i*b)) g) y =
      path d g (r*(4^i*b)+x) - path d g (r*(4^i*b)+y) := by
    rw [path_shft, path_shft]; ring
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨r*(4^i*b)+x, by rw [add_mul]; omega, ?_, ?_⟩
    · rw [show (r+k+1)*(4^i*b) = r*(4^i*b) + (k+1)*(4^i*b) by ring]; omega
    · rw [h] at h3; rwa [add_mul]
  · rintro ⟨x, h1, h2, h3⟩
    rw [add_mul] at h1 h3
    rw [show (r+k+1)*(4^i*b) = r*(4^i*b) + (k+1)*(4^i*b) by ring] at h2
    refine ⟨x - r*(4^i*b), by omega, by omega, ?_⟩
    rw [h, Nat.add_sub_cancel' (by omega)]
    exact h3

/-- Each interval is wild with small probability. -/
theorem wild_prob (hd : 0 < d) (hb : 0 < b) (h1 : b*d ≤ 1) (i k : ℕ) :
    gaussLaw.real {g | Wild d b i g k} ≤ 2*Real.exp (-(8*lgt (b*d)^2)) := by
  have hL := one_le_lgt (by positivity) h1
  have e : {g | Wild d b i g k} = shft (k*(4^i*b)) ⁻¹' {g | Wild d b i g 0} := by
    ext g; simp only [mem_preimage, mem_ofPred_eq, wild_shft, add_zero]
  rw [e, (shft_law _).measureReal_preimage (wild_measurable d b i 0).nullMeasurableSet]
  have hn : 0 < 4^i*b := by positivity
  refine (measureReal_mono fun g hg => ?_).trans ((path_max (y := 4*lgt (b*d)*√(4^i*b*d)) hd hn
    (by positivity)).trans (le_of_eq ?_))
  · obtain ⟨x, -, h2, h3⟩ := hg
    refine ⟨x, by simpa using h2, ?_⟩
    simpa [path] using h3
  · congr 2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring

open Classical in
/-- Number of blocks in the wild intervals inside one top interval, with multiplicity. -/
def wildN (d : ℝ) (b I : ℕ) (g : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (I+1),
  ∑ k ∈ Finset.range (4^(I-i)), {g | Wild d b i g k}.indicator (fun _ => (4:ℝ)^i) g

theorem wildN_measurable (d : ℝ) (b I : ℕ) : Measurable (wildN d b I) := by
  unfold wildN
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.indicator (wild_measurable d b i k)

theorem wildN_nonneg (d : ℝ) (b I : ℕ) (g : ℕ → ℝ) : 0 ≤ wildN d b I g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => by positivity) _

theorem wildN_le (d : ℝ) (b I : ℕ) (g : ℕ → ℝ) : wildN d b I g ≤ (I+1)*4^I := by
  have h : ∀ i ∈ Finset.range (I+1), ∑ k ∈ Finset.range (4^(I-i)),
      {g | Wild d b i g k}.indicator (fun _ => (4:ℝ)^i) g ≤ 4^I := fun i hi => by
    refine (Finset.sum_le_sum fun k _ => indicator_le_self' (fun _ _ => by positivity) g).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hi)]
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp

/-- The mean number. -/
theorem wildN_mean (hd : 0 < d) (hb : 0 < b) (h1 : b*d ≤ 1) :
    ∫ g, wildN d b I g ∂gaussLaw ≤ (I+1)*4^I*(2*Real.exp (-(8*lgt (b*d)^2))) := by
  unfold wildN
  have hi (i k : ℕ) : Integrable ({g | Wild d b i g k}.indicator fun _ => (4:ℝ)^i) gaussLaw :=
    (integrable_const _).indicator (wild_measurable d b i k)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  have h : ∀ i ∈ Finset.range (I+1), ∫ g, ∑ k ∈ Finset.range (4^(I-i)),
      {g | Wild d b i g k}.indicator (fun _ => (4:ℝ)^i) g ∂gaussLaw ≤
        4^I*(2*Real.exp (-(8*lgt (b*d)^2))) := fun i hi' => by
    rw [integral_finsetSum _ fun k _ => hi i k]
    calc _ ≤ ∑ _k ∈ Finset.range (4^(I-i)), 2*Real.exp (-(8*lgt (b*d)^2))*4^i := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [integral_indicator_const _ (wild_measurable d b i k), smul_eq_mul]
          gcongr
          exact wild_prob hd hb h1 i k
      _ = 4^(I-i)*4^i*(2*Real.exp (-(8*lgt (b*d)^2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ = _ := by
          rw [← pow_add, Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hi')]
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp; ring

/-- Only the increments inside the top interval matter. -/
theorem wildN_dep (d : ℝ) (b I : ℕ) : DependsOn (wildN d b I) (Iio (4^I*b)) := by
  intro g g' h
  unfold wildN
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  have hi' : i ≤ I := by simpa [Nat.lt_succ_iff] using hi
  have h1 : (k+1)*(4^i*b) ≤ 4^I*b := by
    calc _ ≤ 4^(I-i)*(4^i*b) := Nat.mul_le_mul_right _ (Finset.mem_range.1 hk)
      _ = 4^I*b := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
  have h2 (x : ℕ) (hx : x ≤ (k+1)*(4^i*b)) : path d g x = path d g' x := by
    unfold path
    rw [Finset.sum_congr rfl fun l hl => h l ((Finset.mem_range.1 hl).trans_le (hx.trans h1))]
  have h3 : Wild d b i g k ↔ Wild d b i g' k := by
    have h4 : k*(4^i*b) ≤ (k+1)*(4^i*b) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun hx => ?_
    rw [h2 x hx, h2 _ h4]
  by_cases h5 : Wild d b i g k
  · rw [indicator_of_mem h5, indicator_of_mem (h3.1 h5)]
  · rw [indicator_of_notMem h5, indicator_of_notMem (fun h6 => h5 (h3.2 h6))]

theorem sum_range_blocks (M c : ℕ) (f : ℕ → ℝ) : ∑ k ∈ Finset.range (M*c), f k =
    ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range c, f (j*c+k) := by
  induction M with
  | zero => simp
  | succ M ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

open Classical in
/-- The number for all top intervals. -/
theorem wild_sum (d : ℝ) (b I M : ℕ) (g : ℕ → ℝ) : ∑ i ∈ Finset.range (I+1),
    (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i =
      ∑ j ∈ Finset.range M, wildN d b I (shft (j*(4^I*b)) g) := by
  unfold wildN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ I := by simpa [Nat.lt_succ_iff] using hi
  have h1 : (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i =
      ∑ k ∈ Finset.range (M*4^(I-i)), {g | Wild d b i g k}.indicator (fun _ => (4:ℝ)^i) g := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by simp only [indicator, mem_ofPred_eq]
  rw [h1, sum_range_blocks]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h2 : j*(4^I*b) = j*4^(I-i)*(4^i*b) := by
    rw [show j*4^(I-i)*(4^i*b) = j*(4^(I-i)*4^i*b) by ring, ← pow_add, Nat.sub_add_cancel hi']
  simp only [indicator, mem_ofPred_eq, h2, wild_shft]

/-- The number of scales. -/
theorem scales_le (hd : 0 < d) (hb : 0 < b) (h2 : 4^I*b*d < 1) : (I+1 : ℝ) ≤ lgt (b*d) := by
  have h0 : 0 < b*d := by positivity
  have h3 : Real.log (4^I*(b*d)) < 0 := Real.log_neg (by positivity) (by linarith)
  rw [Real.log_mul (by positivity) h0.ne', Real.log_pow] at h3
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have h5 : (I:ℝ)*1 ≤ I*Real.log 4 := by gcongr
  unfold lgt; linarith

theorem small_exp {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    8*lgt τ*Real.exp (-(8*lgt τ^2)) ≤ τ^2 := by
  have hL := one_le_lgt h0.le h1
  set L := lgt τ with hLd
  have e1 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have e2 : Real.exp (-(8*L^2)) ≤ Real.exp (-(8*L)) := by gcongr; nlinarith
  have e3 : Real.exp (-(2*L)) ≤ τ^2 := by
    rw [show -(2*L) = -L + -L by ring, Real.exp_add, hLd, exp_neg_lgt h0]
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h3 : τ*Real.exp (-1) ≤ τ := mul_le_of_le_one_right h0.le this
    have h4 : 0 ≤ τ*Real.exp (-1) := by positivity
    nlinarith
  have e4 : 8*Real.exp (-(5*L)) ≤ 1 := by
    have h3 : Real.exp (-(5*L)) ≤ (Real.exp 5)⁻¹ := by rw [← Real.exp_neg]; gcongr; linarith
    have h4 : 8 ≤ Real.exp 5 := by
      have h5 := Real.add_one_le_exp (5/2:ℝ)
      have h6 : Real.exp (5/2) * Real.exp (5/2) = Real.exp 5 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h7 : (Real.exp 5)⁻¹ ≤ 8⁻¹ := by gcongr
    linarith
  calc _ ≤ 8*Real.exp L*Real.exp (-(8*L)) := by gcongr
    _ = 8*Real.exp (-(5*L))*Real.exp (-(2*L)) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ 1*τ^2 := by gcongr
    _ = _ := one_mul _

open Classical in
/-- **B3: wild intervals contain few blocks.** -/
theorem wild_le (hd : 0 < d) (hb : 0 < b) (hM : 0 < M)
    (_h1 : 1/4 ≤ 4^I*b*d) (h2 : 4^I*b*d < 1) :
    gaussLaw.real {g | (M*4^I*b:ℕ)*d*(b*d) < ∑ i ∈ Finset.range (I+1),
      (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i} ≤
        2*Real.exp (-((M*4^I*b:ℕ)*d*(b*d)^2/(2*lgt (b*d)))) := by
  simp only [wild_sum]
  have h0 : 0 < b*d := by positivity
  have h4I : (1:ℝ) ≤ 4^I := one_le_pow₀ (by norm_num)
  have h3 : b*d ≤ 1 := by nlinarith
  have hI := scales_le hd hb h2
  have hL := one_le_lgt h0.le h3
  have hmean := wildN_mean (I := I) hd hb h3
  have hsm := small_exp h0 h3
  have hl : ((M*4^I*b:ℕ):ℝ)*d = M*4^I*(b*d) := by push_cast; ring
  rw [hl]
  set τ : ℝ := b*d
  set L := lgt τ
  have hL0 : 0 < L := by linarith
  have hM0 : (0:ℝ) < M := Nat.cast_pos.2 hM
  have h4τ : 4^I*τ ≤ 1 := by simp only [τ]; linarith
  have hB (g : ℕ → ℝ) (_y : ℝ) : wildN d b I g ≤ L/τ := by
    refine (wildN_le d b I g).trans ?_
    rw [le_div_iff₀ h0]
    calc _ = (I+1)*(4^I*τ) := by ring
      _ ≤ L*1 := by gcongr
      _ = L := mul_one L
  have key := one_list (b := 4^I*b) (B := L/τ) (θ := τ/L) (H := M*4^I*τ*τ^2/(2*L))
    (X := fun g _ => wildN d b I g) (z := fun _ _ => 0)
    ((wildN_measurable d b I).comp measurable_fst) (fun _ => wildN_dep d b I)
    (fun g _ => wildN_nonneg d b I g) hB (fun _ => measurable_const) (fun _ _ _ _ => rfl)
    (by positivity) (le_of_eq (by field_simp)) (by positivity) (Finset.range M)
  refine (measureReal_mono fun g hg => ?_).trans key
  have hg' : M*4^I*τ*τ < ∑ j ∈ Finset.range M, wildN d b I (shft (j*(4^I*b)) g) := hg
  simp only [mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  set U := ∫ g, wildN d b I g ∂gaussLaw
  have hU : U ≤ 4^I*τ^2/4 := by
    calc U ≤ _ := hmean
      _ ≤ L*4^I*(2*Real.exp (-(8*L^2))) := by gcongr
      _ = 4^I*(8*L*Real.exp (-(8*L^2)))/4 := by ring
      _ ≤ _ := by gcongr
  have hU2 : M*U ≤ M*4^I*τ*τ/4 := by
    calc _ ≤ M*(4^I*τ^2/4) := by gcongr
      _ = _ := by ring
  have e1 : τ/L*(L/τ) = 1 := by field_simp
  have e2 : M*4^I*τ*τ^2/(2*L)/(τ/L) = M*4^I*τ*τ/2 := by field_simp
  rw [e1, e2, one_mul]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end OracleCount.PriceLimit
