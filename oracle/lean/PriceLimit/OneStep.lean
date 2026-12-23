module

public import PriceLimit.Walk
public import PriceLimit.Sure
import Mathlib.Tactic

/-! # Lemma C: one step from the scale qbd to the scale bd

`split` is the local time on blocks of b cells inside a block of qb cells. Its mean is the local
time on the large block (`split_mean`), and it satisfies the conditions of Lemma B (`local_split`).
`step_det` goes from the levels of Lemma B back to the curve. `step_scale` is the step. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d δ A A₀ Λ r : ℝ} {b q m K : ℕ}

/-! ### The functional -/

/-- Local time on q blocks of b cells, from the height z. -/
def split (d : ℝ) (b q : ℕ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range q, √(b*d) * hat ((z + path d g (i*b)) / √(b*d))

theorem root_mul (d : ℝ) (b q : ℕ) : √((q*b:ℕ)*d) = √q * √(b*d) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q)]; push_cast; ring_nf

theorem split_meas (d : ℝ) (b q : ℕ) : Measurable (Function.uncurry (split d b q)) := by
  unfold split Function.uncurry
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (hat_continuous.measurable.comp ((measurable_snd.add
    ((path_measurable d (i*b)).comp measurable_fst)).div_const _)).const_mul _

theorem split_mean (hd : 0 < d) (hb : 0 < b) (q : ℕ) (z : ℝ) :
    ∫ g, split d b q g z ∂gaussLaw = √((q*b:ℕ)*d) * hat (z/√((q*b:ℕ)*d)) := by
  unfold split
  rw [integral_finsetSum _ fun i _ => ?_, hat_walk hd hb q z]
  · push_cast; rfl
  · refine Integrable.const_mul ?_ _
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun g => ?_)
    · exact (hat_continuous.measurable.comp ((measurable_const.add
        (path_measurable d (i*b))).div_const _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hat_nonneg _)]; exact hat_le_one _

theorem lgt_pos {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : 1 ≤ lgt τ := by
  have := Real.log_nonpos h0.le h1; unfold lgt; linarith

/-- The conditions of Lemma B. -/
theorem local_split (hd : 0 < d) (hb : 0 < b) (hq : 0 < q) (h1 : (q*b:ℕ)*d ≤ 1) :
    Local d (q*b) (2*√q) (split d b q) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.2 hq1
  have hw : 0 < √(b*d) := by positivity
  have hqb : (0:ℝ) < (q*b:ℕ)*d := by positivity
  have hT : 0 < √((q*b:ℕ)*d) := by positivity
  have hs : (q:ℝ)*√(b*d) = √q*√((q*b:ℕ)*d) := by
    rw [root_mul, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  -- a common bound for the terms
  have key (g : ℕ → ℝ) (z c : ℝ)
      (h : ∀ i < q, hat ((z + path d g (i*b)) / √(b*d)) ≤ c) :
      split d b q g z ≤ √q*√((q*b:ℕ)*d)*c := by
    rw [← hs]
    refine (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i (Finset.mem_range.1 hi)) hw.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine ⟨split_meas d b q, fun z g g' h => ?_, fun g z => ?_, fun g z => ?_, fun z => ?_,
    fun g z h2 h3 => ?_⟩
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : i*b ≤ q*b := Nat.mul_le_mul_right b (Finset.mem_range.1 hi).le
    rw [path, path, Finset.sum_congr rfl fun l hl => h l ((Finset.mem_range.1 hl).trans_le h2)]
  · exact Finset.sum_nonneg fun i _ => mul_nonneg hw.le (hat_nonneg _)
  · refine (key g z 1 fun i _ => hat_le_one _).trans ?_
    have : 0 ≤ √(q:ℝ)*√((q*b:ℕ)*d) := by positivity
    linarith
  · rw [split_mean hd hb]
    have h2 := hat_le (z/√((q*b:ℕ)*d))
    rw [abs_div, abs_of_pos hT] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hT.le
    refine h3.trans ?_
    have h4 : 0 ≤ 2*√((q*b:ℕ)*d)*Real.exp (-(|z|/√((q*b:ℕ)*d))) := by positivity
    calc _ = 1*(2*√((q*b:ℕ)*d)*Real.exp (-(|z|/√((q*b:ℕ)*d)))) := by ring
      _ ≤ √q*(2*√((q*b:ℕ)*d)*Real.exp (-(|z|/√((q*b:ℕ)*d)))) := by gcongr
      _ = _ := by ring
  · set a := 4*lgt ((q*b:ℕ)*d) with ha
    have ha0 : 0 ≤ a := by have := lgt_pos hqb h1; linarith
    refine (key g z (2*Real.exp (-a)) fun i hi => ?_).trans (le_of_eq (by ring))
    refine (hat_le _).trans ?_
    gcongr
    have h4 := h3 (i*b) (Nat.mul_le_mul_right b hi.le)
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    have h5 : |z| ≤ |z + path d g (i*b)| + |path d g (i*b)| := by
      have := abs_sub (z + path d g (i*b)) (path d g (i*b))
      simpa using this
    have h6 : √(b*d) ≤ √((q*b:ℕ)*d) := by
      rw [root_mul]; exact le_mul_of_one_le_left hw.le hr1
    have h7 := mul_le_mul_of_nonneg_left h6 ha0
    linarith

/-! ### From the levels to the curve -/

theorem sum_blocks (f : ℕ → ℝ) (K q : ℕ) :
    ∑ n ∈ Finset.range (K*q), f n = ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range q, f (k*q+i) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

theorem hat_close {x y c : ℝ} (h : |x-y| ≤ c) (hc : c ≤ 1) :
    |hat x - hat y| ≤ 4.5*c*Real.exp (-|x|) := by
  have h1 : Real.exp (1/2 + |x-y|) ≤ 4.5 := by
    have h2 : Real.exp (1/2 + |x-y|) ≤ Real.exp (3/2) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (3/2) * Real.exp (3/2) = Real.exp 1 ^ 3 := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]; norm_num
    have h4 : Real.exp 1 ^ 3 ≤ 2.7182818286^3 := by gcongr; exact Real.exp_one_lt_d9.le
    have h5 := Real.exp_pos (3/2)
    refine h2.trans ?_
    by_contra h6
    nlinarith [not_le.1 h6]
  refine (hat_lip x y).trans ?_
  have h7 : 0 ≤ c := (abs_nonneg _).trans h
  calc _ ≤ c*4.5*Real.exp (-|x|) := by gcongr
    _ = _ := by ring

/-- The step for one curve. The set G and the levels v come from Lemma B, and A is a bound for the
local time on the small scale. -/
theorem step_det (hd : 0 < d) (hb : 0 < b) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : 2*δ*√q ≤ 1)
    {W u v : ℕ → ℝ} {G : Finset ℕ} (hG : G ⊆ Finset.range K)
    (hbad : ((Finset.range K \ G).card : ℝ) ≤ Λ*((K*(q*b):ℕ)*d)/δ^2)
    (hv : ∀ k ∈ G, ∀ x, k*(q*b) ≤ x → x ≤ (k+1)*(q*b) → |u x - v k| ≤ 2*δ*√((q*b:ℕ)*d))
    (hT : ∀ y, locT d (q*b) (K*(q*b)) (fun x => W x - u x - y) ≤ A₀*((K*(q*b):ℕ)*d))
    (hS : ∀ y, locT d b (K*(q*b)) (fun x => W x - u x - y) ≤ A*((K*(q*b):ℕ)*d))
    (hX : |∑ k ∈ G, (∑ i ∈ Finset.range q, √(b*d)*hat ((W (k*(q*b)+i*b) - v k)/√(b*d)) -
      √((q*b:ℕ)*d)*hat ((W (k*(q*b)) - v k)/√((q*b:ℕ)*d)))| ≤ r*((K*(q*b):ℕ)*d)) :
    |locT d b (K*(q*b)) (fun x => W x - u x) - locT d (q*b) (K*(q*b)) (fun x => W x - u x)| ≤
      (r + 225*δ*√q*A + 225*δ*A₀ + √q*√((q*b:ℕ)*d)*Λ/δ^2)*((K*(q*b):ℕ)*d) := by
  classical
  have hw : 0 < √(b*d) := by positivity
  have hTT := root_mul d b q
  set w := √(b*d) with hwdef
  set T := √((q*b:ℕ)*d) with hTdef
  set l := ((K*(q*b):ℕ):ℝ)*d with hl
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.2 hq1
  have hT0 : 0 < T := by rw [hTT]; positivity
  have hqw : (q:ℝ)*w = √q*T := by
    rw [hTT, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  let e (x : ℕ) : ℝ := W x - u x
  let F (k : ℕ) : ℝ := ∑ i ∈ Finset.range q, w*hat (e (k*(q*b)+i*b)/w)
  let F' (k : ℕ) : ℝ := ∑ i ∈ Finset.range q, w*hat ((W (k*(q*b)+i*b) - v k)/w)
  let H (k : ℕ) : ℝ := T*hat (e (k*(q*b))/T)
  let H' (k : ℕ) : ℝ := T*hat ((W (k*(q*b)) - v k)/T)
  have hKb : K*(q*b)/b = K*q := by rw [← mul_assoc, Nat.mul_div_cancel _ hb]
  have hKqb : K*(q*b)/(q*b) = K := Nat.mul_div_cancel _ (by positivity)
  have e1 : locT d b (K*(q*b)) (fun x => W x - u x) = ∑ k ∈ Finset.range K, F k := by
    rw [locT, hKb, sum_blocks]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show (k*q+i)*b = k*(q*b)+i*b by ring]
  have e2 : locT d (q*b) (K*(q*b)) (fun x => W x - u x) = ∑ k ∈ Finset.range K, H k := by
    rw [locT, hKqb]
  -- the exponential sums
  have s1 : ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range q, Real.exp (-(|e (k*(q*b)+i*b)|/w)) ≤
      25*A*l/w := by
    have h := exp_sum_le hd hb hS
    rw [hKb, sum_blocks] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => ?_)) h
    rw [show (k*q+i)*b = k*(q*b)+i*b by ring]
  have s2 : ∑ k ∈ Finset.range K, Real.exp (-(|e (k*(q*b))|/T)) ≤ 25*A₀*l/T := by
    have h := exp_sum_le hd (by positivity : 0 < q*b) hT
    rwa [hKqb] at h
  have t1 : |∑ k ∈ G, (F k - F' k)| ≤ 225*δ*√q*A*l := by
    calc _ ≤ ∑ k ∈ G, |F k - F' k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ G, ∑ i ∈ Finset.range q,
          w*(4.5*(2*δ*√q)*Real.exp (-(|e (k*(q*b)+i*b)|/w))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [F, F']
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [← mul_sub, abs_mul, abs_of_pos hw]
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        have h1 : i*b ≤ q*b := Nat.mul_le_mul_right b (Finset.mem_range.1 hi).le
        have h2 := hv k hk (k*(q*b)+i*b) (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)
        have h3 := hat_close (x := e (k*(q*b)+i*b)/w) (y := (W (k*(q*b)+i*b) - v k)/w)
          (c := 2*δ*√q) ?_ hδ1
        · rwa [abs_div, abs_of_pos hw] at h3
        · rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
          have h4 : e (k*(q*b)+i*b) - (W (k*(q*b)+i*b) - v k) = -(u (k*(q*b)+i*b) - v k) := by
            simp only [e]; ring
          rw [h4, abs_neg]
          exact h2.trans (le_of_eq (by rw [hTT]; ring))
      _ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range q,
          w*(4.5*(2*δ*√q)*Real.exp (-(|e (k*(q*b)+i*b)|/w))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
      _ = 9*δ*√q*w*∑ k ∈ Finset.range K, ∑ i ∈ Finset.range q,
          Real.exp (-(|e (k*(q*b)+i*b)|/w)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 9*δ*√q*w*(25*A*l/w) := by gcongr
      _ = _ := by field_simp; ring
  have t2 : |∑ k ∈ G, (H k - H' k)| ≤ 225*δ*A₀*l := by
    calc _ ≤ ∑ k ∈ G, |H k - H' k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ G, T*(4.5*(2*δ)*Real.exp (-(|e (k*(q*b))|/T))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [H, H']
        rw [← mul_sub, abs_mul, abs_of_pos hT0]
        refine mul_le_mul_of_nonneg_left ?_ hT0.le
        have h2 := hv k hk (k*(q*b)) le_rfl (by rw [Nat.succ_mul]; omega)
        have h3 := hat_close (x := e (k*(q*b))/T) (y := (W (k*(q*b)) - v k)/T)
          (c := 2*δ) ?_ (by nlinarith)
        · rwa [abs_div, abs_of_pos hT0] at h3
        · rw [← sub_div, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
          have h4 : e (k*(q*b)) - (W (k*(q*b)) - v k) = -(u (k*(q*b)) - v k) := by
            simp only [e]; ring
          rwa [h4, abs_neg]
      _ ≤ ∑ k ∈ Finset.range K, T*(4.5*(2*δ)*Real.exp (-(|e (k*(q*b))|/T))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => by positivity
      _ = 9*δ*T*∑ k ∈ Finset.range K, Real.exp (-(|e (k*(q*b))|/T)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 9*δ*T*(25*A₀*l/T) := by gcongr
      _ = _ := by field_simp; ring
  have t3 : |∑ k ∈ Finset.range K \ G, (F k - H k)| ≤ √q*T*Λ/δ^2*l := by
    calc _ ≤ ∑ k ∈ Finset.range K \ G, |F k - H k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K \ G, √q*T := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : 0 ≤ F k := Finset.sum_nonneg fun i _ => mul_nonneg hw.le (hat_nonneg _)
        have h2 : 0 ≤ H k := mul_nonneg hT0.le (hat_nonneg _)
        have h3 : F k ≤ √q*T := by
          rw [← hqw]
          refine (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hat_le_one _) hw.le).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have h4 : H k ≤ √q*T := by
          have h5 : H k ≤ T*1 := mul_le_mul_of_nonneg_left (hat_le_one _) hT0.le
          nlinarith
        rw [abs_le]; constructor <;> linarith
      _ = ((Finset.range K \ G).card : ℝ)*(√q*T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Λ*l/δ^2*(√q*T) := by gcongr
      _ = _ := by ring
  have hsum : ∑ k ∈ Finset.range K, F k - ∑ k ∈ Finset.range K, H k =
      ∑ k ∈ G, (F' k - H' k) + ∑ k ∈ G, (F k - F' k) - ∑ k ∈ G, (H k - H' k) +
        ∑ k ∈ Finset.range K \ G, (F k - H k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hG, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, hsum]
  have k1 := abs_le.1 hX
  have k2 := abs_le.1 t1
  have k3 := abs_le.1 t2
  have k4 := abs_le.1 t3
  rw [abs_le]
  constructor
  · linarith [k1.1, k2.1, k3.2, k4.1]
  · linarith [k1.2, k2.2, k3.1, k4.2]

/-! ### The step -/

theorem Curve.add {u : ℕ → ℝ} (h : Curve d Λ m u) (y : ℝ) : Curve d Λ m fun x => u x + y := by
  unfold Curve ene at *
  simpa only [add_sub_add_right_eq_sub] using h

theorem locT_le (hd : 0 < d) (hb : 0 < b) (e : ℕ → ℝ) : locT d b m e ≤ m*d/√(b*d) := by
  have hw : 0 < √(b*d) := by positivity
  have h1 : ((m/b:ℕ):ℝ) * b ≤ m := by exact_mod_cast Nat.div_mul_le_self m b
  calc _ ≤ ∑ _i ∈ Finset.range (m/b), √(b*d)*1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hat_le_one _) hw.le
    _ = (m/b:ℕ)*√(b*d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      rw [le_div_iff₀ hw, mul_assoc, Real.mul_self_sqrt (by positivity)]
      nlinarith

theorem locT_nonneg (d : ℝ) (b m : ℕ) (e : ℕ → ℝ) : 0 ≤ locT d b m e :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hat_nonneg _)

/-- L is smaller than any power. -/
theorem lgt_le {τ : ℝ} (h0 : 0 < τ) : lgt τ ≤ 120*τ^(-(1/120):ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h0 (-(1/120):ℝ))
  rw [Real.log_rpow h0] at h1
  unfold lgt; linarith

/-- The error in Lemma B with δ = τ^(1/20), and the condition (iii). -/
theorem rate_le {τ B : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (hΛ : 1 ≤ Λ) (hA : 1 ≤ A₀) (hB : 0 ≤ B) :
    rate Λ A₀ B τ (τ^(1/20:ℝ)) ≤ 11520002*Λ*A₀*B*τ^(1/20:ℝ) ∧
      5*Λ*lgt τ^3*τ^(1/6:ℝ)*(τ^(1/20:ℝ))^(-(2/3):ℝ) ≤ 8640000*Λ*τ^(1/20:ℝ) := by
  have hL := lgt_le h0
  have hL0 : 0 ≤ lgt τ := by linarith [lgt_pos h0 h1]
  have p2 : lgt τ^2 ≤ 14400*τ^(-(1/60):ℝ) := by
    calc _ ≤ (120*τ^(-(1/120):ℝ))^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (τ^(-(1/120):ℝ)), ← Real.rpow_mul h0.le]
        norm_num
  have p3 : lgt τ^3 ≤ 1728000*τ^(-(1/40):ℝ) := by
    calc _ ≤ (120*τ^(-(1/120):ℝ))^3 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (τ^(-(1/120):ℝ)), ← Real.rpow_mul h0.le]
        norm_num
  constructor
  · have e1 : τ^(1/12:ℝ)*(τ^(1/20:ℝ))^(-(1/3):ℝ) = τ^(1/15:ℝ) := by
      rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]; norm_num
    have e2 : τ^(-(1/60):ℝ)*τ^(1/15:ℝ) = τ^(1/20:ℝ) := by rw [← Real.rpow_add h0]; norm_num
    have e3 : τ^(3/2:ℝ) ≤ τ^(1/20:ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
    have e4 : 0 < τ^(1/20:ℝ) := by positivity
    have hΛA : 1 ≤ Λ*A₀ := by nlinarith
    unfold rate
    calc 800*Λ*A₀*B*lgt τ^2*τ^(1/12:ℝ)*(τ^(1/20:ℝ))^(-(1/3):ℝ) + 2*B*τ^(3/2:ℝ) =
        800*Λ*A₀*B*lgt τ^2*τ^(1/15:ℝ) + 2*B*τ^(3/2:ℝ) := by rw [← e1]; ring
      _ ≤ 800*Λ*A₀*B*(14400*τ^(-(1/60):ℝ))*τ^(1/15:ℝ) + 2*B*τ^(1/20:ℝ) := by gcongr
      _ = 11520000*Λ*A₀*B*τ^(1/20:ℝ) + 1*(2*B*τ^(1/20:ℝ)) := by rw [← e2]; ring
      _ ≤ 11520000*Λ*A₀*B*τ^(1/20:ℝ) + Λ*A₀*(2*B*τ^(1/20:ℝ)) := by gcongr
      _ = _ := by ring
  · have e1 : τ^(1/6:ℝ)*(τ^(1/20:ℝ))^(-(2/3):ℝ) = τ^(2/15:ℝ) := by
      rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]; norm_num
    have e2 : τ^(-(1/40):ℝ)*τ^(2/15:ℝ) = τ^(13/120:ℝ) := by rw [← Real.rpow_add h0]; norm_num
    have e3 : τ^(13/120:ℝ) ≤ τ^(1/20:ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
    calc _ = 5*Λ*lgt τ^3*τ^(2/15:ℝ) := by rw [← e1]; ring
      _ ≤ 5*Λ*(1728000*τ^(-(1/40):ℝ))*τ^(2/15:ℝ) := by gcongr
      _ = 8640000*Λ*τ^(13/120:ℝ) := by rw [← e2]; ring
      _ ≤ _ := by gcongr

/-- The probability in Lemma B. -/
def failP (d τ l : ℝ) : ℝ := 2*Real.exp (-(l*d)) + 2*Real.exp (-(l*d*τ^2/(2*lgt τ)))

/-- A bound that improves itself. -/
theorem sup_absorb {S : Set ℝ} (hb : BddAbove S) {a : ℝ}
    (h : ∀ B, (∀ x ∈ S, x ≤ B) → ∀ x ∈ S, x ≤ a + B/2) : ∀ x ∈ S, x ≤ 2*a := by
  intro x hx
  have h1 : sSup S ≤ a + sSup S/2 := csSup_le ⟨x, hx⟩ (h _ fun y hy => le_csSup hb hy)
  linarith [le_csSup hb hx]

/-- The four errors of `step_det` together. -/
theorem step_sum {T s : ℝ} (hq : 1 ≤ q) (hΛ : 1 ≤ Λ) (hA : 1 ≤ A₀) (hA' : 0 ≤ A) (hδ : 0 < δ)
    (hr : r ≤ 11520002*Λ*A₀*(2*√q)*δ) (hT : T/δ^2 ≤ δ) (hs : s = 23040230*Λ*q) :
    r + 225*δ*√q*A + 225*δ*A₀ + √q*T*Λ/δ^2 ≤ s*A₀*δ + 225*δ*q*A := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.2 hq1
  have hsq : √(q:ℝ) ≤ q := by
    have := Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q); nlinarith
  have hΛq : 1 ≤ Λ*q := by nlinarith
  have b1 : r ≤ 23040004*(Λ*q)*A₀*δ := by
    refine hr.trans ?_
    calc _ = 23040004*(Λ*√q)*A₀*δ := by ring
      _ ≤ _ := by gcongr
  have b2 : 225*δ*√q*A ≤ 225*δ*q*A := by gcongr
  have b3 : 225*δ*A₀*1 ≤ 225*δ*A₀*(Λ*q) := by gcongr
  have b4 : √q*T*Λ/δ^2 ≤ (Λ*q)*A₀*δ := by
    have h1 : √q*Λ ≤ q*Λ*A₀ := by
      calc √q*Λ = √q*Λ*1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    calc _ = √q*Λ*(T/δ^2) := by ring
      _ ≤ √q*Λ*δ := by gcongr
      _ ≤ q*Λ*A₀*δ := by gcongr
      _ = _ := by ring
  rw [hs]; linarith

/-- **One step of the chain.** The constants depend on Λ and q only. -/
theorem step_scale (hΛ : 1 ≤ Λ) (hB : LemB Λ) (hq : 2 ≤ q) : ∃ τq C : ℝ, 0 < τq ∧ τq ≤ 1 ∧ 0 < C ∧
    ∀ (A₀ d : ℝ) (b I M : ℕ), 1 ≤ A₀ → 0 < d → 0 < b → 0 < M → 1/4 ≤ 4^I*(q*b:ℕ)*d →
      4^I*(q*b:ℕ)*d < 1 → (q*b:ℕ)*d ≤ τq →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
        gaussLaw.real E ≤ failP d ((q*b:ℕ)*d) (M*4^I*(q*b):ℕ) ∧
        ∀ g, g ∉ E → (∀ u, Curve d Λ (M*4^I*(q*b)) u → ∀ i ≤ I,
            locT d (4^i*(q*b)) (M*4^I*(q*b)) (fun x => path d g x - u x) ≤
              A₀*((M*4^I*(q*b):ℕ)*d)) →
          ∀ u, Curve d Λ (M*4^I*(q*b)) u →
            |locT d b (M*4^I*(q*b)) (fun x => path d g x - u x) -
              locT d (q*b) (M*4^I*(q*b)) (fun x => path d g x - u x)| ≤
                C*A₀*((q*b:ℕ)*d)^(1/20:ℝ)*((M*4^I*(q*b):ℕ)*d) := by
  have hq0 : 0 < q := by omega
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
  have hs1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.2 hq1
  have hsq : √(q:ℝ) ≤ q := by
    have := Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q); nlinarith
  have hΛ0 : 0 < Λ := by linarith
  set c := 1/(8640000*Λ*q) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c*(8640000*Λ*q) = 1 := by rw [hc]; field_simp
  have hΛq : 1 ≤ Λ*q := by nlinarith
  have hcs : c ≤ 1/8640000 := by nlinarith
  set k := 23040230*Λ*q with hk
  have hk0 : 0 < k := by positivity
  refine ⟨c^20, k + 450*q*(1+k), by positivity, pow_le_one₀ hc0.le (by linarith), by positivity,
    fun A₀ d b I M hA hd hb hM h1 h2 hτ => ?_⟩
  set τ := ((q*b:ℕ):ℝ)*d with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := hτ.trans (pow_le_one₀ hc0.le (by linarith))
  set δ := τ^(1/20:ℝ) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδc : δ ≤ c := by
    calc δ ≤ (c^20)^(1/20:ℝ) := Real.rpow_le_rpow hτ0.le hτ (by norm_num)
      _ = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hδk : δ*(8640000*Λ*q) ≤ 1 := by rw [← hc1]; gcongr
  have hτδ : τ ≤ δ := by
    calc τ = τ^(1:ℝ) := (Real.rpow_one τ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
  have hqb : 0 < q*b := by positivity
  obtain ⟨r1, r2⟩ := rate_le (B := 2*√q) hτ0 hτ1 hΛ hA (by positivity)
  have h3 : 5*Λ*lgt τ^3*τ^(1/6:ℝ)*δ^(-(2/3):ℝ) ≤ 1 := by
    refine r2.trans ?_
    have : 8640000*Λ*δ*1 ≤ 8640000*Λ*δ*q := by gcongr
    linarith
  obtain ⟨G, v, hGv, hE⟩ := hB d δ (q*b) I M hd hqb hM h1 h2 hτδ (by linarith) h3
  obtain ⟨E, hEm, hEp, hEg⟩ := hE A₀ (2*√q) (split d b q) hA (by linarith)
    (local_split hd hb hq0 hτ1)
  refine ⟨E, hEm, hEp, fun g hg hT => ?_⟩
  set m := M*4^I*(q*b) with hm
  set l := (m:ℝ)*d with hl
  have hl0 : 0 < l := by positivity
  set W := path d g with hW
  have hroot : √τ/δ^2 ≤ δ := by
    have e1 : √τ/δ^2 = τ^(2/5:ℝ) := by
      rw [Real.sqrt_eq_rpow, hδdef, ← Real.rpow_natCast (τ^(1/20:ℝ)), ← Real.rpow_mul hτ0.le,
        ← Real.rpow_sub hτ0]; norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
  have hqδ : 2*δ*√q ≤ 1 := by
    have h4 : δ*√q ≤ δ*(8640000*Λ*q) := by gcongr; nlinarith
    linarith [mul_le_mul_of_nonneg_left hΛq hδ0.le, mul_nonneg hδ0.le (Real.sqrt_nonneg q),
      mul_le_mul_of_nonneg_left (show 2*√(q:ℝ) ≤ 8640000*Λ*q by nlinarith) hδ0.le]
  -- the step, with any bound A for the small scale
  have hstep (A : ℝ) (hA1 : ∀ u, Curve d Λ m u → locT d b m (fun x => W x - u x) ≤ A*l)
      (u : ℕ → ℝ) (hu : Curve d Λ m u) :
      |locT d b m (fun x => W x - u x) - locT d (q*b) m (fun x => W x - u x)| ≤
        (k*A₀*δ + 225*δ*q*A)*l := by
    obtain ⟨g1, g2, g3⟩ := hGv W u hu
    have h5 (y : ℝ) (x : ℕ) : W x - u x - y = W x - (u x + y) := by ring
    have t1 (y : ℝ) : locT d (q*b) m (fun x => W x - u x - y) ≤ A₀*l := by
      simpa only [h5, pow_zero, one_mul] using hT _ (hu.add y) 0 (Nat.zero_le _)
    have t2 (y : ℝ) : locT d b m (fun x => W x - u x - y) ≤ A*l := by
      simpa only [h5] using hA1 _ (hu.add y)
    have h7 := hEg g hg hT u hu
    have h8 : ∀ k, split d b q (shft (k*(q*b)) g) (W (k*(q*b)) - v W u k) =
        ∑ i ∈ Finset.range q, √(b*d)*hat ((W (k*(q*b)+i*b) - v W u k)/√(b*d)) := fun k => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW, path_shft]
      congr 3; ring
    simp only [split_mean hd hb, ← hW, h8] at h7
    have h6 := step_det hd hb hq0 hδ0 hqδ g1 g2 g3 t1 t2 h7
    have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((locT_nonneg _ _ _ _).trans (hA1 u hu)) hl0
    exact h6.trans (mul_le_mul_of_nonneg_right
      (step_sum hq0 hΛ hA hA0 hδ0 r1 hroot hk) hl0.le)
  have h9 : 225*δ*q ≤ 1/2 := by
    have : δ*(8640000*1*q) ≤ δ*(8640000*Λ*q) := by gcongr
    linarith
  -- a first bound for the small scale
  have hA2 : ∀ u, Curve d Λ m u → locT d b m (fun x => W x - u x) ≤ 2*(1+k)*A₀*l := by
    intro u hu
    have h10 := sup_absorb (a := (1+k)*A₀*l)
      (S := (fun u => locT d b m (fun x => W x - u x)) '' {u | Curve d Λ m u})
      ⟨l/√(b*d), by rintro _ ⟨u, -, rfl⟩; exact locT_le hd hb _⟩ ?_ _ ⟨u, hu, rfl⟩
    · linarith
    rintro B hB _ ⟨u, hu, rfl⟩
    have h11 (u : ℕ → ℝ) (hu : Curve d Λ m u) :
        locT d b m (fun x => W x - u x) ≤ B/l*l := by
      rw [div_mul_cancel₀ _ hl0.ne']; exact hB _ ⟨u, hu, rfl⟩
    have h12 := (abs_le.1 (hstep (B/l) h11 u hu)).2
    have h13 := hT u hu 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h13
    have hB0 : 0 ≤ B := (locT_nonneg _ _ _ _).trans (hB _ ⟨u, hu, rfl⟩)
    have h14 : (k*A₀*δ + 225*δ*q*(B/l))*l = k*A₀*l*δ + 225*δ*q*B := by field_simp
    have h15 : k*A₀*l*δ ≤ k*A₀*l*1 := by gcongr; linarith
    have h16 := mul_le_mul_of_nonneg_right h9 hB0
    simp only
    rw [h14] at h12
    linarith
  intro u hu
  refine (hstep _ hA2 u hu).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) hl0.le)
  ring

end OracleCount.PriceLimit
