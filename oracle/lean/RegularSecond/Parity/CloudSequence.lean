module

public import RegularSecond.Sharp.Layout

/-! # Sample sizes and masses for the parity example

The fourth root of each sample size is even. Each new mass is small
relative to the previous one, but large relative to the bin error of
all the earlier stages. A growing sequence of moment orders enforces
all the log moments of order strictly below 1/2. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity

def weight (n : ℕ) := log (log (n:ℝ)) / √(log (n:ℝ))

theorem weight_moment {θ : ℝ} (hθ : θ < 1/2) :
    Tendsto (fun n : ℕ => weight n * log (n:ℝ) ^ θ) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show 0 < 1/2-θ by linarith)).tendsto_div_nhds_zero
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (h.comp ht).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp,weight]
  rw [rpow_sub hn,sqrt_eq_rpow]
  have hp := rpow_pos_of_pos hn θ
  field_simp

theorem weight_zero : Tendsto weight atTop (𝓝 0) := by
  simpa using weight_moment (show (0:ℝ) < 1/2 by norm_num)

theorem weight_dominates {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(1/4):ℝ) * C ≤ weight n / 10000 := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (1/2)
    (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const
        (show (0:ℝ) < 1 / (10000*C) by positivity)
  filter_upwards [h,ht.eventually_gt_atTop 0,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hl hll hn0
  change 1 ≤ log (log (n:ℝ)) at hll
  change log (n:ℝ) ^ (1/2:ℝ) / (n:ℝ) ^ (1/4:ℝ) ≤ _ at hn
  rw [← sqrt_eq_rpow] at hn
  rw [weight,rpow_neg (by positivity)]
  field_simp at hn ⊢
  nlinarith [show 0 < (n:ℝ) ^ (1/4:ℝ) by positivity]

def order (i : ℕ) : ℝ := 1/2 - 1 / ((i:ℝ) + 1)

structure Step (i m n : ℕ) : Prop where
  even : ∃ l : ℕ, n = (2*l)^4
  grow : 2*m < n
  log_big : 1 < log (n:ℝ)
  small : weight n ≤ 1/4
  ratio : 0 < weight m → weight n ≤ weight m / 20000
  moment : weight n * log (n:ℝ) ^ order i ≤ (1/2:ℝ)^i
  earlier : (n:ℝ) ^ (-(1/4):ℝ) * (720 * ((i:ℝ)+1) * (m:ℝ)^3) ≤ weight n / 10000

theorem step_exists (i m : ℕ) : ∃ n, Step i m n := by
  have h : Tendsto (fun l : ℕ => (2*l)^4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp
      (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have hm := weight_moment (show order i < 1/2 from sub_lt_self _ (by positivity))
  have hr : ∀ᶠ n in atTop, 0 < weight m → weight n ≤ weight m / 20000 := by
    by_cases h0 : 0 < weight m
    · exact (weight_zero.eventually_le_const (show 0 < weight m / 20000 by positivity)).mono
        fun _ hn _ => hn
    · exact .of_forall fun _ _ => False.elim (h0 ‹_›)
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := weight_dominates (show 0 < 720 * ((i:ℝ)+1) * (m:ℝ)^3 + 1 by positivity)
  obtain ⟨l,h1,h2,h3,h4,h5,h6⟩ := (h.eventually ((eventually_gt_atTop (2*m)).and
    ((ht.eventually_gt_atTop 1).and ((weight_zero.eventually_le_const (by norm_num :
      (0:ℝ) < 1/4)).and (hr.and ((hm.eventually_le_const (show 0 < (1/2:ℝ)^i by positivity)).and
        he)))))).exists
  refine ⟨_,⟨l,rfl⟩,h1,h2,h3,h4,h5,le_trans ?_ h6⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

structure Plan where
  n : ℕ → ℕ
  first : n 0 = 1
  step : ∀ i, Step i (n i) (n (i+1))

theorem plan_exists : Nonempty Plan := by
  choose F hF using step_exists
  exact ⟨⟨Nat.rec 1 F, rfl, fun i => hF i _⟩⟩

namespace Plan
variable (P : Plan)

theorem mono : StrictMono P.n :=
  strictMono_nat_of_lt_succ fun i => by have := (P.step i).grow; omega

theorem big (i : ℕ) : 1 ≤ (P.n i : ℝ) := by
  exact_mod_cast P.first ▸ P.mono.monotone (Nat.zero_le i)

theorem pos (i : ℕ) : 0 < (P.n i : ℝ) := lt_of_lt_of_le zero_lt_one (P.big i)

def w (i : ℕ) := weight (P.n (i+1))

theorem w_pos (i : ℕ) : 0 < P.w i := by
  have h := (P.step i).log_big
  exact div_pos (log_pos h) (sqrt_pos_of_pos (by linarith))

theorem w_succ (i : ℕ) : P.w (i+1) ≤ P.w i / 20000 :=
  (P.step (i+1)).ratio (P.w_pos i)

theorem w_tail (j i : ℕ) : P.w (i+j) ≤ P.w j * (1/2:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,pow_succ, ← mul_assoc]
    exact (P.w_succ (i+j)).trans (by linarith [P.w_pos (i+j)])

theorem w_sum (j : ℕ) : Summable (fun i => P.w (i+j)) ∧ (∑' i, P.w (i+j)) ≤ P.w j * 2 := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (P.w j)
  norm_num at hs
  have h : Summable (fun i => P.w (i+j)) := .of_nonneg_of_le (fun i => (P.w_pos _).le)
    (P.w_tail j) hs.summable
  exact ⟨h,(h.tsum_le_tsum (P.w_tail j) hs.summable).trans_eq hs.tsum_eq⟩

/-- Stage zero makes up the missing mass. -/
def p : ℕ → ℝ
  | 0 => 1 - ∑' i, P.w i
  | i+1 => P.w i

theorem p_bounds (i : ℕ) : P.p i ∈ Icc (0:ℝ) 1 := by
  cases i with
  | zero =>
    have h := (P.w_sum 0).2
    have h0 : P.w 0 ≤ 1/4 := (P.step 0).small
    have h1 : 0 ≤ ∑' i, P.w i := tsum_nonneg fun _ => (P.w_pos _).le
    simp only [Nat.add_zero] at h
    rw [p]
    exact ⟨by linarith,by linarith⟩
  | succ i => exact ⟨(P.w_pos _).le,((P.step i).small).trans (by norm_num)⟩

theorem mass : HasSum P.p 1 := by
  have h : Summable P.w := (P.w_sum 0).1
  have he := (hasSum_nat_add_iff (f := P.p) 1).mp
    (show HasSum (fun i => P.p (i+1)) (∑' i, P.w i) from h.hasSum)
  simpa only [Finset.sum_range_one,p,add_sub_cancel] using he

theorem tail (i : ℕ) : (∑' j, P.p (j+(i+2))) ≤ P.w i / 10000 :=
  (P.w_sum (i+1)).2.trans (by linarith [P.w_succ i])

theorem moments {θ : ℝ} (hθ : 0 < θ) (hl : θ < 1/2) :
    Summable fun i => posLog (3 * (P.n i:ℝ)^8) ^ θ * P.p i := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    ((10:ℝ)^θ)
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
    (show 0 < 1/2 - θ by linarith)] with i hi
  let a : ℝ := P.n (i+1)
  have ha : 0 < a := P.pos _
  have h1 : 1 < log a := (P.step i).log_big
  have h2 : 1 ≤ a ^ 8 := one_le_pow₀ (P.big _)
  have h3 : posLog (3 * a ^ 8) ≤ 10 * log a := by
    rw [posLog_eq_log (by rw [abs_of_pos (by positivity)]; linarith),
      log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  change ‖posLog (3 * a ^ 8) ^ θ * P.w i‖ ≤ _
  have hw := P.w_pos i
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg posLog_nonneg _) hw.le)]
  have h4 := rpow_le_rpow posLog_nonneg h3 hθ.le
  rw [mul_rpow (by norm_num) (by linarith)] at h4
  have h5 := rpow_le_rpow_of_exponent_le h1.le (show θ ≤ order i by unfold order; linarith)
  calc _ ≤ (10:ℝ)^θ * log a ^ order i * P.w i := by
          refine mul_le_mul_of_nonneg_right (h4.trans ?_) hw.le
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 10^θ * (P.w i * log a ^ order i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.step i).moment (by positivity)

end Plan
end OracleCount.RegularSecond.Parity
