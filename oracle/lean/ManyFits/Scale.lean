module
public import ManyFits.Family
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The choice of the windows. They have total length tending to zero, bins of length about
n^(-1/3), and enough bins in each window to give p choices. -/
open Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
variable {p G : ℕ → ℕ}

theorem clog_le (p : ℕ) : (Nat.clog 2 p:ℝ) ≤ 2*Real.log p+1 := by
  rcases Nat.lt_or_ge p 2 with h|h
  · rw [Nat.clog_of_right_le_one (by omega)]
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    norm_num; linarith
  · have h1 := Nat.pow_pred_clog_lt_self 2 (show 1 < p from h)
    have h2 : (2:ℝ)^(Nat.clog 2 p-1) ≤ p := by exact_mod_cast h1.le
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : 0 < Nat.clog 2 p := Nat.clog_pos one_lt_two h
    have h5 : ((Nat.clog 2 p-1 : ℕ):ℝ) = Nat.clog 2 p-1 := by push_cast [Nat.cast_sub h4]; ring
    rw [h5] at h3
    have h6 := Real.log_two_gt_d9
    have h7 : (1:ℝ) ≤ Nat.clog 2 p := by exact_mod_cast h4
    nlinarith

theorem scales (hp : Tendsto (fun n : ℕ => Real.log (p n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop)
    (hG2 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0)) :
    ∃ q s L K : ℕ → ℕ, (∀ᶠ n in atTop, Layout (G n) (q n) (s n) (L n) (K n)) ∧
      (∀ n, s n = 4*(Nat.clog 2 (p n)+1)) ∧ (∀ n, K n = G n/L n) ∧
      Tendsto (fun n : ℕ => K n*(√(G n+1)+s n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (L n:ℝ)/G n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, 2*((q n:ℝ)/G n) ≤ 1/(n:ℝ)^(1/3:ℝ) ∧ 1/(n:ℝ)^(1/3:ℝ)/2 ≤ 2*((q n:ℝ)/G n) := by
  let t (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)
  let s (n : ℕ) : ℕ := 4*(Nat.clog 2 (p n)+1)
  let x (n : ℕ) : ℝ := (√(G n+1)+s n)/t n
  let M (n : ℕ) : ℝ := 1/√(x n)
  let q (n : ℕ) : ℕ := max 1 ⌊(G n:ℝ)/(2*t n)⌋₊
  let L (n : ℕ) : ℕ := ⌈(G n:ℝ)/M n⌉₊
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hti : Tendsto (fun n => 1/t n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hx1 : Tendsto (fun n => √(G n+1)/t n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((G n:ℝ)/(n:ℝ)^(2/3:ℝ)+(1/t n)^2)) atTop (𝓝 0) := by
      have := (hG2.add (hti.pow 2)).sqrt
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : (n:ℝ)^(2/3:ℝ) = t n^2 := by
      simp only [t]; rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le]; norm_num
    have h3 : 0 < t n := by simp only [t]; positivity
    rw [h2,div_pow,one_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq h3.le]
  have hx2 : Tendsto (fun n => (s n:ℝ)/t n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 8*(Real.log (p n)/t n)+8*(1/t n)) atTop (𝓝 0) := by
      have h := (hp.const_mul 8).add (hti.const_mul 8)
      rw [mul_zero,add_zero] at h
      exact h
    refine squeeze_zero (fun n => by simp only [t]; positivity) (fun n => ?_) h1
    have h2 := clog_le (p n)
    have h3 : 0 ≤ t n := by simp only [t]; positivity
    have h4 : (s n:ℝ) ≤ 8*Real.log (p n)+8 := by simp only [s]; push_cast; linarith
    refine (div_le_div_of_nonneg_right h4 h3).trans_eq ?_
    ring
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [x,add_div] using hx1.add hx2
  have hsx : Tendsto (fun n => √(x n)) atTop (𝓝 0) := by simpa using hx.sqrt
  have hG : Tendsto (fun n => (G n:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hG1
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) hn
  have base : ∀ᶠ n in atTop, 1 ≤ t n ∧ 0 < x n ∧ x n ≤ 1 ∧ 4*t n ≤ G n := by
    filter_upwards [ht.eventually_ge_atTop 1,hx.eventually_le_const (zero_lt_one),
      hG1.eventually_ge_atTop 4] with n h1 h2 h3
    refine ⟨h1,by simp only [x]; positivity,h2,?_⟩
    exact (le_div_iff₀ (by linarith)).mp h3
  refine ⟨q,s,L,fun n => G n/L n,?_,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · filter_upwards [base] with n ⟨h1,h2,h3,h4⟩
    have hg : (0:ℝ) < G n := by linarith
    refine ⟨by exact_mod_cast hg,lt_of_lt_of_le one_pos (le_max_left _ _),
      Nat.mul_pos four_pos (Nat.succ_pos _),?_,Nat.div_mul_le_self _ _⟩
    have h5 : (q n:ℝ) ≤ G n/(2*t n) := by
      simp only [q,Nat.cast_max,Nat.cast_one]
      refine max_le ?_ (Nat.floor_le (by positivity))
      rw [le_div_iff₀ (by positivity)]; linarith
    have h6 : (2*q n*s n : ℝ) ≤ G n/M n := by
      have e : (G n:ℝ)/M n = G n*√(x n) := by simp only [M]; field_simp
      have h7 : x n ≤ √(x n) := by
        have h8 := Real.sq_sqrt h2.le
        have h9 : √(x n) ≤ 1 := Real.sqrt_le_one.mpr h3
        nlinarith [Real.sqrt_nonneg (x n)]
      have h8 : (s n:ℝ)/t n ≤ x n := div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by linarith)
      rw [e]
      calc
        (2*q n*s n : ℝ) ≤ 2*(G n/(2*t n))*s n := by gcongr
        _ = G n*(s n/t n) := by field_simp
        _ ≤ _ := by gcongr; exact h8.trans h7
    have h7 : ((2*q n*s n : ℕ):ℝ) ≤ L n := by push_cast; exact h6.trans (Nat.le_ceil _)
    exact_mod_cast h7
  · refine squeeze_zero' ?_ ?_ hsx
    · filter_upwards [base] with n ⟨h1,h2,h3,h4⟩
      have : 0 < t n := by linarith
      change 0 ≤ _/t n
      positivity
    · filter_upwards [base] with n ⟨h1,h2,h3,h4⟩
      have hg : (0:ℝ) < G n := by linarith
      have hM : 0 < M n := by simp only [M]; positivity
      have hL : (G n:ℝ)/M n ≤ L n := Nat.le_ceil _
      have hK : ((G n/L n : ℕ):ℝ) ≤ M n := by
        refine Nat.cast_div_le.trans ?_
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hL)]
        have := (div_le_iff₀ hM).mp hL
        linarith
      change _/t n ≤ _
      rw [mul_div_assoc]
      change _*x n ≤ _
      refine (mul_le_mul_of_nonneg_right hK h2.le).trans_eq ?_
      simp only [M]
      rw [div_mul_eq_mul_div,one_mul,Real.div_sqrt]
  · have h1 : Tendsto (fun n => √(x n)+1/G n) atTop (𝓝 0) := by
      have : Tendsto (fun n => 1/(G n:ℝ)) atTop (𝓝 0) := by
        simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hG
      simpa using hsx.add this
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [base] with n ⟨h1,h2,h3,h4⟩
    have hg : (0:ℝ) < G n := by linarith
    have hM : 0 < M n := by simp only [M]; positivity
    have hL : (L n:ℝ) ≤ G n/M n+1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine (div_le_div_of_nonneg_right hL hg.le).trans_eq ?_
    simp only [M]; field_simp
  · filter_upwards [base] with n ⟨h1,h2,h3,h4⟩
    have hg : (0:ℝ) < G n := by linarith
    have ht0 : 0 < t n := by linarith
    have h5 : (q n:ℝ) ≤ G n/(2*t n) := by
      simp only [q,Nat.cast_max,Nat.cast_one]
      refine max_le ?_ (Nat.floor_le (by positivity))
      rw [le_div_iff₀ (by positivity)]; linarith
    have h6 : (G n:ℝ)/(2*t n)-1 ≤ q n := by
      have := (Nat.lt_floor_add_one ((G n:ℝ)/(2*t n))).le
      have h7 : (⌊(G n:ℝ)/(2*t n)⌋₊:ℝ) ≤ q n := by exact_mod_cast le_max_right _ _
      linarith
    change _ ≤ 1/t n ∧ 1/t n/2 ≤ _
    constructor
    · rw [← mul_div_assoc,div_le_iff₀ hg]
      refine (mul_le_mul_of_nonneg_left h5 zero_le_two).trans_eq ?_
      field_simp
    · rw [← mul_div_assoc,le_div_iff₀ hg]
      have e : 1/t n/2*G n = G n/(2*t n) := by field_simp
      have h7 : 2 ≤ G n/(2*t n) := by rw [le_div_iff₀ (by positivity)]; linarith
      rw [e]; linarith

end OracleCount.ManyFits
