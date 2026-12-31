module
public import NearZero.Row
import Mathlib.Tactic

/-! For fitting powers above two a tolerance of one unit is too large. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real Filter Topology
open Penalised.Extreme.Fast (criterion)

variable {m : ℕ} {α p c : ℝ} {w : ℕ → ℝ}

theorem small_pow (K : ℝ) {b : ℝ} (hb : b < 0) :
    Tendsto (fun n : ℕ => K*(n:ℝ)^b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := -b) (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h.const_mul K

/-- **One unit is too much.** For every fitting power above two there is a density in H¹ such that,
at every width of order n^(-1/3) and every price, some fits within one unit of the best score have
a scaled loss that tends to infinity. -/
theorem one_unit_fails (hα : 2 < α) : ∃ m : ℕ, H1Density (fun x => (m+1)*x^m) ∧
    ∀ (p c : ℝ) (w : ℕ → ℝ), 0 ≤ p → 0 < c →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c) →
      ∃ fit : ∀ n : ℕ, (Fin n → ℝ) → Bins,
        (∀ᶠ n in atTop, Coded (fit n) ∧ ∀ X, NearMax (w n) 1 (criterion α p X) (fit n X)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise (fun x => (m+1)*x^m) (fit n)) atTop atTop := by
  classical
  have hα2 : 0 < α-2 := by linarith
  let m := ⌈1/(α-2)⌉₊
  have hm0 : m ≠ 0 := (Nat.ceil_pos.mpr (by positivity)).ne'
  have hmα : 1 ≤ m*(α-2) := (div_le_iff₀ hα2).mp (Nat.le_ceil _)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  refine ⟨m,powDens_h1 m,fun p c w hp hc hw => ?_⟩
  let s : ℝ := 4/(12*m+7)
  have hs : 0 < s := by positivity
  have hsm : s*(12*m+7) = 4 := by unfold s; field_simp
  let r := fun n : ℕ => (n:ℝ)^(-s)
  let F := fun n : ℕ => powDens m (2*r n)
  let K : ℝ := (m+1)*2^m
  have hK : 0 < K := by positivity
  have hr (n : ℕ) (hn : 0 < n) : 0 < r n := by unfold r; positivity
  have hFr (n : ℕ) (hn : 0 < n) : F n = K*(n:ℝ)^(-(s*m)) := by
    unfold F powDens K r
    rw [mul_pow,← rpow_natCast ((n:ℝ)^(-s)),← rpow_mul (by positivity)]
    rw [mul_assoc]; congr 3; ring
  -- the four limits
  have l1 := small_pow 2 (neg_lt_zero.mpr hs)
  have l2 := small_pow ((6*K)^(1+α)) (b := 1-s-s*m*(1+α)) (by nlinarith)
  have l3 := small_pow (p*(6*K)^α) (b := -(s*m*α)) (by have : 0 < s*m*α := by positivity
                                                       linarith)
  have l4 := small_pow (2/((c/2)^2*K)) (b := -(1/3)-s+s*m) (by nlinarith)
  have l5 := small_pow (2*c) (b := s-1/3) (by nlinarith)
  have ev : ∀ᶠ n : ℕ in atTop, ∃ fit : (Fin n → ℝ) → Bins, (Coded fit ∧
      (∀ X, NearMax (w n) 1 (criterion α p X) (fit X))) ∧
      r n/8*((r n/4)^m/2)^2/2 ≤ mise (powDens m) fit := by
    filter_upwards [eventually_gt_atTop 0,l1.eventually_le_const one_pos,
      (l2.add l3).eventually_le_const (show (0:ℝ)+0 < 1/2 by norm_num),
      l4.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),l5.eventually_le_const one_pos,
      hw.eventually_const_lt (show c/2 < c by linarith),hw.eventually_lt_const (show c < 2*c by linarith)]
      with n hn e1 e2 e4 e5 w1 w2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hx : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    have hw0 : 0 < w n := pos_of_mul_pos_right ((by positivity : 0 < c/2).trans w1) hx.le
    have hF0 : 0 < F n := by rw [hFr n hn]; positivity
    have hwr : w n ≤ r n := by
      have h1 : (n:ℝ)^(1/3:ℝ)*w n ≤ (n:ℝ)^(1/3:ℝ)*r n := by
        have e : (n:ℝ)^(s-1/3)*((n:ℝ)^(1/3:ℝ)*r n) = 1 := by
          unfold r
          rw [← rpow_add hn',← rpow_add hn',show s-1/3+(1/3+-s) = 0 by ring,rpow_zero]
        have h2 : 0 < (n:ℝ)^(1/3:ℝ)*r n := mul_pos hx (hr n hn)
        have h3 := mul_le_mul_of_nonneg_right e5 h2.le
        rw [mul_assoc,e] at h3
        linarith
      exact le_of_mul_le_mul_left h1 hx
    have q1 : n*(r n*(6*F n)^(1+α))+p*(6*F n)^α ≤ 1/2 := by
      rw [hFr n hn,← mul_assoc 6 K]
      rw [mul_rpow (x := 6*K) (by positivity) (by positivity),
        mul_rpow (x := 6*K) (by positivity) (by positivity),
        ← rpow_mul hn'.le,← rpow_mul hn'.le]
      refine le_trans (le_of_eq ?_) e2
      have : (n:ℝ)^(1-s-s*m*(1+α)) = n*(r n*(n:ℝ)^(-(s*m)*(1+α))) := by
        unfold r
        rw [← rpow_add hn',← rpow_one_add' hn'.le (by nlinarith)]
        congr 1; ring
      rw [this,show -(s*m*α) = -(s*m)*α by ring]; ring
    have q2 : 2*r n/(n*(w n)^2*F n) ≤ 1/2 := by
      refine le_trans ?_ e4
      have h1 : (c/2)^2 ≤ ((n:ℝ)^(1/3:ℝ)*w n)^2 := pow_le_pow_left₀ (by positivity) w1.le 2
      have h2 : ((n:ℝ)^(1/3:ℝ))^2*(n:ℝ)^(1/3:ℝ) = n := by
        rw [← rpow_natCast,← rpow_mul hn'.le,← rpow_add hn']; norm_num
      have h3 : (n:ℝ)*w n^2 = (n:ℝ)^(1/3:ℝ)*((n:ℝ)^(1/3:ℝ)*w n)^2 := by nth_rw 1 [← h2]; ring
      have h4 : (n:ℝ)^(1/3:ℝ)*(c/2)^2*F n ≤ n*w n^2*F n := by
        rw [h3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx.le) hF0.le
      refine (div_le_div_of_nonneg_left (by have := hr n hn; positivity) (by positivity) h4).trans_eq ?_
      rw [hFr n hn,rpow_add hn',rpow_sub hn',rpow_neg hn'.le,rpow_neg hn'.le]
      unfold r
      rw [rpow_neg hn'.le]
      field_simp
    obtain ⟨fit,a1,a2,a3⟩ := row hn hm0 (by linarith : 1 ≤ α) hp hw0 hwr e1 q1 q2
    exact ⟨fit,⟨a1,a2⟩,a3⟩
  let fit := fun n : ℕ => if h : ∃ fit : (Fin n → ℝ) → Bins, (Coded fit ∧
      (∀ X, NearMax (w n) 1 (criterion α p X) (fit X))) ∧
      r n/8*((r n/4)^m/2)^2/2 ≤ mise (powDens m) fit then h.choose else fun _ => {(0,1)}
  have hfit := ev.mono fun n h => by
    have h' : fit n = h.choose := dite_eq_left h
    exact h' ▸ h.choose_spec
  refine ⟨fit,hfit.mono fun n h => h.1,?_⟩
  have top : Tendsto (fun n : ℕ => (1/64*(1/4^m)^2)*(n:ℝ)^(2/3-s*(2*m+1))) atTop atTop :=
    ((tendsto_rpow_atTop (by nlinarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop ?_ top
  filter_upwards [hfit,eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.2 (by positivity))
  have e : (n:ℝ)^(2/3-s*(2*m+1)) = (n:ℝ)^(2/3:ℝ)*(r n*((r n)^m)^2) := by
    unfold r
    rw [← pow_mul,← rpow_natCast,← rpow_mul hn'.le,← rpow_add hn',← rpow_add hn']
    congr 1; push_cast; ring
  rw [e]; simp only [div_pow]; field_simp; ring

end OracleCount.NearZero
