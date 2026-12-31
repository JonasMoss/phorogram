import MiddleCut.BlockSample
import HaarRisk.TreeBias

/-! # Short blocks of twice the best width are good -/

open MeasureTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.Cart
open OracleCount.RandomCuts (arch dev)

variable {f : ℝ → ℝ} {n : ℕ} {l r v s s₀ η : ℝ}

/-- A short block (l,r) of the right width: f is close to v + s (x-l), and n s² (r-l)³ is close to 48 v. -/
structure Short (f : ℝ → ℝ) (n : ℕ) (s₀ η l r v s : ℝ) : Prop where
  lt : l < r
  height : 0 < v
  slope : s₀ ≤ |s|
  line : Line f l r v s (η*s₀/7*(r-l))
  width : |n*s^2*(r-l)^3 - 48*v| ≤ 48*η*v
  mass : |(prim f r - prim f l) - (r-l)*v| ≤ η*((r-l)*v)

/-- The bias of a bin, with the error of the line paid. -/
theorem bias_line (hf : Continuous f) (h₀ : 0 < s₀) (hs : s₀ ≤ |s|) (hη : 0 < η) (hlr : l ≤ r)
    (hL : Line f l r v s (η*s₀/7*(r-l))) {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    (1-η)*(s^2*(b-a)^3/12) - η*s^2*(r-l)^2/49*(b-a) ≤ SharpRisk.bias f a b := by
  refine le_trans ?_ (bias_ge hf hL ha hab hb hη)
  have h1 : s₀^2 ≤ s^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ h₀.le hs 2
  have e : (η*s₀/7*(r-l))^2/η = η*s₀^2*(r-l)^2/49 := by field_simp; ring
  rw [e]
  have := sub_nonneg.mpr hab
  gcongr

/-- The size of the signal, from the widths. -/
theorem size {Q d ρ K : ℝ} (hη : 0 < η) (h1 : η ≤ 1/10) (w : 0 < ρ) (hv : 0 < v) (Q0 : 0 < Q) (Q2 : Q^2*d = ρ*K)
    (k1 : 48*v*(1-η) ≤ K) (k2 : K ≤ 48*v*(1+η)) (d1 : (1-η)*(ρ*v) ≤ d) (d2 : d ≤ (1+η)*(ρ*v)) :
    |Q/4 - √3| ≤ 6*η ∧ Q ≤ 8 := by
  have wv : 0 < ρ*v := by positivity
  have q1 : Q^2 ≤ 48*(1+3*η) := by
    have h2 := mul_le_mul_of_nonneg_left d1 (sq_nonneg Q)
    have h3 := mul_le_mul_of_nonneg_left k2 w.le
    have h4 : 48*(1+η) ≤ 48*(1+3*η)*(1-η) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h4 wv.le
    have h5 : Q^2*((1-η)*(ρ*v)) ≤ 48*(1+3*η)*((1-η)*(ρ*v)) := by linarith
    exact le_of_mul_le_mul_right h5 (mul_pos (by linarith) wv)
  have q2 : 48*(1-3*η) ≤ Q^2 := by
    have h2 := mul_le_mul_of_nonneg_left d2 (sq_nonneg Q)
    have h3 := mul_le_mul_of_nonneg_left k1 w.le
    have h4 : 48*(1-3*η)*(1+η) ≤ 48*(1-η) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h4 wv.le
    have h5 : 48*(1-3*η)*((1+η)*(ρ*v)) ≤ Q^2*((1+η)*(ρ*v)) := by linarith
    exact le_of_mul_le_mul_right h5 (mul_pos (by linarith) wv)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h30 : (1.7:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have Q8 : Q ≤ 8 := by nlinarith
  refine ⟨?_, Q8⟩
  set t := √3
  rw [abs_le]
  constructor
  · by_contra hc; push Not at hc
    have h7 : Q < 4*t - 24*η := by linarith
    have h8 := mul_pos (sub_pos.mpr h7) (show 0 < 4*t + Q by linarith)
    nlinarith
  · by_contra hc; push Not at hc
    have h7 : 4*t + 24*η < Q := by linarith
    have h8 := mul_pos (sub_pos.mpr h7) (show 0 < 4*t + Q by linarith)
    nlinarith

theorem Short.signal (h : Short f n s₀ η l r v s) (hf : Continuous f) (h₀ : 0 < s₀) (hη : 0 < η) (h1 : η ≤ 1/10)
    (hn : 0 < n) {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) :
    |(if s < 0 then 1 else -1)*MiddleCut.signal f n l r p - √3*scale p| ≤ 20*η := by
  obtain ⟨hlr, hv, hs, hL, hw, hm⟩ := h
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set d := prim f r - prim f l with hdd
  set ρ := r-l with hρ
  have wv : 0 < ρ*v := by positivity
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  have hd : 0 < d := by nlinarith
  obtain ⟨a1, a2⟩ := scale_bounds hp.1 hp.2
  have t0 : 0 < scale p := by linarith
  have hq := scale_sq hp
  have near := dev_near hf hL hlr (p := p) ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [← hρ] at near
  set z := dev (prim f) l r (l+ρ*p) with hz
  have sn := Real.sqrt_pos.mpr n0
  have sd := Real.sqrt_pos.mpr hd
  have s0 : 0 < |s| := h₀.trans_le hs
  set σ : ℝ := if s < 0 then 1 else -1 with hσ
  have hσs : σ*s = -(|s|) := by
    rw [hσ]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have sa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  -- the size of the signal
  set Q := √(n:ℝ)*(|s|)*ρ^2/√d with hQ
  have Q0 : 0 < Q := by positivity
  have Q2 : Q^2*d = ρ*(n*s^2*ρ^3) := by
    rw [hQ, div_pow, mul_pow, mul_pow, Real.sq_sqrt n0.le, Real.sq_sqrt hd.le, sq_abs]; field_simp
  obtain ⟨qa, Q8⟩ := size hη h1 w hv Q0 Q2 (by linarith) (by linarith) (by linarith) (by linarith)
  have e : σ*MiddleCut.signal f n l r p - √3*scale p = (Q/4-√3)*scale p + σ*(2*√(n:ℝ)*(z + s*ρ^2*(p*(1-p))/2)/(√d*scale p)) := by
    have e1 : σ*MiddleCut.signal f n l r p = σ*(2*√(n:ℝ)*(z + s*ρ^2*(p*(1-p))/2)/(√d*scale p)) - (σ*s)*(√(n:ℝ)*ρ^2*(p*(1-p))/(√d*scale p)) := by
      unfold MiddleCut.signal; rw [← hdd, ← hρ, ← hz]; field_simp; ring
    have e2 : (|s|)*(√(n:ℝ)*ρ^2*(p*(1-p))/(√d*scale p)) = Q/4*scale p := by
      rw [show p*(1-p) = scale p^2/4 by rw [hq]; ring, hQ]; field_simp
    rw [e1, hσs, neg_mul, sub_neg_eq_add, e2]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have t1 : |(Q/4-√3)*scale p| ≤ 6*η := by
    rw [abs_mul, abs_of_pos t0]
    exact (mul_le_of_le_one_right (abs_nonneg _) a2).trans qa
  have t2 : |σ*(2*√(n:ℝ)*(z + s*ρ^2*(p*(1-p))/2)/(√d*scale p))| ≤ 14*η := by
    rw [abs_mul, sa, one_mul, abs_div, abs_mul, abs_of_pos (show 0 < 2*√(n:ℝ) by positivity),
      abs_of_pos (show 0 < √d*scale p by positivity)]
    have h4 : |z + s*ρ^2*(p*(1-p))/2| ≤ 2*(η*(|s|)/7*ρ)*ρ*1 := by
      refine near.trans ?_
      have : p ≤ 1 := by linarith [hp.2]
      have : 0 ≤ p := by linarith [hp.1]
      gcongr
    calc 2*√(n:ℝ)*|z + s*ρ^2*(p*(1-p))/2|/(√d*scale p)
        ≤ 2*√(n:ℝ)*(2*(η*(|s|)/7*ρ)*ρ*1)/(√d*0.866) := by gcongr
      _ = (4/(7*0.866))*η*Q := by rw [hQ]; field_simp; norm_num
      _ ≤ (4/(7*0.866))*η*8 := by gcongr
      _ ≤ 14*η := by norm_num; linarith
  linarith

theorem Short.good (h : Short f n s₀ η l r v s) (hf : Continuous f) (h₀ : 0 < s₀) (hη : 0 < η) (h1 : η ≤ 1/10)
    (hn : 0 < n) : Good f n (if s < 0 then 1 else -1) (20*η) l r := by
  have hsig := fun p hp => h.signal hf h₀ hη h1 hn (p := p) hp
  obtain ⟨hlr, hv, hs, hL, hw, hm⟩ := h
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set d := prim f r - prim f l with hdd
  set ρ := r-l with hρ
  have wv : 0 < ρ*v := by positivity
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  have hd : 0 < d := by nlinarith
  refine ⟨?_, fun u hu => ?_, hsig⟩
  · have b := bias_line hf h₀ hs hη hlr.le hL le_rfl hlr.le le_rfl
    rw [← hρ] at b
    have b2 := mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)*ρ by positivity)
    have e : (n:ℝ)*ρ*((1-η)*(s^2*ρ^3/12) - η*s^2*ρ^2/49*ρ) = ρ*(n*s^2*ρ^3)*((1-η)/12-η/49) := by ring
    rw [e] at b2
    have k : 0 ≤ (1-η)/12-η/49 := by linarith
    have b3 : ρ*(48*v*(1-η))*((1-η)/12-η/49) ≤ ρ*(n*s^2*ρ^3)*((1-η)/12-η/49) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) w.le) k
    refine le_trans ?_ (b3.trans b2)
    have h3 : (4-20*η)*d ≤ (4-20*η)*((1+η)*(ρ*v)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine h3.trans ?_
    have h4 : (4-20*η)*(1+η) ≤ 48*(1-η)*((1-η)/12-η/49) := by nlinarith [sq_nonneg η]
    nlinarith
  · have x0 := sub_pos.mpr hu.1
    have y0 := sub_pos.mpr hu.2
    have b1 := bias_line hf h₀ hs hη hlr.le hL le_rfl hu.1.le hu.2.le
    have b1' := bias_line hf h₀ hs hη hlr.le hL hu.1.le hu.2.le le_rfl
    rw [← hρ] at b1 b1'
    have cube : ρ^3/4 ≤ (u-l)^3 + (r-u)^3 := by
      have e : ρ = (u-l)+(r-u) := by rw [hρ]; ring
      rw [e]; nlinarith [mul_nonneg (add_pos x0 y0).le (sq_nonneg ((u-l)-(r-u)))]
    have b : (1-η)*(s^2*(ρ^3/4)/12) - η*s^2*ρ^2/49*ρ ≤ SharpRisk.bias f l u + SharpRisk.bias f u r := by
      have h2 : (1-η)*(s^2*(ρ^3/4)/12) ≤ (1-η)*(s^2*((u-l)^3 + (r-u)^3)/12) := by
        have : 0 ≤ 1-η := by linarith
        gcongr
      have e : η*s^2*ρ^2/49*ρ = η*s^2*ρ^2/49*(u-l) + η*s^2*ρ^2/49*(r-u) := by
        rw [← mul_add]; congr 1; rw [hρ]; ring
      rw [e]; linarith
    have b2 := mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)*ρ by positivity)
    have e : (n:ℝ)*ρ*((1-η)*(s^2*(ρ^3/4)/12) - η*s^2*ρ^2/49*ρ) = ρ*(n*s^2*ρ^3)*((1-η)/48-η/49) := by ring
    rw [e] at b2
    have k : 0 ≤ (1-η)/48-η/49 := by linarith
    have b3 : ρ*(48*v*(1-η))*((1-η)/48-η/49) ≤ ρ*(n*s^2*ρ^3)*((1-η)/48-η/49) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) w.le) k
    refine le_trans ?_ (b3.trans b2)
    have h4 : (1-20*η)*(1+η) ≤ 48*(1-η)*((1-η)/48-η/49) := by nlinarith [sq_nonneg η]
    have h5 : 0 ≤ 48*(1-η)*((1-η)/48-η/49) := mul_nonneg (by linarith) k
    rcases le_total 0 (1-20*η) with h6 | h6
    · have h3 : (1-20*η)*d ≤ (1-20*η)*((1+η)*(ρ*v)) := mul_le_mul_of_nonneg_left (by linarith) h6
      refine h3.trans ?_
      nlinarith
    · refine (mul_nonpos_of_nonpos_of_nonneg h6 hd.le).trans ?_
      have : ρ*(48*v*(1-η))*((1-η)/48-η/49) = (ρ*v)*(48*(1-η)*((1-η)/48-η/49)) := by ring
      rw [this]; positivity

/-- A bin that covers m ≥ 2 blocks has at least 16 m v units of bias. -/
theorem wide {x : ℝ} {m : ℕ} (hm : 2 ≤ m) (hf : Continuous f) (h₀ : 0 < s₀) (hη : 0 < η) (h1 : η ≤ 1/10)
    (hlr : l ≤ r) (hv : 0 < v) (hs : s₀ ≤ |s|) (hL : Line f l r v s (η*s₀/7*(r-l))) (hx : 0 ≤ x) (hT : m*x ≤ r-l)
    (hw : 48*v*(1-3*η) ≤ n*s^2*x^3) : 16*m*v*(1-5*η) ≤ n*SharpRisk.bias f l r := by
  have b := bias_line hf h₀ hs hη hlr hL le_rfl hlr le_rfl
  have b2 := mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ) by positivity)
  refine le_trans ?_ b2
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m*x)^3 ≤ (r-l)^3 := by gcongr
  have h3 : (m:ℝ)^3*(48*v*(1-3*η)) ≤ n*s^2*(r-l)^3 := by
    calc _ ≤ (m:ℝ)^3*(n*s^2*x^3) := by gcongr
      _ = n*s^2*(m*x)^3 := by ring
      _ ≤ _ := by gcongr
  have h4 : 4*(m:ℝ) ≤ m^3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ m by linarith) (show 0 ≤ (m:ℝ)^2-4 by nlinarith)]
  have h5 : 0 ≤ 48*v*(1-3*η) := mul_nonneg (by positivity) (by linarith)
  have h6 := (mul_le_mul_of_nonneg_right h4 h5).trans h3
  have k : 0 ≤ (1-η)/12-η/49 := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 k
  have e : (n:ℝ)*((1-η)*(s^2*(r-l)^3/12) - η*s^2*(r-l)^2/49*(r-l)) = n*s^2*(r-l)^3*((1-η)/12-η/49) := by ring
  rw [e]
  refine le_trans ?_ h7
  have h8 : 16*(1-5*η) ≤ 4*(48*(1-3*η))*((1-η)/12-η/49) := by nlinarith [sq_nonneg η]
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ (m:ℝ)*v by positivity)
  linarith

/-- If bins of two and of three blocks pay their charges, so does every longer bin. -/
theorem merges {b c : ℕ → ℝ} {k : ℕ} (hf : Continuous f) (hb : ∀ i j, i < j → j ≤ k → b i < b j)
    (h2 : ∀ i, i+2 ≤ k → c i + c (i+1) ≤ SharpRisk.bias f (b i) (b (i+2)))
    (h3 : ∀ i, i+3 ≤ k → c i + c (i+1) + c (i+2) ≤ SharpRisk.bias f (b i) (b (i+3))) :
    ∀ m i, i+(m+2) ≤ k → ∑ l ∈ Finset.Ico i (i+(m+2)), c l ≤ SharpRisk.bias f (b i) (b (i+(m+2))) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    intro i hi
    have := h2 i hi
    simpa [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] using this
  | one =>
    intro i hi
    have := h3 i hi
    simpa [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] using this
  | more m ih _ =>
    intro i hi
    have a1 := ih i (by omega)
    have a2 := h2 (i+(m+2)) (by omega)
    have a3 := HaarRisk.bias_split_le hf (hb i (i+(m+2)) (by omega) (by omega)) (hb (i+(m+2)) (i+(m+2)+2) (by omega) (by omega))
    have e : i+(m+2+2) = i+(m+2)+2 := by omega
    rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    linarith

end MiddleCut
