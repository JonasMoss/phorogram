import NoLog.Rule
import NoLog.Bounds

/-! # The rate n^(-2/3) without a logarithm

The steps of a density, the mean counts and the risks satisfy the hypotheses of `tree_sum`. This is Theorem 7 of
`oracle/explore/addresses.md` for the densities with V_p(f²) ≤ W, p > 2/3. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace NoLog
open SampleTree Survey

variable {n : ℕ} {f : ℝ → ℝ}

lemma height_child (h : Sq f) (I : Node) :
    height f (I ++ [false]) = height f I + step I f ∧ height f (I ++ [true]) = height f I - step I f := by
  induction I generalizing f with
  | nil =>
    rw [List.nil_append, List.nil_append, height_cons, height_cons, height_nil, height_nil, height_nil]
    exact means h
  | cons c I ih => rw [List.cons_append, List.cons_append, height_cons, height_cons, height_cons, step]; exact ih (h.half c)

lemma height_nonneg (h : ∀ x, 0 ≤ f x) (I : Node) : 0 ≤ height f I := by
  have := len_pos I
  exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun x _ => h x) this.le

/-- The step divided by the mean. -/
def tiltAt (f : ℝ → ℝ) (I : Node) : ℝ := if height f I = 0 then 0 else step I f / height f I

lemma Four.step_abs (h : Four f) (I : Node) : |step I f| ≤ height f I := by
  obtain ⟨h1, h2⟩ := height_child h.two I
  have h3 := height_nonneg h.nonneg (I ++ [false]); have h4 := height_nonneg h.nonneg (I ++ [true])
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma Four.tilt_mul (h : Four f) (I : Node) : tiltAt f I * height f I = step I f := by
  rw [tiltAt]; split_ifs with h0
  · have := h.step_abs I; rw [h0] at this; rw [abs_nonpos_iff.1 this, zero_mul]
  · exact div_mul_cancel₀ _ h0

lemma Four.tilt_abs (h : Four f) (I : Node) : |tiltAt f I| ≤ 1 := by
  rw [tiltAt]; split_ifs with h0
  · simp
  · have h1 := height_nonneg h.nonneg I
    rw [abs_div, abs_of_nonneg h1]; exact div_le_one_of_le₀ (h.step_abs I) h1

/-- The two bounds of `err_le`, for other numbers v than the risks of the steps. -/
def Paid (f : ℝ → ℝ) (n : ℕ) (v : Node → ℝ) : Prop := ∀ I, ∀ x θ : ℝ, x = n * len I * height f I →
  θ = (n:ℝ)^(4/3:ℝ) * len I ^ 2 → (n * len I)^2 * v I ≤ 8 * (price θ x * x) ∧
    (n * len I)^2 * v I ≤ 4096 * ((n * len I * step I f)^2 + x * min 1 x * Real.exp (-price θ x/64))

/-- **The densities satisfy the hypotheses of the tree lemma**, with any numbers v that have the two bounds of
`err_le`. Here a = n^(1/3). -/
theorem flow_of (h : Dens f) {a q L : ℝ} (ha : 0 < a) (ha3 : a^3 = n)
    (hL2 : ∀ g : ℝ, 1 ≤ g → g^(2/3:ℝ) * (1 + Real.log g) ≤ L * g^q) {v : Node → ℝ} (hv : Paid f n v) :
    Flow q (20480 * L) (fun I => height f I / (len I * a)) (fun I => a^3 * len I * height f I) (tiltAt f)
      (rel fun x => f x ^ 2) (fun I => a^2 * v I) := by
  have hh := height_nonneg h.nonneg
  have hl := len_pos
  have R0 : ∀ I, 0 ≤ height f I / (len I * a) := fun I => div_nonneg (hh I) (mul_pos (hl I) ha).le
  have y0 : ∀ I, 0 ≤ a^3 * len I * height f I := fun I => by have := hl I; have := hh I; positivity
  have b1 : ∀ I, a^2 * step I f ^ 2 * (height f I / (len I * a))^2 ≤ rel (fun x => f x ^ 2) I ^ 2 := fun I => by
    have h1 := step_height h.toFour I
    have := hl I
    calc a^2 * step I f ^ 2 * (height f I / (len I * a))^2 = (|step I f| * height f I / len I)^2 := by
          rw [div_pow, div_pow, mul_pow |step I f|, sq_abs]; field_simp
      _ ≤ _ := by
          have := hh I
          gcongr; rw [div_le_iff₀ (hl I)]; exact h1
  have by' : ∀ I, a^3 * len I * height f I * (height f I / (len I * a)) = a^2 * height f I ^ 2 := fun I => by
    have := hl I; field_simp
  have bd : ∀ I, ∀ g ≥ 1, rel (fun x => f x ^ 2) I ≤ 2 * g → _ := fun I g hg hG => by
    have l0 := hl I; have h0 := hh I
    set R := height f I / (len I * a) with hR
    set y := a^3 * len I * height f I with hy
    set θ := (n:ℝ)^(4/3:ℝ) * len I ^ 2 with hθ
    have e4 : (n:ℝ)^(4/3:ℝ) = a^4 := by
      rw [← ha3, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have eR : y/θ = R := by rw [hy, hθ, hR, e4]; field_simp
    have ep : price θ y = 192 * (1 + Real.posLog R) := by rw [price, eR]
    obtain ⟨r1, r2⟩ := hv I y θ (by rw [hy, ha3]) hθ
    rw [← ha3] at r1 r2
    have hp := Real.posLog_nonneg (x := R)
    have R0 : 0 ≤ R := R0 I
    have hc : ∀ t, (a^3 * len I)^2 * v I ≤ t → a^2 * v I ≤ t / (a^4 * len I ^ 2) := fun t ht => by
      rw [le_div_iff₀ (by positivity)]; refine le_trans (le_of_eq ?_) ht; ring
    refine bounds (R := R) (y := y) (b := a^2 * step I f ^ 2) (v := a^2 * v I) (G := rel (fun x => f x ^ 2) I)
      (ε := Real.exp (-price θ y/64)) (hL2 g hg) hg (rel_nonneg _ _) hG R0 (y0 I) (by positivity) (b1 I) ?_ ?_ ?_
      (Real.exp_pos _).le ?_ ?_
    · rw [hy, hR, by' I, ← sq_abs (step I f)]
      have := h.step_abs I; gcongr
    · refine (hc _ r1).trans_eq ?_
      rw [ep, hy, hR]; field_simp; ring
    · refine (hc _ r2).trans_eq ?_
      rw [show a^3 * len I * step I f = a^3 * len I * step I f from rfl]
      nth_rewrite 1 [hy]
      rw [hR]; field_simp
    · rw [Real.exp_le_one_iff, ep]; linarith
    · rcases R0.eq_or_lt with h1 | h1
      · rw [← h1]; norm_num
      · have h2 : R ≤ Real.exp (Real.posLog R) := by
          calc R = Real.exp (Real.log R) := (Real.exp_log h1).symm
            _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
        calc R^3 * Real.exp (-price θ y/64) ≤ Real.exp (Real.posLog R)^3 * Real.exp (-price θ y/64) := by gcongr
          _ = Real.exp (-3) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, ep]; congr 1; push_cast; ring
          _ ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  refine ⟨R0, y0, rel_nonneg _, fun I => (abs_le.1 (h.tilt_abs I)).1, fun I => (abs_le.1 (h.tilt_abs I)).2, fun I => ?_, fun I => ?_,
    fun I => ?_, fun I => ?_, fun I g hg hG hu => ?_, fun I g hg hG => (bd I g hg hG).1, fun I g hg hG => (bd I g hg hG).2.1,
    fun I g hg hG => (bd I g hg hG).2.2⟩
  · have := hl I
    rw [(height_child h.two I).1, len_child, ← h.tilt_mul I]; field_simp
  · have := hl I
    rw [(height_child h.two I).2, len_child, ← h.tilt_mul I]; field_simp
  · rw [(height_child h.two I).1, len_child, ← h.tilt_mul I]; ring
  · rw [(height_child h.two I).2, len_child, ← h.tilt_mul I]; ring
  · have g0 : 0 < g := by linarith
    have hr := R0 I; have hy := y0 I
    have b1 := b1 I; have b2 := by' I
    set R := height f I / (len I * a)
    set y := a^3 * len I * height f I
    have c3 : (g^(2/3:ℝ))^3 = g^2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le, ← Real.rpow_natCast]; norm_num
    rw [div_pow, c3, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : (1/4:ℝ)^2 ≤ tiltAt f I ^ 2 := by rw [← sq_abs (tiltAt f I)]; gcongr
    have h2 : a^2 * step I f ^ 2 = y * R * tiltAt f I ^ 2 := by rw [b2, ← h.tilt_mul I]; ring
    rw [h2] at b1
    have h3 : rel (fun x => f x ^ 2) I ^ 2 ≤ (2*g)^2 := by have := rel_nonneg (fun x => f x ^ 2) I; gcongr
    have h4 : y * R^3 * (1/4)^2 ≤ y * R^3 * tiltAt f I ^ 2 := by gcongr
    nlinarith

theorem flow (h : Dens f) (hn : 1 ≤ n) {a q L : ℝ} (ha : 0 < a) (ha3 : a^3 = n)
    (hL2 : ∀ g : ℝ, 1 ≤ g → g^(2/3:ℝ) * (1 + Real.log g) ≤ L * g^q) :
    Flow q (20480 * L) (fun I => height f I / (len I * a)) (fun I => a^3 * len I * height f I) (tiltAt f)
      (rel fun x => f x ^ 2) (fun I => a^2 * err f n I) :=
  flow_of h ha ha3 hL2 fun I _ _ hx hθ => err_le h.sqDens hn I hx hθ

/-- The root a = n^(1/3). -/
lemma root (hn : 1 ≤ n) : ∃ a : ℝ, 1 ≤ a ∧ a^3 = n ∧ (n:ℝ)^(-(2/3:ℝ)) = 1/a^2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := by linarith
  refine ⟨(n:ℝ)^(1/3:ℝ), Real.one_le_rpow hn1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, one_div, ← Real.rpow_neg hn0]; norm_num

lemma vsup_le {p W : ℝ} {G : Node → ℝ} (hV : ∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, G I ^ p * len I ≤ W)
    (N : ℕ) : vsup N (fun I => len I * G I ^ p) ≤ W := by
  obtain ⟨S, h1, h2⟩ := vsup_eq N fun I => len I * G I ^ p
  rw [h2]; simpa only [mul_comm] using hV S h1

/-- **The sum over the intervals.** Only disjoint dyadic intervals are used. -/
theorem sum_rate {p W : ℝ} (hp : 2/3 < p) (hW : 0 ≤ W) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, Dens f →
    (∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, rel (fun x => f x ^ 2) I ^ p * len I ≤ W) →
    ∀ v, Paid f n v → ∀ J, ∑ I ∈ words J, len I * v I ≤ C * (n:ℝ)^(-(2/3:ℝ)) := by
  set q := (p + 2/3)/2 with hq
  obtain ⟨L, hL, hL2⟩ := log_pay (q := q) (by rw [hq]; linarith)
  have hqp : q < p := by rw [hq]; linarith
  have hD : 0 < (2:ℝ)^(p-q) - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two (sub_pos.2 hqp))
  set K := 20480 * L with hK
  have hK0 : 0 < K := by positivity
  refine ⟨960 * K + 960 * K / (2^(p-q) - 1) * W, by positivity, fun n hn f h hV v hv J => ?_⟩
  obtain ⟨a, a1, a3, a2⟩ := root hn
  have a0 : 0 < a := by linarith
  have t1 := tree_sum hqp hK0 J (flow_of h a0 a3 hL2 hv) le_rfl
  rw [a2, mul_one_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (t1.trans ?_)
  · rw [len]; ring
  · simp only [Real.one_rpow, mul_one]
    refine add_le_add ?_ ?_
    · have := psi_le_one (r := height f [] / (len [] * a) / 1) (y := a^3 * len [] * height f [])
        (div_nonneg (div_nonneg (height_nonneg h.nonneg _) (mul_pos (len_pos _) a0).le) zero_le_one)
      exact mul_le_of_le_one_right (by positivity) this
    · exact mul_le_mul_of_nonneg_left (vsup_le hV J) (by positivity)

/-- The energy of f below the intervals of length 2^(-J) ≤ 1/n². -/
theorem rest_rate {p W : ℝ} (hp : 2/3 < p) (hn : 1 ≤ n) (h : Dens f)
    (hV : ∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, rel (fun x => f x ^ 2) I ^ p * len I ≤ W)
    {J : ℕ} (hJ : n^2 ≤ 2^J) : res J f ≤ (1+W)^2 * (n:ℝ)^(-(2/3:ℝ)) := by
  obtain ⟨a, a1, a3, a2⟩ := root hn
  have a0 : 0 < a := by linarith
  have hW : 0 ≤ W := by simpa using hV ∅ (by simp)
  set G := rel fun x => f x ^ 2 with hG
  rw [a2, mul_one_div]
  refine (rest_le J h.toFour).trans ?_
  have hJ2 : ∀ I : Node, I.length = J → len I * a^6 ≤ 1 := fun I hI => by
    have h2 : ((n:ℝ))^2 ≤ 2^J := by exact_mod_cast hJ
    rw [len, hI, show a^6 = (a^3)^2 by ring, a3, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h2
  have hlev : level J (fun I => len I * G I ^ p) ≤ W := (level_le_vsup J _).trans (vsup_le hV (J+1))
  have hone : ∀ I : Node, len I * G I ^ p ≤ W := fun I => by
    have := hV {I} (by simp)
    rw [Finset.sum_singleton] at this; rw [mul_comm]; exact this
  calc level J (fun I => len I * (len I * G I)) ≤ level J fun I => (1+W)/a^2 * (len I + len I * G I ^ p) :=
        level_mono J fun I hI => by
          have h1 := mul_le_mul_of_nonneg_left (below hp a1 (len_pos I) (hJ2 I hI) (rel_nonneg _ I) (hone I)) (len_pos I).le
          exact h1.trans_eq (by ring)
    _ = (1+W)/a^2 * (1 + level J fun I => len I * G I ^ p) := by rw [level_mul, level_add]; congr 2; exact level_len J
    _ ≤ (1+W)/a^2 * (1 + W) := by gcongr
    _ = _ := by ring

/-- **The rate.** Only disjoint dyadic intervals are used. -/
theorem rate {p W : ℝ} (hp : 2/3 < p) (hW : 0 ≤ W) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, Dens f →
    (∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, rel (fun x => f x ^ 2) I ^ p * len I ≤ W) →
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨C, hC, H⟩ := sum_rate hp hW
  refine ⟨C + (1+W)^2, by positivity, fun n hn f h hV => ?_⟩
  rw [risk_eq h.sqDens, add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add (H n hn f h hV _ (fun I _ _ hx hθ => err_le h.sqDens hn I hx hθ) _)
    (rest_rate hp hn h hV (Nat.le_pow_clog one_lt_two _)))

end NoLog
