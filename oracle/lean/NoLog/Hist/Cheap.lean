import NoLog.Main
import NoLog.Hist.Cut

/-! # The densities of the class have a cheap tree

`cheap_rate`: for a density with V_p(f²) ≤ W, p > 2/3, some tree has cuts that cost at most C n^(-2/3) together at the price
t(x) h/n, and leaves at most that much energy. Here h is the mean of f over I and x = n |I| h. -/

open MeasureTheory Set
noncomputable section
namespace NoLog
open SampleTree Survey

variable {n : ℕ} {f : ℝ → ℝ}

/-- The mean of (f - h)² over I. -/
def energy (f : ℝ → ℝ) (I : Node) : ℝ := spread f (start I) (start I + len I) ^ 2

lemma energy_nil (f : ℝ → ℝ) : energy f [] = res 0 f := by
  rw [energy, spread_nil, Real.sq_sqrt (res_nonneg 0 f)]

lemma energy_cons (f : ℝ → ℝ) (c : Bool) (I : Node) : energy f (c :: I) = energy (half c f) I := by
  rw [energy, energy, spread_cons]

/-- The energy of an interval is the squared step and the mean energy of the halves. -/
lemma energy_split (h : Sq f) (I : Node) :
    energy f I = step I f ^ 2 + (energy f (I ++ [false]) + energy f (I ++ [true])) / 2 := by
  induction I generalizing f with
  | nil =>
    have h1 := loss_eq 1 h (avg f) 0
    have h2 := dev h (avg f)
    have e : (fun x => (avg f + ∑ I ∈ words 1, (0 : Node → ℝ) I * wave I x - f x)^2) = fun x => (f x - avg f)^2 := by
      funext x; simp; ring
    rw [e, h2] at h1
    simp only [List.nil_append, energy_cons, energy_nil]
    simp [words, len, res] at h1 ⊢; linarith
  | cons c I ih => simp only [List.cons_append, energy_cons, step]; exact ih (h.half c)

/-- **Where the density is high, the energy is small.** -/
lemma energy_height (h : Four f) (I : Node) : energy f I * height f I ^ 2 ≤ energy (fun x => f x ^ 2) I := by
  induction I generalizing f with
  | nil =>
    rw [energy_nil, energy_nil, height_nil]
    set a := √(avg fun x => f x ^ 2) with ha
    have h1 := dev h.two 0
    simp only [sub_zero] at h1
    have r0 := res_nonneg 0 f
    have a0 : 0 ≤ a := Real.sqrt_nonneg _
    have a2 : a^2 = avg fun x => f x ^ 2 := Real.sq_sqrt (by rw [h1]; positivity)
    have h2 := dev h.two a
    have h4 : res 0 f ≤ avg fun x => (f x - a)^2 := by rw [h2]; linarith [sq_nonneg (avg f - a)]
    have i4 : Integrable (fun x => (f x ^ 2 - a^2)^2) unit := (h.four.sub (.const (a^2))).int_sq
    have e : res 0 (fun x => f x ^ 2) = avg fun x => (f x ^ 2 - a^2)^2 := by rw [res, a2]
    have h5 : a^2 * avg (fun x => (f x - a)^2) ≤ avg fun x => (f x ^ 2 - a^2)^2 := by
      rw [← avg_smul]
      refine integral_mono ((h.two.sub (.const a)).int_sq.const_mul _) i4 fun x => ?_
      have hf := h.nonneg x
      change a^2 * (f x - a)^2 ≤ (f x ^ 2 - a^2)^2
      rw [show f x ^ 2 - a^2 = (f x - a) * (f x + a) by ring, mul_pow, mul_comm]
      gcongr; linarith
    have h6 : avg f ^ 2 ≤ a^2 := by rw [a2, h1]; linarith
    calc res 0 f * avg f ^ 2 ≤ avg (fun x => (f x - a)^2) * a^2 := by gcongr; exact r0.trans h4
      _ ≤ _ := by rw [e, mul_comm]; exact h5
  | cons c I ih =>
    have := ih (h.half c)
    rw [energy_cons, energy_cons, half_sq, height_cons]; exact this

/-- The densities satisfy the hypotheses of `cheap_tree`. -/
theorem costs (h : Dens f) {a q L : ℝ} (ha : 0 < a) (hL : 1 ≤ L)
    (hL2 : ∀ g : ℝ, 1 ≤ g → g^(2/3:ℝ) * (1 + Real.log g) ≤ L * g^q) :
    Costs q (5952 * L) (fun I => height f I / (len I * a)) (rel fun x => f x ^ 2)
      (fun I => 5952 * (1 + Real.posLog (height f I / (len I * a))) * (height f I / (len I * a)))
      (fun I => 4 * a^2 * step I f ^ 2) (fun I => 4 * a^2 * energy f I) := by
  have hh := height_nonneg h.nonneg
  have hl := len_pos
  have R0 : ∀ I, 0 ≤ height f I / (len I * a) := fun I => div_nonneg (hh I) (mul_pos (hl I) ha).le
  have hc : ∀ g : ℝ, 1 ≤ g → 1 ≤ g^(2/3:ℝ) ∧ g^(2/3:ℝ) ≤ g ∧ (g^(2/3:ℝ))^3 = g^2 := fun g hg => by
    have g0 : 0 ≤ g := by linarith
    refine ⟨Real.one_le_rpow hg (by norm_num), ?_, ?_⟩
    · nth_rewrite 2 [← Real.rpow_one g]; exact Real.rpow_le_rpow_of_exponent_le hg (by norm_num)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul g0, ← Real.rpow_natCast]; norm_num
  refine ⟨R0, rel_nonneg _, fun I => by unfold energy; positivity, fun I => ?_, fun I => ?_, fun I g hg hr => ?_, fun I g hg hG hr => ?_⟩
  · have := hl I
    rw [(height_child h.two I).1, (height_child h.two I).2, len_child, len_child]; field_simp; ring
  · rw [energy_split h.two I]; ring
  · obtain ⟨c1, c2, -⟩ := hc g hg
    have hR := R0 I
    set R := height f I / (len I * a)
    set c := g^(2/3:ℝ)
    have c0 : 0 < c := by linarith
    have hRc : R ≤ c := (div_le_one c0).1 hr
    have h1 : Real.posLog R ≤ Real.log g := by
      rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hg)]
      exact Real.posLog_le_posLog (by linarith) (hRc.trans c2)
    have hrc : 0 ≤ R / c := by positivity
    calc 5952 * (1 + Real.posLog R) * R ≤ 5952 * (1 + Real.log g) * R := by gcongr
      _ = 5952 * (c * (1 + Real.log g)) * (R / c) := by field_simp
      _ ≤ 5952 * (L * g^q) * (R / c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL2 g hg) (by norm_num)) hrc
      _ = _ := by ring
  · obtain ⟨c1, c2, c3⟩ := hc g hg
    have hR := R0 I; have h0 := hh I; have l0 := hl I
    have e1 := energy_height h.toFour I
    have e0 : 0 ≤ energy f I := sq_nonneg _
    have e2 : a^2 * energy f I * (height f I / (len I * a))^2 ≤ rel (fun x => f x ^ 2) I ^ 2 := by
      calc _ = energy f I * height f I ^ 2 / len I ^ 2 := by field_simp
        _ ≤ energy (fun x => f x ^ 2) I / len I ^ 2 := by gcongr
        _ = _ := by rw [rel, div_pow, energy]
    have hG0 := rel_nonneg (fun x => f x ^ 2) I
    set R := height f I / (len I * a)
    set c := g^(2/3:ℝ)
    have c0 : 0 < c := by linarith
    have hRc : c ≤ R := (one_le_div c0).1 hr
    have e3 : a^2 * energy f I * c^2 ≤ 4 * c * c^2 := by
      calc a^2 * energy f I * c^2 ≤ a^2 * energy f I * R^2 := by gcongr
        _ ≤ (2*g)^2 := e2.trans (by gcongr)
        _ = 4 * c * c^2 := by rw [mul_pow, ← c3]; ring
    have e4 := le_of_mul_le_mul_right e3 (by positivity)
    have e5 : c ≤ L * g^q := by
      have := hL2 g hg
      have := mul_nonneg c0.le (Real.log_nonneg hg)
      linarith
    have : 0 ≤ L * g^q := c0.le.trans e5
    linarith

/-- **A cheap tree for every density of the class.** -/
theorem cheap_rate {p W : ℝ} (hp : 2/3 < p) (hW : 0 ≤ W) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, Dens f →
    (∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, rel (fun x => f x ^ 2) I ^ p * len I ≤ W) →
    ∀ N, ∃ T, Rooted T ∧ ∑ I ∈ words N, len I * (if I ∈ T then
      31 * price ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I) * (height f I / (n * len I)) else 4 * step I f ^ 2) ≤
        C * (n:ℝ)^(-(2/3:ℝ)) := by
  set q := (p + 2/3)/2 with hq
  obtain ⟨L, hL, hL2⟩ := log_pay (q := q) (by rw [hq]; linarith)
  have hqp : q < p := by rw [hq]; linarith
  have hD : 0 < (2:ℝ)^(p-q) - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two (sub_pos.2 hqp))
  set K := 5952 * L with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * 5 + 5 * K / (2^(p-q) - 1) * W, by positivity, fun n hn f h hV N => ?_⟩
  obtain ⟨a, a1, a3, a2⟩ := root hn
  have a0 : 0 < a := by linarith
  obtain ⟨T, hT, hb⟩ := cheap_tree hqp hK0 N (costs h a0 hL hL2) le_rfl
  refine ⟨T, hT, ?_⟩
  rw [a2, mul_one_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (hb.trans ?_)
  · have l0 := len_pos I
    have e4 : (n:ℝ)^(4/3:ℝ) = a^4 := by
      rw [← a3, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]; norm_num
    have eR : n * len I * height f I / ((n:ℝ)^(4/3:ℝ) * len I ^ 2) = height f I / (len I * a) := by
      rw [e4, ← a3]; field_simp
    rw [price, eR, ← len]
    split_ifs
    · rw [← a3]; field_simp; ring
    · ring
  · simp only [Real.one_rpow, mul_one]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (vsup_le hV N) (by positivity))
    have := phi_le (height f [] / (len [] * a) / 1)
      (div_nonneg (div_nonneg (height_nonneg h.nonneg _) (mul_pos (len_pos _) a0).le) zero_le_one)
    gcongr

end NoLog
