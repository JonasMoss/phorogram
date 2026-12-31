module

public import StringLines.Lines
import Mathlib.Tactic

/-! # The squared error of the lines for a good sample

`good_bound`: if the counts of the sample and the runs in it are regular, the lines through averages
of the string are close to a steep density in L²[0,1]. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m k : ℕ} {X : Fin n → ℝ} {f d S g : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε σ c L H A M D E R η r x y z a b : ℝ}

/-- The lines, cut to the interval [0,√n]. -/
def pilotLines (n m k : ℕ) (t w : ℕ → ℝ) (x : ℝ) : ℝ := max 0 (min √n (lines m k t w x))

theorem pilotLines_near (h0 : 0 ≤ f x) (h1 : f x ≤ √n) :
    |pilotLines n m k t w x - f x| ≤ |lines m k t w x - f x| := by
  unfold pilotLines
  set l := lines m k t w x
  rcases le_total √(n:ℝ) l with h2 | h2
  · rw [min_eq_left h2, max_eq_right (Real.sqrt_nonneg _), abs_of_nonneg (by linarith)]
    exact (by linarith : √(n:ℝ) - f x ≤ l - f x).trans (le_abs_self _)
  · rw [min_eq_right h2]
    rcases le_total l 0 with h3 | h3
    · rw [max_eq_left h3, zero_sub, abs_neg, abs_of_nonneg h0]
      exact (by linarith : f x ≤ -(l - f x)).trans (neg_le_abs _)
    · rw [max_eq_right h3]

theorem pilotLines_mem (n m k : ℕ) (t w : ℕ → ℝ) (x : ℝ) :
    pilotLines n m k t w x ∈ Icc 0 √n :=
  ⟨le_max_left _ _, max_le (Real.sqrt_nonneg _) (min_le_left _ _)⟩

/-- A bound a inside and a bound b near the two ends. -/
theorem sqDist_ends (hE : 0 ≤ E)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |g x - f x| ≤ a ∨ ((x ≤ E ∨ 1-E ≤ x) ∧ |g x - f x| ≤ b)) :
    sqDist g f ≤ a^2 + 2*E*b^2 := by
  unfold sqDist
  rw [intervalIntegral.integral_of_le zero_le_one]
  let G (x : ℝ) : ℝ := a^2 + ((Icc 0 E).indicator (fun _ => b^2) x +
    (Icc (1-E) 1).indicator (fun _ => b^2) x)
  have i1 (u v : ℝ) : Integrable ((Icc u v).indicator fun _ : ℝ => b^2) (volume.restrict (Ioc 0 1)) :=
    (integrable_const _).indicator measurableSet_Icc
  have i2 := (i1 0 E).add (i1 (1-E) 1)
  have hle : ∫ x in Ioc (0:ℝ) 1, (g x - f x)^2 ≤ ∫ x in Ioc (0:ℝ) 1, G x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_const _).add i2) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
    have n1 : 0 ≤ (Icc 0 E).indicator (fun _ => b^2) x := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have n2 : 0 ≤ (Icc (1-E) 1).indicator (fun _ => b^2) x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    change (g x - f x)^2 ≤ a^2 + (_ + _)
    rcases h x ⟨hx.1.le, hx.2⟩ with h1 | ⟨h2 | h2, h1⟩
    · have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      linarith
    · have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      rw [indicator_of_mem (show x ∈ Icc 0 E from ⟨hx.1.le, h2⟩)]
      nlinarith [sq_nonneg a]
    · have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      rw [indicator_of_mem (show x ∈ Icc (1-E) 1 from ⟨h2, hx.2⟩)]
      nlinarith [sq_nonneg a]
  refine hle.trans ?_
  have key (u v : ℝ) (huv : u ≤ v) :
      ∫ x in Ioc (0:ℝ) 1, (Icc u v).indicator (fun _ => b^2) x ≤ (v-u)*b^2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Measure.real, Measure.restrict_apply measurableSet_Icc]
    refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr huv) ?_
    rw [← Real.volume_Icc]
    exact measure_mono inter_subset_left
  have e : ∫ x in Ioc (0:ℝ) 1, G x = a^2 +
      ((∫ x in Ioc (0:ℝ) 1, (Icc 0 E).indicator (fun _ => b^2) x) +
        ∫ x in Ioc (0:ℝ) 1, (Icc (1-E) 1).indicator (fun _ => b^2) x) := by
    have e1 := integral_add (integrable_const (μ := volume.restrict (Ioc (0:ℝ) 1)) (a^2)) i2
    have e2 := integral_add (i1 0 E) (i1 (1-E) 1)
    simp only [Pi.add_apply] at e1
    rw [e2] at e1
    refine e1.trans ?_
    simp
  rw [e]
  linarith [key 0 E hE, key (1-E) 1 (by linarith)]

theorem small_noise (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hn : 3 ≤ n) (hX : GridErr f n X) (hr : 0 < r) (hr1 : r ≤ 1) (hr3 : r^3 = Real.log n/n) :
    SmallNoise f X (40*M^2) r := by
  intro y z hy hyz hz
  refine (hX.gapErr hf hM hM1 hn hy hyz hz).trans ?_
  have h1 := mass_le hf hM hy hyz hz
  have h0 : 0 ≤ ∫ x in y..z, f x := intervalIntegral.integral_nonneg hyz fun x hx =>
    hf.nonneg x ⟨hy.trans hx.1, hx.2.trans hz⟩
  have hl : 0 ≤ z-y := sub_nonneg.mpr hyz
  set p := ∫ x in y..z, f x
  set l := z-y
  have hr2 : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
  have h2 : √(p*r^3) ≤ M*(r*(l+r)) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc p*r^3 ≤ M*l*r^3 := by gcongr
      _ ≤ M^2*(l*r^3) := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ M) (sub_nonneg.mpr hM1)) (by positivity : 0 ≤ l*r^3)]
      _ ≤ M^2*(r^2*(l+r)^2) := by
        have : l*r^3 ≤ r^2*(l+r)^2 := by
          nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg l), mul_nonneg hl (pow_nonneg hr.le 3), pow_nonneg hr.le 4]
        gcongr
      _ = _ := by ring
  unfold errBound
  rw [← hr3]
  have h3 : √(p*r^3) + r^3 ≤ M*(2*r^2+r*l) := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (sq_nonneg r)]
  calc 40*M*(√(p*r^3) + r^3) ≤ 40*M*(M*(2*r^2+r*l)) := by gcongr
    _ = _ := by ring

/-- What the sample has to satisfy. -/
structure GoodSample (f : ℝ → ℝ) (n k : ℕ) (X : Fin n → ℝ) : Prop where
  inj : Function.Injective X
  err : GridErr f n X
  run : NoRun f k n X

/-- **The squared error for a good sample.** -/
theorem good_bound (T : Taut (upCdf X) (loCdf X) S ε m t w) (h : Steep f d σ c L H)
    (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M) (hn : 3 ≤ n)
    (hnM : 2*M ≤ n) (hnM' : M ≤ √n) (Q : GoodSample f n k X) (hK : 81*M*Real.log n < k)
    (hr : 0 < r) (hr1 : r ≤ 1) (hr3 : r^3 = Real.log n/n) (hrR : r ≤ R) (hεR : ε = R^2)
    (hε : (2*(40*M^2) + 4*(40*M^2)^2/c)*r^2 < ε) (hη : 0 ≤ η)
    (hκ : 2048*M^2*L^2*(Real.log n^3/((n:ℝ)^2*k)) ≤ η^6)
    (hD : D = 2*(1 + 6*(40*M^2+1)/c)) (hsm : 2*(D*R) + (k+2)*(D*r) < 1) :
    sqDist (pilotLines n m k t w) f ≤ (40*M*η + H*((k+1)*(D*r))^2)^2 +
      2*(D*R + (k+1)*(D*r))*(40*M*η + L*(D*R + (k+1)*(D*r)))^2 := by
  have hc := h.c0
  have hA : 0 ≤ 40*M^2 := by positivity
  have hN := small_noise hf hM hM1 hn Q.err hr hr1 hr3
  have hR : 0 < R := hr.trans_le hrR
  have hD0 : 0 < D := by rw [hD]; positivity
  have hk0 : (0:ℝ) < k := by
    refine lt_of_le_of_lt ?_ hK
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  have hk : 0 < k := by exact_mod_cast hk0
  have inner (l : ℕ) (h1 : 1 ≤ l) (h2 : l+1 < m) : t (l+1) - t l ≤ D*r := by
    rw [hD]; exact bin_le T h hf hN hA hr hε h1 h2
  have outer (l : ℕ) (h2 : l < m) : t (l+1) - t l ≤ D*R := by
    rw [hD]; exact end_le T h hf hN hA hr hε h2 hR hrR hεR
  have h0 : t 1 ≤ D*R := by have := outer 0 T.pos; rw [T.zero] at this; simpa using this
  have hrun (i j : ℕ) (hi : 1 ≤ i) (hj : i+j < m) : t (i+j) - t i ≤ j*(D*r) :=
    run_length T fun l h1 h2 => inner l (by omega) (by omega)
  have hlast : 1 - t (m-1) ≤ D*R := by
    have := outer (m-1) (by have := T.pos; omega)
    rwa [show m-1+1 = m by have := T.pos; omega, T.one] at this
  have hDr : 0 < D*r := by positivity
  have hm : k+4 ≤ m := by
    by_contra! hlt
    rcases Nat.lt_or_ge m 2 with h1 | h1
    · have e : m-1 = 0 := by omega
      rw [e, T.zero] at hlast
      have : 0 ≤ ((k:ℝ)+2)*(D*r) := by positivity
      have : 0 < D*R := by positivity
      linarith
    · have h2 := hrun 1 (m-2) le_rfl (by omega)
      rw [show 1+(m-2) = m-1 by omega] at h2
      have h3 : ((m-2:ℕ):ℝ) ≤ k+2 := by exact_mod_cast (by omega : m-2 ≤ k+2)
      have h4 := mul_le_mul_of_nonneg_right h3 hDr.le
      linarith
  obtain ⟨H', -⟩ := one_stretch T h hf hN hA hr hε (by omega)
  have hE0 : 0 ≤ D*R + (k+1)*(D*r) := by positivity
  refine sqDist_ends hE0 fun x hx => ?_
  have hb := pilotLines_near (n := n) (m := m) (k := k) (t := t) (w := w) (hf.nonneg x hx)
    ((hM x hx).trans hnM')
  refine (lines_err T h hf hm hk (κ := 40*M*η) (Λ := (k+1)*(D*r)) (E := D*R + (k+1)*(D*r))
    (fun i h1 h2 => avg_err T h hf H' hM hM1 hn hnM Q.inj Q.err Q.run hK h1 h2 hη hκ)
    (fun i h1 h2 => ?_) ?_ ?_ hx).imp hb.trans fun h3 => ⟨h3.1, hb.trans h3.2⟩
  · have := hrun i (k+1) h1 (by omega)
    push_cast at this; exact this
  · have := hrun 1 (k+1) le_rfl (by omega)
    rw [show 1+(k+1) = 2+k by omega] at this
    push_cast at this; linarith
  · have := hrun (m-2-k) (k+1) (by omega) (by omega)
    rw [show m-2-k+(k+1) = m-1 by omega] at this
    push_cast at this; linarith

end OracleCount.StringLines
