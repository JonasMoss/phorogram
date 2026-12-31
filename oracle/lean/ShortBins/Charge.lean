import ShortBins.Grid
import ShortBins.Fit
import CountCurve.HalfGap
import Mathlib.Tactic

/-! # A charge on the short bins

The rule adds to the training score twice the part of the score that comes from the fitted bins of
width at most 1/n. On a sample without crowded intervals this misses the true gap by a small
amount per occupied bin (`charge_err`). And the loss grows at least like the number of bins times
1/(n² w) (`many_lose`). -/

open MeasureTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open ClosePair GeneralPilot SharpRisk BinNumber CountCurve FrequencyRule

variable {n k : ℕ} {f : ℝ → ℝ} {w a b F M s τ : ℝ} {X : Fin n → ℝ}

/-- The squared heights times the widths, summed over the bins of width at most 1/n. With N
observations in a bin of width l the term is N²/(n² l). -/
def shortPart (X : Fin n → ℝ) (c : Fin (k+1) → ℝ) : ℝ :=
  ∑ j : Fin k, if c j.succ - c j.castSucc ≤ 1/n then
    sampleMass X (c j.castSucc) (c j.succ)^2/(c j.succ - c j.castSucc) else 0

/-- No interval of length 1/n has more than M observations, and every interval has the right mass up to s. -/
structure Tame (f : ℝ → ℝ) (M s : ℝ) (X : Fin n → ℝ) : Prop where
  few : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1/n → (pts X a b : ℝ) ≤ M
  close : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |massErr f X a b| ≤ s

theorem Tame.wide (h : Tame f M s X) : ∀ (m : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ m*(1/n) →
    (pts X a b : ℝ) ≤ m*M := by
  intro m
  induction m with
  | zero =>
    intro a b h0 h1 h2 h3
    have : b = a := by push_cast at h3; linarith
    subst this
    have e : pts X b b = 0 := by
      rw [pts, card_eq_zero, inside, filter_eq_empty_iff]
      intro i _ hi; simp only [Set.Ico_self, Set.mem_empty_iff_false] at hi
    simp [e]
  | succ m ih =>
    intro a b h0 h1 h2 h3
    push_cast at h3 ⊢
    have hn : (0:ℝ) ≤ 1/n := by positivity
    rcases le_total (b - a) (1/n) with hb | hb
    · have := h.few a b h0 h1 h2 hb
      have hM : 0 ≤ M := (Nat.cast_nonneg _).trans this
      nlinarith [show (0:ℝ) ≤ m*M by positivity]
    · have e := pts_add (X := X) (show a ≤ a + 1/n by linarith) (show a + 1/n ≤ b by linarith)
      have h4 := h.few a (a+1/n) h0 (by linarith) (by linarith) (by linarith)
      have h5 := ih (a+1/n) b (by linarith) (by linarith) h2 (by linarith)
      linarith

/-- The true mass of an interval is at most F times its length. -/
theorem true_mass (h : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (h0 : 0 ≤ a) (h1 : a ≤ b)
    (h2 : b ≤ 1) : 0 ≤ prim f b - prim f a ∧ prim f b - prim f a ≤ F*(b-a) := by
  have hD := h.dens
  rw [← CountCurve.prim_ext (f := f) ⟨h0.trans h1, h2⟩, ← CountCurve.prim_ext (f := f) ⟨h0, h1.trans h2⟩,
    prim_sub hD.cont]
  refine ⟨intervalIntegral.integral_nonneg_of_forall h1 hD.nonneg, ?_⟩
  have := intervalIntegral.integral_mono_on h1 (hD.cont.intervalIntegrable _ _)
    (_root_.intervalIntegrable_const (μ := volume) (c := F)) fun x hx => by
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨h0.trans hx.1, hx.2.trans h2⟩
      rw [ext_eq hx']; exact hF x hx'
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- One bin: the part of the gap that the charge misses. -/
theorem bin_err (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    (hX : Tame f M s X) (h0 : 0 ≤ a) (h1 : a < b) (h2 : b ≤ 1) :
    |sampleMass X a b/(b-a)*massErr f X a b -
      (if b - a ≤ 1/n then sampleMass X a b^2/(b-a) else 0)| ≤
      (2*M*s + F*M/n)*(if pts X a b = 0 then 0 else 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 < b - a := sub_pos.mpr h1
  obtain ⟨p0, p1⟩ := true_mass h hF h0 h1.le h2
  have hs : 0 ≤ s := (abs_nonneg _).trans (hX.close a b h0 h1.le h2)
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hX.few 0 0 le_rfl le_rfl zero_le_one (by simp))
  by_cases hz : pts X a b = 0
  · have : sampleMass X a b = 0 := by rw [mass_pts, hz]; simp
    rw [this, ite_eq_left hz]; simp
  rw [ite_eq_right hz, mul_one]
  have u0 : 0 ≤ sampleMass X a b := by rw [mass_pts]; positivity
  split_ifs with hs'
  · have e : sampleMass X a b/(b-a)*massErr f X a b - sampleMass X a b^2/(b-a) =
        -(sampleMass X a b*((prim f b - prim f a)/(b-a))) := by unfold massErr; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    have h3 : (prim f b - prim f a)/(b-a) ≤ F := by rw [div_le_iff₀ hl]; exact p1
    have h4 : sampleMass X a b ≤ M/n := by
      rw [mass_pts]; have := hX.few a b h0 h1.le h2 hs'; gcongr
    calc _ ≤ M/n*F := by gcongr
      _ = F*M/n := by ring
      _ ≤ _ := by linarith [show 0 ≤ 2*M*s by positivity]
  · push Not at hs'
    rw [sub_zero, abs_mul, abs_of_nonneg (by positivity)]
    have h3 : sampleMass X a b/(b-a) ≤ 2*M := by
      rw [div_le_iff₀ hl, mass_pts, div_le_iff₀ hn']
      have g1 := hX.wide ⌈(b-a)*n⌉₊ a b h0 h1.le h2 (by
        rw [mul_one_div, le_div_iff₀ hn']; exact Nat.le_ceil _)
      have g2 := (Nat.ceil_lt_add_one (show 0 ≤ (b-a)*n by positivity)).le
      have g3 : 1 ≤ (b-a)*n := by rw [div_lt_iff₀ hn'] at hs'; exact hs'.le
      calc _ ≤ _ := g1
        _ ≤ ((b-a)*n + (b-a)*n)*M := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ 2*M*s := by gcongr; exact hX.close a b h0 h1.le h2
      _ ≤ _ := by linarith [show 0 ≤ F*M/n by positivity]

theorem occupied_le {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c) (X : Fin n → ℝ) :
    ∑ j : Fin k, (if pts X (c j.castSucc) (c j.succ) = 0 then (0:ℝ) else 1) ≤ min (k:ℝ) n := by
  refine le_min ?_ ?_
  · refine (sum_le_card_nsmul _ _ 1 fun j _ => by split_ifs <;> norm_num).trans_eq ?_
    simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (sum_eq_zero fun j _ => ?_).le.trans (by simp)
      rw [ite_eq_left]; simp [pts, inside]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := mass_total hc X
    simp only [mass_pts] at h1
    rw [← Finset.sum_div, div_le_one hn'] at h1
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) h1
    split_ifs with hz
    · positivity
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz

theorem gap_sum {c : Fin (k+1) → ℝ} (h : H1Density f) (hc : BinNumber.Cuts c) :
    gapOf f X (cutBins c)/2 = ∑ j : Fin k, sampleMass X (c j.castSucc) (c j.succ)/
      (c j.succ - c j.castSucc)*massErr f X (c j.castSucc) (c j.succ) := by
  rw [half_gap' h hc, crossErr]; rfl

/-- **The charge misses little of the gap.** -/
theorem charge_err {c : Fin (k+1) → ℝ} (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hX : Tame f M s X) (hc : BinNumber.Cuts c) :
    |gapOf f X (cutBins c)/2 - shortPart X c| ≤ (2*M*s + F*M/n)*min (k:ℝ) n := by
  rw [gap_sum h hc, shortPart, ← Finset.sum_sub_distrib]
  have hs : 0 ≤ s := (abs_nonneg _).trans (hX.close 0 0 le_rfl le_rfl zero_le_one)
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hX.few 0 0 le_rfl le_rfl zero_le_one (by simp))
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => bin_err hn h hF0 hF hX
    (hc.mem j.castSucc).1 (hc.lt j) (hc.mem j.succ).2).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (occupied_le hc X) (by positivity)

/-- On every sample the charge misses at most n + F. -/
theorem charge_crude {c : Fin (k+1) → ℝ} (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hc : BinNumber.Cuts c) :
    |gapOf f X (cutBins c)/2 - shortPart X c| ≤ n + F := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [gap_sum h hc, shortPart, ← Finset.sum_sub_distrib]
  have key (j : Fin k) : |sampleMass X (c j.castSucc) (c j.succ)/(c j.succ - c j.castSucc)*
      massErr f X (c j.castSucc) (c j.succ) - (if c j.succ - c j.castSucc ≤ 1/n then
        sampleMass X (c j.castSucc) (c j.succ)^2/(c j.succ - c j.castSucc) else 0)| ≤
      (n+F)*sampleMass X (c j.castSucc) (c j.succ) := by
    have hl := sub_pos.mpr (hc.lt j)
    obtain ⟨p0, p1⟩ := true_mass h hF (hc.mem j.castSucc).1 (hc.lt j).le (hc.mem j.succ).2
    set a := c j.castSucc
    set b := c j.succ
    have u0 : 0 ≤ sampleMass X a b := by rw [mass_pts]; positivity
    have h3 : (prim f b - prim f a)/(b-a) ≤ F := by rw [div_le_iff₀ hl]; exact p1
    have h3' : 0 ≤ (prim f b - prim f a)/(b-a) := by positivity
    have e : sampleMass X a b/(b-a)*massErr f X a b = sampleMass X a b*(sampleMass X a b/(b-a)) -
        sampleMass X a b*((prim f b - prim f a)/(b-a)) := by unfold massErr; ring
    have h4 := mul_le_mul_of_nonneg_left h3 u0
    have h4' := mul_nonneg u0 h3'
    split_ifs with hs'
    · have e2 : sampleMass X a b^2/(b-a) = sampleMass X a b*(sampleMass X a b/(b-a)) := by ring
      rw [e, e2, abs_le]; constructor <;> nlinarith [mul_nonneg hn'.le u0]
    · push Not at hs'
      have h5 : sampleMass X a b/(b-a) ≤ n := by
        rw [div_lt_iff₀ hn'] at hs'
        rw [div_le_iff₀ hl]
        have := mass_le_one X a b
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 u0
      have h6' := mul_nonneg u0 (div_nonneg u0 hl.le)
      rw [e, sub_zero, abs_le]; constructor <;> nlinarith [mul_nonneg hn'.le u0]
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => key j).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (mass_total hc X)

end OracleCount.ShortBins
