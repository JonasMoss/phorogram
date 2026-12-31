import ShortBins.Ceiling
import ShortBins.Decide
import ShortBins.Spread
import Tolerance.Budget
import Mathlib.Tactic

/-! # Every partition in natural units

The best number of bins is `best f u` with u = n² w, and the unit of loss is `unit f u`. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

variable {n : ℕ} {f g : ℝ → ℝ} {w u ε : ℝ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The constant of the squared bias. -/
def cst (f : ℝ → ℝ) : ℝ := (FewKnots.slopeI f)^3/12

/-- The best number of bins for u = n² w. -/
def best (f : ℝ → ℝ) (u : ℝ) : ℝ := (cst f*u/2)^(1/3:ℝ)

/-- The least loss for u = n² w. -/
def unit (f : ℝ → ℝ) (u : ℝ) : ℝ := cst f/best f u^2

theorem cst_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < cst f := by
  have : 0 < FewKnots.slopeI f := Tolerance.slopeInt_pos h hne
  unfold cst; positivity

theorem best_pos (hc : 0 < cst f) (hu : 0 < u) : 0 < best f u := by unfold best; positivity
theorem unit_pos (hc : 0 < cst f) (hu : 0 < u) : 0 < unit f u := by
  have := best_pos hc hu; unfold unit; positivity

theorem best_cube (hc : 0 < cst f) (hu : 0 < u) : best f u^3 = cst f*u/2 := by
  rw [best, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- The price of a short bin. -/
theorem price (hc : 0 < cst f) (hu : 0 < u) : 4/u = unit f u*(2/best f u) := by
  have h1 := best_pos hc hu
  have h2 := best_cube hc hu
  have h3 : unit f u*(2/best f u) = 2*cst f/best f u^3 := by unfold unit; field_simp
  rw [h3, h2]; field_simp; ring

/-- The part of the integral of f² that the score of a partition misses. -/
def risk (f : ℝ → ℝ) (X : Fin n → ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  square (ext f) (0, 1) - total (gain X) l

theorem risk_eq (h : H1Density f) (hl : Chain w 0 1 l) (hw : 0 < w) : risk f X l =
    total (bias (ext f)) l - total (noise (ext f) X) l - 2*total (cross (ext f) X) l :=
  hl.gain_eq hw h.dens.cont

theorem chain_fact (h : H1Density f) (hc : 0 < cst f) (hu : 0 < u) (hw : 0 < w) (hl : Chain w 0 1 l)
    {F β Y : ℝ} (hY : 0 ≤ Y) {m₀ : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) (hβ : F^2*β ≤ ε*(4/u))
    (hB : (cst f - ε*cst f)/(max (longs β l + 1) m₀ : ℕ)^2 ≤
      total (bias (ext f)) l + F^2*β*l.length)
    (hN : total (noise (ext f) X) l ≤
      4/u*(min ((l.length:ℝ) - longs β l) ((l.length+1)/2) + 3*ε*l.length) + Y)
    (hC : |2*total (cross (ext f) X) l| ≤ Y) :
    ∃ y, Fact (l.length/best f u) y (risk f X l/unit f u) (total (noise (ext f) X) l/unit f u)
      (total (bias (ext f)) l/unit f u) (2*total (cross (ext f) X) l/unit f u)
      (8*ε*(l.length/best f u) + 4*(m₀+1)/best f u + Y/unit f u) := by
  have hb := best_pos hc hu
  have hr := unit_pos hc hu
  have hm : (longs β l:ℝ) ≤ l.length := by exact_mod_cast longs_le β l
  have hm0 : (0:ℝ) ≤ longs β l := by positivity
  set b := best f u
  set r := unit f u
  set k := l.length
  set M := max (longs β l + 1) m₀ with hMdef
  have hM : (0:ℝ) < M := by
    have : 0 < M := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
    exact_mod_cast this
  have hM1 : (M:ℝ) ≤ longs β l + 1 + m₀ := by
    have : M ≤ longs β l + 1 + m₀ := max_le (by omega) (by omega)
    exact_mod_cast this
  have hM2 : (longs β l:ℝ) + 1 ≤ M := by exact_mod_cast le_max_left (longs β l + 1) m₀
  refine ⟨(1+ε)*M/b, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [risk_eq h hl hw]; ring
  · rw [abs_div, abs_of_pos hr]
    have : |2*total (cross (ext f) X) l|/r ≤ Y/r := by gcongr
    have : 0 ≤ 8*ε*(k/b) + 4*(m₀+1)/b := by positivity
    linarith
  · -- the squared error
    have h1 : total (noise (ext f) X) l/r ≤ 2/b*(min ((k:ℝ) - longs β l) ((k+1)/2) + 3*ε*k) + Y/r := by
      rw [div_le_iff₀ hr]
      refine hN.trans_eq ?_
      rw [price hc hu]
      change r*(2/b)*_ + Y = _
      field_simp
    refine h1.trans ?_
    have h2 : min ((k:ℝ) - longs β l) ((k+1)/2) ≤
        b*min (k/b - (1+ε)*M/b) (k/b/2) + ε*k + 2*(m₀+1) := by
      rw [mul_min_of_nonneg _ _ hb.le]
      have e1 : b*(k/b - (1+ε)*M/b) = k - (1+ε)*M := by field_simp
      have e2 : b*(k/b/2) = k/2 := by field_simp
      rw [e1, e2, add_assoc, ← min_add_add_right]
      refine min_le_min ?_ ?_
      · nlinarith
      · have : 0 ≤ ε*k := by positivity
        have : (0:ℝ) ≤ m₀ := by positivity
        linarith
    have h3 : 2/b*(min ((k:ℝ) - longs β l) ((k+1)/2) + 3*ε*k) ≤
        2/b*(b*min (k/b - (1+ε)*M/b) (k/b/2) + ε*k + 2*(m₀+1) + 3*ε*k) := by gcongr
    have e : 2/b*(b*min (k/b - (1+ε)*M/b) (k/b/2) + ε*k + 2*(m₀+1) + 3*ε*k) =
        2*min (k/b - (1+ε)*M/b) (k/b/2) + 8*ε*(k/b) + 4*(m₀+1)/b := by field_simp; ring
    linarith
  · exact div_nonneg (hl.total_nonneg hw.le fun e he => noise_nonneg he) hr.le
  · have h1 : 1/((1+ε)*M/b)^2 ≤ (cst f - ε*cst f)/M^2/r := by
      have e1 : (cst f - ε*cst f)/M^2/r = (1-ε)*b^2/M^2 := by
        change _/(cst f/b^2) = _
        field_simp
      rw [e1, div_pow, one_div_div, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ (1-ε)*(1+ε)^2 := by nlinarith [mul_pos hε hε, mul_nonneg hε.le (sub_nonneg.mpr hε1)]
      calc b^2*M^2 = 1*(b^2*M^2) := by ring
        _ ≤ (1-ε)*(1+ε)^2*(b^2*M^2) := by gcongr
        _ = _ := by ring
    have h2 : (cst f - ε*cst f)/M^2/r ≤ total (bias (ext f)) l/r + F^2*β*k/r := by
      rw [← add_div]; gcongr
    have h3 : F^2*β*k/r ≤ 8*ε*(k/b) := by
      rw [div_le_iff₀ hr]
      calc _ ≤ ε*(4/u)*k := by gcongr
        _ = 2*ε*(k/b)*r := by
          rw [price hc hu]; change ε*(r*(2/b))*k = _; ring
        _ ≤ _ := by gcongr; norm_num
    have : 0 ≤ 4*((m₀:ℝ)+1)/b + Y/r := by positivity
    linarith

theorem chain_gain_le (hl : Chain w 0 1 l) (hw : 0 < w) (X : Fin n → ℝ) :
    0 ≤ total (gain X) l ∧ total (gain X) l ≤ 1/w := by
  obtain ⟨c, h1, h2⟩ := to_cuts hl rfl
  rw [← h2, ← gain_cuts (h1.cuts hw)]; exact gain_le hw h1 X

/-- The squared error of any partition, without conditions. -/
theorem noise_top (hD : Dens f g) {F : ℝ} (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w)
    (hl : Chain w 0 1 l) (X : Fin n → ℝ) : total (noise f X) l ≤ 1/w + F^2 := by
  have key {a b : ℝ} {l : List (ℝ × ℝ)} (h : Chain w a b l) (h0 : 0 ≤ a) (h1 : b ≤ 1) :
      total (noise f X) l ≤ total (gain X) l + F^2*(b-a) := by
    induction h with
    | nil a => simp
    | @cons a r b l h t ih =>
      have := t.le hw.le
      have := ih (by linarith) h1
      have := noise_le_gain (X := X) hD hF h0 (show a < r by linarith) (by linarith)
      simp only [total_cons]; linarith
  have h1 := key hl le_rfl le_rfl
  have h2 := (chain_gain_le hl hw X).2
  linarith

end OracleCount.ShortBins
