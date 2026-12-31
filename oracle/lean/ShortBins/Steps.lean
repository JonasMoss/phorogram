import ShortBins.Split
import FewKnots.Steps
import Mathlib.Tactic

/-! # Short bins do not help the approximation

Drop the bins of width at most β and let their neighbours grow. The squared bias grows by at most
F²β per dropped bin (`merge`). So a partition with m long bins has a squared bias of about
I³/(12 m²) at least (`bias_lower`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot BinNumber

variable {f g : ℝ → ℝ} {w a b r β F : ℝ} {l : List (ℝ × ℝ)}

/-- The number of bins wider than β. -/
def longs (β : ℝ) : List (ℝ × ℝ) → ℕ
  | [] => 0
  | e :: l => (if β < e.2 - e.1 then 1 else 0) + longs β l

theorem longs_le (β : ℝ) (l : List (ℝ × ℝ)) : longs β l ≤ l.length := by
  induction l with
  | nil => simp [longs]
  | cons e l ih => simp only [longs, List.length_cons]; split_ifs <;> omega

theorem bias_nonneg {e : ℝ × ℝ} (h : e.1 ≤ e.2) : 0 ≤ bias f e := SharpRisk.bias_nonneg h

theorem Chain.nil_eq (h : Chain w a b []) : a = b := by
  generalize he : ([] : List (ℝ × ℝ)) = l at h
  induction h with
  | nil a => rfl
  | cons h t ih => simp at he

theorem Chain.total_nonneg (h : Chain w a b l) (hw : 0 ≤ w) {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ e : ℝ × ℝ, e.1 ≤ e.2 → 0 ≤ φ e) : 0 ≤ total φ l := by
  induction h with
  | nil a => simp
  | cons h t ih => rw [total_cons]; exact add_nonneg (hφ _ (by simp only; linarith)) ih

theorem const_le (hf : Continuous f) (h : a ≤ r) (h0 : ∀ x, 0 ≤ f x)
    (hF : ∀ x ∈ Icc a r, f x ≤ F) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ F) :
    ∫ x in a..r, (v - f x)^2 ≤ F^2*(r-a) := by
  have := intervalIntegral.integral_mono_on (μ := volume) h
    (Continuous.intervalIntegrable (u := fun x => (v - f x)^2) (by fun_prop) _ _)
    (intervalIntegrable_const (c := F^2)) fun x hx => by
      have := hF x hx
      have := h0 x
      exact sq_le_sq' (by linarith) (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem avg_mem (hf : Continuous f) (h : a < r) (h0 : ∀ x, 0 ≤ f x) (hF : ∀ x ∈ Icc a r, f x ≤ F) :
    0 ≤ (prim f r - prim f a)/(r-a) ∧ (prim f r - prim f a)/(r-a) ≤ F := by
  have hr := sub_pos.mpr h
  rw [prim_sub hf]
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg_of_forall h.le h0) hr.le, ?_⟩
  rw [div_le_iff₀ hr]
  have := intervalIntegral.integral_mono_on (μ := volume) h.le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (c := F)) hF
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem bias_avg : bias f (a, r) = ∫ x in a..r, ((prim f r - prim f a)/(r-a) - f x)^2 := by
  rw [bias, SharpRisk.bias]; congr 1; ext x; ring

theorem merge (hw : 0 < w) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hβ : 0 ≤ β)
    (h : Chain w a b l) : (∀ x ∈ Icc a b, f x ≤ F) → l = [] ∨ ∃ r v l', w ≤ r - a ∧ 0 ≤ v ∧ v ≤ F ∧
      Chain w r b l' ∧ l'.length ≤ longs β l ∧
      (∫ x in a..r, (v - f x)^2) + total (bias f) l' ≤ total (bias f) l + F^2*β*l.length := by
  induction h with
  | nil a => exact fun _ => .inl rfl
  | @cons a r b l h t ih =>
    intro hF
    have har : a < r := by linarith
    have hrb := t.le hw.le
    have hF1 : ∀ x ∈ Icc a r, f x ≤ F := fun x hx => hF x ⟨hx.1, hx.2.trans hrb⟩
    obtain ⟨v0, v1⟩ := avg_mem hf har h0 hF1
    have hp : 0 ≤ F^2*β := by positivity
    refine .inr ?_
    simp only [total_cons, longs, List.length_cons]
    push_cast
    rcases ih fun x hx => hF x ⟨har.le.trans hx.1, hx.2⟩ with rfl | ⟨r', v, l', a1, a2, a3, a4, a5, a6⟩
    · refine ⟨r, _, [], h, v0, v1, t, by simp, ?_⟩
      rw [← bias_avg]; simp; positivity
    · have hs := const_le hf har.le h0 hF1 a2 a3
      by_cases hl : β < r - a
      · refine ⟨r, _, (r, r')::l', h, v0, v1, .cons a1 a4, by simp [hl]; omega, ?_⟩
        rw [← bias_avg, total_cons]
        have : bias f (r, r') ≤ ∫ x in r..r', (v - f x)^2 := bias_le hf (by linarith) v
        linarith
      · refine ⟨r', v, l', by linarith, a2, a3, a4, by simpa [hl] using a5, ?_⟩
        have e : ∫ x in a..r', (v - f x)^2 = (∫ x in a..r, (v - f x)^2) + ∫ x in r..r', (v - f x)^2 :=
          (intervalIntegral.integral_add_adjacent_intervals
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
        have h1 := bias_nonneg (f := f) (e := (a, r)) har.le
        have h2 := mul_le_mul_of_nonneg_left (not_lt.mp hl) (sq_nonneg F)
        rw [e]; linarith

theorem Chain.stepBias (h : Chain w 0 1 l) (hw : 0 < w) :
    ∃ B, FreePartition B ∧ B.card ≤ l.length ∧ FewKnots.stepBias f B = total (bias f) l := by
  obtain ⟨c, h1, h2⟩ := to_cuts h rfl
  have hC := h1.cuts hw
  refine ⟨cutBins c, hC.free, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · rw [FewKnots.stepBias, hC.sum fun e => SharpRisk.bias f e.1 e.2]; exact h2 (bias f)

/-- **The squared bias of a partition with few long bins.** -/
theorem bias_lower (h : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {ε : ℝ}
    (hε : 0 < ε) : ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ (w β : ℝ) (l : List (ℝ × ℝ)), 0 < w → 0 ≤ β → Chain w 0 1 l →
      ((FewKnots.slopeI f)^3/12 - ε)/(max (longs β l + 1) m₀ : ℕ)^2 ≤
        total (bias (ext f)) l + F^2*β*l.length := by
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp (FewKnots.best_steps_lower h hε)
  refine ⟨max m₀ 1, by omega, fun w β l hw hβ hl => ?_⟩
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact hF x hx
  rcases merge hw h.dens.cont h.dens.nonneg hβ hl hF' with rfl | ⟨r, v, l', a1, a2, a3, a4, a5, a6⟩
  · exact absurd hl.nil_eq (by norm_num)
  · obtain ⟨B, b1, b2, b3⟩ := Chain.stepBias (f := ext f) (.cons a1 a4) hw
    rw [FewKnots.stepBias_ext b1] at b3
    have := hm (max (longs β l + 1) (max m₀ 1)) (by omega) B b1
      (b2.trans (by simp only [List.length_cons]; omega))
    refine this.trans ?_
    rw [b3, total_cons]
    have : bias (ext f) (0, r) ≤ ∫ x in (0:ℝ)..r, (v - ext f x)^2 :=
      bias_le h.dens.cont (by linarith) v
    linarith

end OracleCount.ShortBins
