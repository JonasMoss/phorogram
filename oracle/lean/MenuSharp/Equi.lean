module

public import MenuSharp.Ratio
public import EqualSpacing.Main
import EqualSpacing.Hit
import Mathlib.Tactic

/-! # The place of the highest point is spread evenly over the residues

`equi`: the chances of the places of the highest point of n steps change slowly. So the mean of a
periodic function at this place is close to its mean over a period. `tauber`: a sequence whose
geometric means are at most 0 is small infinitely often. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem tele (u : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Finset.range n, (u j - u (j+1)) = u 0 - u n :=
  Finset.sum_range_sub' u n

theorem tele_from (u : ℕ → ℝ) (h : ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (if h ≤ j then u j - u (j+1) else 0) ≤ u h - u (max h n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h1
    · rw [max_eq_right h1] at ih; rw [max_eq_right (by omega)]; linarith
    · rw [max_eq_left (by omega)] at ih ⊢; linarith

/-- The change of the chances. -/
theorem half_change {n h : ℕ} (hn : 2*h ≤ n) :
    ∑ j ∈ Finset.range n, (upR j - upR (j+1)) * upR (n-1-j) ≤ 2*upR h := by
  have h1 (j : ℕ) (_ : j ∈ Finset.range n) : (upR j - upR (j+1)) * upR (n-1-j) ≤
      (upR j - upR (j+1)) * upR h + if h ≤ j then upR j - upR (j+1) else 0 := by
    have h2 : 0 ≤ upR j - upR (j+1) := sub_nonneg.2 (upR_anti (Nat.le_succ j))
    have h3 := upR_le_one (n-1-j)
    have h4 := upR_pos h
    split_ifs with h5
    · nlinarith
    · have : upR (n-1-j) ≤ upR h := upR_anti (by omega)
      rw [add_zero]; exact mul_le_mul_of_nonneg_left this h2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tele]
  have h2 := tele_from upR h n
  have h3 := upR_pos (max h n)
  have h4 := upR_pos n
  have h5 := upR_le_one 0
  have h6 := upR_pos h
  nlinarith

theorem change {n h : ℕ} (hn : 2*h ≤ n) :
    ∑ j ∈ Finset.range n, |upR (j+1) * upR (n-(j+1)) - upR j * upR (n-j)| ≤ 4*upR h := by
  have h1 (j : ℕ) (hj : j ∈ Finset.range n) :
      |upR (j+1) * upR (n-(j+1)) - upR j * upR (n-j)| ≤
        (upR j - upR (j+1)) * upR (n-1-j) +
          (upR (n-1-j) - upR (n-1-j+1)) * upR (n-1-(n-1-j)) := by
    have hj' := Finset.mem_range.1 hj
    rw [show n-(j+1) = n-1-j by omega, show n-1-j+1 = n-j by omega, show n-1-(n-1-j) = j by omega]
    have h2 : 0 ≤ upR j - upR (j+1) := sub_nonneg.2 (upR_anti (Nat.le_succ j))
    have h3 : 0 ≤ upR (n-1-j) - upR (n-j) := sub_nonneg.2 (upR_anti (by omega))
    have h4 := upR_pos j
    have h5 := upR_pos (n-1-j)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h2 h5.le, mul_nonneg h3 h4.le]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun i => (upR i - upR (i+1)) * upR (n-1-i)) n]
  linarith [half_change hn]

/-- **The place of the highest point and a periodic function.** -/
theorem equi {n h P : ℕ} {F : ℕ → ℝ} {T : ℝ} (hn : 2*h ≤ n) (hP : 0 < P)
    (hF : ∀ j, F (j+P) = F j) (h0 : ∀ j, 0 ≤ F j) (hT : ∀ j, F j ≤ T) :
    ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) * F j ≤
      (∑ r ∈ Finset.range P, F r)/P + 5*T*P*upR h := by
  let a : ℕ → ℝ := fun j => upR j * upR (n-j)
  have ha (j : ℕ) : 0 ≤ a j := (mul_pos (upR_pos _) (upR_pos _)).le
  have hT0 : 0 ≤ T := (h0 0).trans (hT 0)
  have hP0 : (0:ℝ) < P := by exact_mod_cast hP
  let E : ℕ → ℝ := fun r => ∑ j ∈ Finset.range (n+1), a j * F (j+r)
  have step (r : ℕ) : E r ≤ E (r+1) + 5*T*upR h := by
    have e1 : E r = ∑ j ∈ Finset.range n, a (j+1) * F (j+1+r) + a 0 * F (0+r) :=
      Finset.sum_range_succ' _ _
    have e2 : E (r+1) = ∑ j ∈ Finset.range n, a j * F (j+1+r) + a n * F (n+(r+1)) := by
      simp only [E]
      rw [Finset.sum_range_succ]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by congr 2; ring
    have e3 : ∑ j ∈ Finset.range n, a (j+1) * F (j+1+r) ≤
        ∑ j ∈ Finset.range n, a j * F (j+1+r) + T * (4*upR h) := by
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (change hn) hT0) _)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := le_abs_self (a (j+1) - a j)
      have h2 := abs_nonneg (a (j+1) - a j)
      have h3 : (a (j+1) - a j) * F (j+1+r) ≤ T * |a (j+1) - a j| := by
        nlinarith [h0 (j+1+r), hT (j+1+r)]
      change _ ≤ a j * F (j+1+r) + T * |a (j+1) - a j|
      linarith
    have e4 : a 0 ≤ upR h := by
      have h1 := upR_le_one 0
      have h2 : upR (n-0) ≤ upR h := upR_anti (by omega)
      have h3 := upR_pos (n-0)
      simp only [a]; nlinarith [upR_pos 0]
    have e5 := mul_nonneg (ha n) (h0 (n+(r+1)))
    have e6 : a 0 * F (0+r) ≤ T * upR h := by
      nlinarith [ha 0, h0 (0+r), hT (0+r)]
    rw [e1, e2]; linarith
  have h5 : 0 ≤ 5*T*upR h := by have := upR_pos h; positivity
  have steps (r : ℕ) : E 0 ≤ E r + r*(5*T*upR h) := by
    induction r with
    | zero => simp
    | succ r ih => push_cast; linarith [step r]
  have hper (j : ℕ) : ∑ r ∈ Finset.range P, F (j+r) = ∑ r ∈ Finset.range P, F r := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      have h1 := Finset.sum_range_succ (fun r => F (j+r)) P
      have h2 := Finset.sum_range_succ' (fun r => F (j+r)) P
      rw [hF j, h2] at h1
      simp only [add_zero, ← add_assoc] at h1
      rw [← add_right_cancel h1]
      exact Finset.sum_congr rfl fun r _ => by congr 1; ring
  have hsum : ∑ r ∈ Finset.range P, E r = ∑ r ∈ Finset.range P, F r := by
    simp only [E]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hper]
    rw [← Finset.sum_mul, upR_total, one_mul]
  have h6 : (P:ℝ) * E 0 ≤ ∑ r ∈ Finset.range P, F r + P * (P*(5*T*upR h)) := by
    rw [← hsum]
    calc (P:ℝ)*E 0 = ∑ _r ∈ Finset.range P, E 0 := by simp
      _ ≤ ∑ r ∈ Finset.range P, (E r + P*(5*T*upR h)) := Finset.sum_le_sum fun r hr =>
          (steps r).trans (add_le_add_right (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.1 hr).le) h5) _)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have h7 : E 0 ≤ (∑ r ∈ Finset.range P, F r)/P + P*(5*T*upR h) := by
    rw [div_add' _ _ _ hP0.ne', le_div_iff₀ hP0]; linarith
  have e : E 0 = ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) * F j := rfl
  rw [← e]; linarith

theorem upR_tendsto : Tendsto upR atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := upR_upper
  refine squeeze_zero (fun n => (upR_pos n).le) h ?_
  refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- **From geometric means to single terms.** -/
theorem tauber {c : ℕ → ℝ} (hs : ∀ q : ℝ, 0 < q → q < 1 → Summable fun m => (1-q)*q^m*c m)
    (h : ∀ q : ℝ, 0 < q → q < 1 → ∑' m, (1-q)*q^m*c m ≤ 0) {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ c m ≤ ε := by
  by_contra hno
  push Not at hno
  let A := ∑ m ∈ Finset.range m₀, |c m - ε|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (1-q)*A < ε := by
    refine ⟨1 - min (1/2) (ε/(2*(A+1))), ?_, ?_, ?_⟩
    · linarith [min_le_left (1/2:ℝ) (ε/(2*(A+1)))]
    · have : 0 < min (1/2:ℝ) (ε/(2*(A+1))) := by positivity
      linarith
    · have h1 := min_le_right (1/2:ℝ) (ε/(2*(A+1)))
      have h2 : ε/(2*(A+1))*A < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      nlinarith
  have hw := EqualSpacing.hasSum_weight hq0 hq1
  have h1 := (hs q hq0 hq1).sub (hw.summable.mul_right ε)
  have h2 : ∑' m, ((1-q)*q^m*c m - (1-q)*q^m*ε) ≤ -ε := by
    rw [(hs q hq0 hq1).tsum_sub (hw.summable.mul_right ε), tsum_mul_right, hw.tsum_eq]
    linarith [h q hq0 hq1]
  have h3 : -((1-q)*A) ≤ ∑' m, ((1-q)*q^m*c m - (1-q)*q^m*ε) := by
    refine le_trans ?_ (h1.sum_le_tsum (Finset.range m₀) fun m hm => ?_)
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      have h4 : q^m ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h5 : 0 < q^m := pow_pos hq0 m
      have h6 := neg_abs_le (c m - ε)
      have h7 := abs_nonneg (c m - ε)
      have h8 : -|c m - ε| ≤ q^m*(c m - ε) := by nlinarith
      nlinarith
    · have h4 := hno m (by simpa using hm)
      have h5 : 0 < q^m := pow_pos hq0 m
      have : 0 ≤ (1-q)*q^m*(c m - ε) :=
        mul_nonneg (mul_nonneg (by linarith) h5.le) (by linarith)
      linarith
  linarith

end OracleCount.MenuSharp
