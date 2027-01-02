module
public import Penalised.Mean
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic

/-! Continuity in the slope follows from concavity after subtracting a
common quadratic bound on the slope contribution over all tilings. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {p q s t : ℝ}

private def gap (q s t x y : ℝ) :=
  (1+q)*(s*x^2+t*y^2-(s*x+t*y)^2)/12

private theorem bin_gap_eq (hst : s+t=1) (x y p q : ℝ) (W : Path) (a b : ℝ) :
    s * cost W x p q (a,b) + t * cost W y p q (a,b) =
    cost W (s*x+t*y) p q (a,b) + gap q s t x y * (b-a)^3 := by
  simp only [cost, cross, bias, gap]
  linear_combination (p-(1-q)*noise W (a,b)) * hst

private theorem total_gap {a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (hq : |q| ≤ 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (x y p : ℝ) (W : Path) :
    s * total (cost W x p q) l + t * total (cost W y p q) l ≤
    total (cost W (s*x+t*y) p q) l + gap q s t x y * (b-a)^3 := by
  have hg : 0 ≤ gap q s t x y := by
    have h₁ : 0 ≤ 1+q := by linarith [(abs_le.mp hq).1]
    have h₂ : 0 ≤ s*x^2+t*y^2-(s*x+t*y)^2 := by
      have he : s*x^2+t*y^2-(s*x+t*y)^2 = s*t*(x-y)^2 := by
        linear_combination -(s*x^2+t*y^2)*hst
      rw [he]
      positivity
    exact div_nonneg (mul_nonneg h₁ h₂) (by norm_num)
  induction h with
  | nil => simp [total]
  | @cons a b c l hab hbc ih =>
    have h₁ : 0 ≤ b-a := by linarith
    have h₂ : 0 ≤ c-b := sub_nonneg.mpr hbc.ordered
    have h₃ : 0 ≤ c-a := by linarith
    have hm : (b-a)^3+(c-b)^3 ≤ (c-a)^3 := by
      linarith only [mul_nonneg (mul_nonneg h₁ h₂) h₃]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih,bin_gap_eq hst x y p q W a b,mul_le_mul_of_nonneg_left hm hg]

theorem mean_semiconcave (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (J : ℕ) :
    ConcaveOn ℝ univ (fun θ => mean θ p q J - (1+q)*θ^2*(J:ℝ)^3/12) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ s t hs ht hst
  have hi := integral_mono
    (((value_int x hp hq J).const_mul s).add ((value_int y hp hq J).const_mul t))
    ((value_int (s*x+t*y) hp hq J).add (integrable_const (gap q s t x y * (J:ℝ)^3)))
    (by
      intro W
      obtain ⟨l,hl,he⟩ := attained (s*x+t*y) p q J W
      have hu := total_gap hl hq hs ht hst x y p W
      rw [sub_zero,← he] at hu
      exact (add_le_add (mul_le_mul_of_nonneg_left (value_le x p q W hl) hs)
        (mul_le_mul_of_nonneg_left (value_le y p q W hl) ht)).trans hu)
  simp only [Pi.add_apply] at hi
  rw [integral_add ((value_int x hp hq J).const_mul s) ((value_int y hp hq J).const_mul t),
    integral_add (value_int _ hp hq J) (integrable_const _),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hi
  simp only [smul_eq_mul,mean]
  unfold gap at hi
  linarith only [hi]

theorem mean_continuous (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (J : ℕ) :
    Continuous (fun θ => mean θ p q J / J) := by
  have hc := continuousOn_univ.mp ((mean_semiconcave hp hq J).continuousOn isOpen_univ)
  have hd : Continuous (fun θ : ℝ => (1+q)*θ^2*(J:ℝ)^3/12) := by fun_prop
  simpa only [Pi.add_apply,sub_add_cancel] using (hc.add hd).div_const (J:ℝ)

end OracleCount.Penalised.Local
