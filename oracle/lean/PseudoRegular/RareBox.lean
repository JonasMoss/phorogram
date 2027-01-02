module

public import PseudoRegular.RareBall
public import PseudoRegular.RareMax
import Mathlib.Tactic


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Each of six consecutive equal-size sums is within r of the first. -/
def CloseSix (g : ℕ → ℝ) (i w : ℕ) (r : ℝ) : Prop :=
  ∀ k : ℕ, k < 6 → |(∑ l ∈ Finset.Ico (i+k*w) (i+(k+1)*w), g l) -
    (∑ l ∈ Finset.Ico i (i+w), g l)| ≤ r

private def jump (i L : ℕ) (r : ℝ) : Set (ℕ → ℝ) :=
  {g | ∃ j : ℕ, i ≤ j ∧ j ≤ i+L ∧ r < |∑ l ∈ Finset.Ico i j, g l|}

private theorem round_six {g : ℕ → ℝ} {a b L i w : ℕ} {r : ℝ}
    (ha : a ≤ i) (hai : i ≤ a+L) (hb : b ≤ w) (hbw : w ≤ b+L)
    (h : CloseSix g i w (1000000*r))
    (hj : g ∉ ⋃ k ∈ Finset.range 7, jump (a+k*b) (7*L) r) :
    CloseSix g a b (1000004*r) := by
  let Y (k : ℕ) := ∑ l ∈ Finset.Ico (a+k*b) (a+(k+1)*b), g l
  let Z (k : ℕ) := ∑ l ∈ Finset.Ico (i+k*w) (i+(k+1)*w), g l
  have hle (k : ℕ) : a+k*b ≤ i+k*w := by gcongr
  have hbd (k : ℕ) (hk : k ≤ 6) : |∑ l ∈ Finset.Ico (a+k*b) (i+k*w), g l| ≤ r := by
    refine le_of_not_gt fun hr => hj (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),
      i+k*w,hle k,?_,hr⟩)
    have h1 := Nat.mul_le_mul_left k hbw
    rw [mul_add] at h1
    have h2 := Nat.mul_le_mul_right L hk
    omega
  have hd (k : ℕ) (hk : k < 6) : |Y k - Z k| ≤ 2*r := by
    have h1 := Finset.sum_Ico_consecutive g (hle k)
      (show i+k*w ≤ i+(k+1)*w by gcongr; omega)
    have h2 := Finset.sum_Ico_consecutive g
      (show a+k*b ≤ a+(k+1)*b by gcongr; omega) (hle (k+1))
    have h3 := abs_le.mp (hbd k hk.le)
    have h4 := abs_le.mp (hbd (k+1) hk)
    unfold Y Z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro k hk
  have h5 : |Z k - Z 0| ≤ 1000000*r := by simpa [Z] using h k hk
  have h6 : |Y k - Y 0| ≤ 1000004*r := by
    have h7 := abs_le.mp (hd k hk)
    have h8 := abs_le.mp (hd 0 (by decide))
    have h9 := abs_le.mp h5
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [Y] using h6

private theorem ratio_40 {L b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hL : (L:ℝ) ≤ 2*b*x^32) :
    ((↑(7*L : ℕ) : ℝ) / (Real.sqrt b * x^15)^2)^40 ≤ 14^40*x^75 := by
  have hv : (↑(7*L : ℕ) : ℝ) / (Real.sqrt b * x^15)^2 ≤ 14*x^2 := by
    rw [div_le_iff₀ (by positivity),mul_pow (Real.sqrt b), Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  refine (pow_le_pow_left₀ (by positivity) hv 40).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 (by norm_num)) (by positivity)

/-- Round the start and width simultaneously. Only seven short fluctuations
need control for all six-packet groups within one parameter box. -/
theorem box_cover :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ a b L : ℕ, 0 < b →
      (L:ℝ) ≤ 2*b*x^32 → ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussLaw.real E ≤ C*x^75 ∧ ∀ g i w, a ≤ i → i ≤ a+L → b ≤ w → w ≤ b+L →
      CloseSix g i w (1000000*(Real.sqrt b*x^15)) → g ∈ E := by
  obtain ⟨C,hC,hmax⟩ := rare_max
  refine ⟨(2*1000004)^5 + 7*C*14^40,by positivity,fun x hx hx1 a b L hb hL => ?_⟩
  let r := Real.sqrt b*x^15
  have hr : 0 < r := by unfold r; positivity
  let F := {g | CloseSix g a b (1000004*r)}
  let J (k : ℕ) := jump (a+k*b) (7*L) r
  let E := F ∪ ⋃ k ∈ Finset.range 7, J k
  refine ⟨toMeasurable gaussLaw E,measurableSet_toMeasurable _ _,?_,?_⟩
  · have hF : gaussLaw.real F ≤ (2*1000004)^5*x^75 := by
      refine (rare_ball a b hb (show 0 < 1000004*r by positivity)).trans_eq ?_
      rw [show 2*(1000004*r) / Real.sqrt b = 2*1000004*x^15 by
        unfold r; field_simp, mul_pow, ← pow_mul]
    have hJ : gaussLaw.real (⋃ k ∈ Finset.range 7, J k) ≤ 7*C*14^40*x^75 := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (C*(14^40*x^75)) (fun k _ =>
        (hmax (a+k*b) (7*L) r hr).trans
          (mul_le_mul_of_nonneg_left (ratio_40 hb hx hx1 hL) hC))).trans_eq ?_
      rw [nsmul_eq_mul,Finset.card_range]
      push_cast
      ring
    rw [measureReal_def,measure_toMeasurable,← measureReal_def,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hF hJ)
  · intro g i w hi hi' hw hw' h
    refine subset_toMeasurable _ _ ?_
    exact or_iff_not_imp_right.mpr (round_six hi hi' hw hw' h)

end OracleCount.PseudoRegular
