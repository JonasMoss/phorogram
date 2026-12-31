module
public import GridCounts.WindowWeightLimit
import Mathlib.Tactic

/-! # From the adjacent slope interval to a weighted transition row

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i), equation (3.1).
In the notation of BestPath.adjacent_natural, M = 2*D+E. The only
probabilistic hypothesis below is the individual bound proportional
to the length of the allowed interval plus one lattice spacing.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Filter Asymptotics

/-- Radius of the interval for the second height increment, centered at
the first slope times the second length. -/
def transitionRadius (M β L a b : ℝ) : ℝ :=
  b*(M*(a+b)+√(max (-β) 0*L^(-(6:ℝ)/5)*(a+b)/(a*b)))

variable {C M β L t a b : ℝ}

theorem mem_transition_interval {s z : ℝ} (hb : 0 < b)
    (hs : |s-z/b| ≤ M*(a+b)+√(max (-β) 0*L^(-(6:ℝ)/5)*(a+b)/(a*b))) :
    z ∈ Set.Icc (b*s-transitionRadius M β L a b) (b*s+transitionRadius M β L a b) := by
  have h := mul_le_mul_of_nonneg_left hs hb.le
  rw [← abs_of_pos hb,← abs_mul,abs_of_pos hb,mul_sub,mul_div_cancel₀ _ hb.ne'] at h
  rw [Set.mem_Icc,transitionRadius]
  constructor <;> linarith [abs_le.mp h]

private theorem normalize_interval (hC : 0 ≤ C) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    C*(2*transitionRadius M β L a b+t)/√b ≤
    transitionBound (C*(2*max M 1)) (max (-β) 0*L^(-(6:ℝ)/5)) t a b := by
  have hm : 1 ≤ max M 1 := le_max_right _ _
  have hp := zero_lt_one.trans_le hm
  rw [transitionRadius, transitionBound]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [mul_assoc C (2*max M 1)]
  apply mul_le_mul_of_nonneg_left _ hC
  set r := √(max (-β) 0*L^(-(6:ℝ)/5)*(a+b)/(a*b))
  have hr : 0 ≤ r := sqrt_nonneg _
  have h1 : M*(a+b)+r ≤ max M 1*((a+b)+r) := by
    rw [mul_add (max M 1)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (le_mul_of_one_le_left hr hm)
  have h2 : t ≤ 2*max M 1*t := le_mul_of_one_le_left ht (by linarith)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hb.le]

/-- For all bounded prices, including negative ones, the one-step
interval estimate gives the same 1/16 contraction at the first level. -/
theorem weighted_natural_eventually {ι : Type*} {F : Filter ι} {L T : ι → ℝ}
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    (hC : 0 ≤ C) (M B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      let w := (L i)^(-(2:ℝ)/5)
      ∀ {β t Y a : ℝ}, |β| ≤ B → 0 ≤ t → t ≤ 1/T i → 1 ≤ Y →
        0 < a → a ≤ c*Y*w → ∀ {P : ℕ → ℝ},
          (∀ j ∈ range ⌊L i*(c*Y*w)⌋₊, let b := ((j+1:ℕ):ℝ)/L i
            P (j+1) ≤ C*(2*transitionRadius M β (L i) a b+t)/√b) →
          ∑ j ∈ range ⌊L i*(c*Y*w)⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L i) ≤ Y^2*√Y/16 / √a := by
  have hM := zero_lt_one.trans_le (le_max_right M (1:ℝ))
  obtain ⟨c,hc,hc1,he⟩ := weighted_level_eventually hL hT hsmall
    (by positivity : 0 ≤ C*(2*max M 1)) B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [he,hL.eventually_gt_atTop 0] with i h hi
  intro w β t Y a hβ ht ht1 hY ha hax P hP
  have hprice : max (-β) 0*(L i)^(-(6:ℝ)/5) ≤ B*w^3 := by
    have hmax := max_le ((neg_le_abs β).trans hβ) ((abs_nonneg β).trans hβ)
    unfold w
    rw [← rpow_mul_natCast hi.le,show -(2:ℝ)/5*(↑(3:ℕ)) = -6/5 by norm_num]
    exact mul_le_mul_of_nonneg_right hmax (by positivity)
  refine h (by positivity) ht ht1 hY hprice ha hax ?_
  intro j hj
  exact (hP j hj).trans (normalize_interval hC ht ha (by positivity))

end OracleCount.GridCone
