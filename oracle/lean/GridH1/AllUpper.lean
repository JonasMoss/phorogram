module

public import GridH1.StrictUpper
public import GridH1.FineUpper

/-! A single bound for the least occupied count at every grid size. -/
open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridGeneral
variable {f : ℝ → ℝ}

/-- The three candidate scales, including the coarse and fine cutoffs. -/
def countScale (n G : ℕ) : ℝ := min G (min (gridOrder n G) ((n:ℝ)^(2/3:ℝ)))

theorem grid_min_upper_all (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ,
      ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ≤ C*countScale n G := by
  have := h.prob
  obtain ⟨A,hA,up⟩ := grid_min_upper_positive h h0
  obtain ⟨N,hN⟩ := eventually_atTop.mp up
  obtain ⟨B,hB,sup⟩ := grid_sup_upper h
  let C := A+B+N+1
  have hc : 1 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc0 : 0 < C := by linarith
  refine ⟨C,hc0,fun n G => ?_⟩
  have hi := (counts_integrable h.dens n G).1
  rw [(ext_counts f n G).1,h.law_ext] at hi
  have coarse : (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*G := by
    refine (integral_mono hi (integrable_const (G:ℝ)) fun X => ?_).trans ?_
    · by_cases hg : 0 < G
      · obtain ⟨P,_,hp,_,he,_⟩ := counts_attained f X hg
        rw [he]; exact_mod_cast hp.1.occupied_grid_le X
      rw [(gridMinOf_zero f X hg).1]; positivity
    rw [integral_const,probReal_univ,one_smul]
    exact le_mul_of_one_le_left (by positivity) hc
  have fine : (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
    refine (integral_mono hi (sup n).1 fun X =>
      (counts_range f G X).2.1.trans (gridMax_le_sup f G X)).trans ((sup n).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) N])
      (by positivity)
  rw [countScale,mul_min_of_nonneg _ _ hc0.le,mul_min_of_nonneg _ _ hc0.le]
  refine le_min coarse (le_min ?_ fine)
  rcases Nat.eq_zero_or_pos G with rfl|hg
  · exact coarse.trans (mul_le_mul_of_nonneg_left (by rw [Nat.cast_zero]; exact gridOrder_nonneg) hc0.le)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · refine fine.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
    rw [Nat.cast_zero,zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]; exact gridOrder_nonneg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  by_cases htg : (n:ℝ)^(1/3:ℝ) ≤ G
  swap
  · refine coarse.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
    have hgn : (G:ℝ)^3 ≤ n := (pow_le_pow_left₀ hg'.le (le_of_not_ge htg) 3).trans
      (cube_scale n).2.1.ge
    calc (G:ℝ) = ((G:ℝ)^3)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ) := by
            rw [← rpow_natCast,← rpow_mul hg'.le,← rpow_add hg']; norm_num
      _ ≤ _ := by unfold gridOrder; gcongr
  rcases le_total G (n^2) with hgn|hgn
  · rcases le_total N n with hnN|hnN
    · exact (hN n hnN G htg hgn).trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) N]) gridOrder_nonneg)
    have h1 : 1 ≤ gridOrder n G := one_le_mul_of_one_le_of_one_le
      (one_le_rpow (by exact_mod_cast hn) (by norm_num)) (one_le_rpow (by exact_mod_cast hg) (by norm_num))
    refine (integral_mono hi (integrable_const (n:ℝ)) fun X =>
      (counts_range f G X).2.1.trans (counts_range f G X).2.2).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    exact (Nat.cast_le.mpr hnN).trans (le_trans (by unfold C; linarith) (le_mul_of_one_le_right hc0.le h1))
  refine fine.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
  have hgn' : (n:ℝ)^2 ≤ G := by exact_mod_cast hgn
  calc (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(4/15:ℝ)*((n:ℝ)^2)^(1/5:ℝ) := by
          rw [← rpow_natCast,← rpow_mul hn'.le,← rpow_add hn']; norm_num
    _ ≤ _ := by unfold gridOrder; gcongr

/-- The grid is deterministic and the tail constant is independent of n and G. -/
theorem grid_min_upper_tail (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, 0 < n → 0 < G →
      (iidLaw (densLaw f) n).real {X | C*countScale n G ≤ gridMinOf f G X} ≤ δ := by
  have := h.prob
  obtain ⟨A,hA,up⟩ := grid_min_upper_all h h0
  refine ⟨A/δ,by positivity,fun n G hn hg => ?_⟩
  have hi := (counts_integrable h.dens n G).1
  rw [(ext_counts f n G).1,h.law_ext] at hi
  have hs : 0 < countScale n G := by unfold countScale gridOrder; positivity
  refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun X => (counts_range f G X).1) hi _).trans ((up n G).trans ?_))
    (by positivity : 0 < A/δ*countScale n G)
  field_simp
  exact le_rfl

end OracleCount.GridH1
