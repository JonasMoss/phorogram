module

public import MeshExcess.UpperFresh

/-! # Moments and tails of the noise

Bounds for `oracle/notes/wip/mesh-upper.md`, section 6. All tails come from one high moment of the
normal law, so no exponential bound is needed.

* `mom n`: the moment of order 2n of the standard normal law.
* `sum_tail`: P(|sum over s| ≥ x) ≤ |s|^n mom n / x^(2n).
* `wsq_four`: the fourth moment of 1 + `wsq k R` is at most a constant times R^4.
* `good_prob`: with probability 1/2 the fresh noise is not large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {k R : ℕ}

/-! ### Moments -/

/-- Moment of order 2n of the standard normal law. -/
def mom (n : ℕ) : ℝ := ∫ x, x^(2*n) ∂gaussianReal 0 1

theorem pow_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x^(2*n)) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) ((2*n:ℕ):ENNReal)
    (ENNReal.natCast_ne_top _)).integrable_norm_pow (by omega)
  exact h.congr (ae_of_all _ fun x => Even.pow_abs (even_two_mul n) x)

theorem even_pow_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x^(2*n) := (even_two_mul n).pow_nonneg x

theorem mom_nonneg (n : ℕ) : 0 ≤ mom n := integral_nonneg fun x => even_pow_nonneg x n

theorem sum_pow_integrable (s : Finset ℕ) (n : ℕ) :
    Integrable (fun g : ℕ → ℝ => (∑ l ∈ s, g l)^(2*n)) gaussLaw := by
  have h := pow_integrable s.card n
  rw [← (gaussLaw_sum s).map_eq] at h
  exact h.comp_aemeasurable (gaussLaw_sum s).aemeasurable

theorem sum_pow (s : Finset ℕ) (n : ℕ) :
    ∫ g, (∑ l ∈ s, g l)^(2*n) ∂gaussLaw = (s.card:ℝ)^n * mom n := by
  have h : ∫ x, x^(2*n) ∂gaussianReal 0 s.card = (s.card:ℝ)^n * mom n := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(s.card:ℝ))
    have h2 : NNReal.mk (√(s.card:ℝ)^2) (sq_nonneg _) * 1 = s.card := by
      ext; simp
    rw [mul_zero, h2] at h1
    rw [← h1, integral_map (by fun_prop) (by fun_prop), mom, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (√(s.card:ℝ) * x)^(2*n) = (s.card:ℝ)^n * x^(2*n)
    rw [mul_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← (gaussLaw_sum s).map_eq, integral_map (gaussLaw_sum s).aemeasurable (by fun_prop)] at h
  exact h

theorem cell_pow_integrable (l n : ℕ) :
    Integrable (fun g : ℕ → ℝ => g l ^ (2*n)) gaussLaw := by
  simpa using sum_pow_integrable {l} n

theorem cell_pow (l n : ℕ) : ∫ g : ℕ → ℝ, g l ^ (2*n) ∂gaussLaw = mom n := by
  simpa using sum_pow {l} n

theorem mom_one : mom 1 = 1 := by
  have h := gaussLaw_sum_sq {0}
  have h2 := sum_pow {0} 1
  simp only [Finset.card_singleton, Nat.cast_one, one_pow, one_mul, mul_one] at h h2
  rw [← h2, h]

/-- Markov's inequality. -/
theorem markov {F : (ℕ → ℝ) → ℝ} (h0 : ∀ g, 0 ≤ F g) (hi : Integrable F gaussLaw) {C t : ℝ}
    (ht : 0 < t) (hC : ∫ g, F g ∂gaussLaw ≤ C) : gaussLaw.real {g | t ≤ F g} ≤ C/t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hi t).trans hC

theorem sum_tail (s : Finset ℕ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gaussLaw.real {g | x ≤ |∑ l ∈ s, g l|} ≤ (s.card:ℝ)^n * mom n / x^(2*n) := by
  refine (measureReal_mono ?_).trans (markov (F := fun g => (∑ l ∈ s, g l)^(2*n))
    (fun g => even_pow_nonneg _ n) (sum_pow_integrable s n) (pow_pos hx _) (sum_pow s n).le)
  intro g hg
  have h := pow_le_pow_left₀ hx.le (mem_ofPred.1 hg) (2*n)
  rwa [Even.pow_abs (even_two_mul n)] at h

/-! ### The window -/

theorem wsq_eq (k R : ℕ) (h : ℕ → ℝ) :
    wsq k R h = ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ 2 :=
  Finset.sum_Ico_consecutive (fun l => h l ^ 2) (Nat.sub_le k R) (Nat.le_add_right k R)

theorem wsq_measurable (k R : ℕ) : Measurable (wsq k R) := by unfold wsq; fun_prop

theorem wsq_integrable (k R : ℕ) : Integrable (wsq k R) gaussLaw :=
  (integrable_finsetSum _ fun l _ => cell_pow_integrable l 1).add
    (integrable_finsetSum _ fun l _ => cell_pow_integrable l 1)

theorem wsq_mean (hR : R ≤ k) : ∫ h, wsq k R h ∂gaussLaw = 2*R := by
  simp only [wsq_eq]
  rw [integral_finsetSum _ fun l _ => cell_pow_integrable l 1]
  simp only [cell_pow _ 1, mom_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [show k + R - (k - R) = 2*R by omega]; push_cast; ring

/-- Constant for the fourth moment. -/
def cfour : ℝ := 8 * (1 + 16 * mom 4)

theorem cfour_pos : 0 < cfour := by have := mom_nonneg 4; unfold cfour; positivity

theorem wsq_four_le (hR : R ≤ k) (h : ℕ → ℝ) : (1 + wsq k R h)^4 ≤
    8 * (1 + (2*R)^3 * ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*4)) := by
  rw [wsq_eq]
  set s := Finset.Ico (k-R) (k+R) with hs
  have hc : (s.card:ℝ) = 2*R := by
    rw [hs, Nat.card_Ico, show k + R - (k - R) = 2*R by omega]; push_cast; ring
  have h1 : (∑ l ∈ s, h l ^ 2)^2 ≤ s.card * ∑ l ∈ s, (h l ^ 2)^2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ l ∈ s, (h l ^ 2)^2)^2 ≤ s.card * ∑ l ∈ s, ((h l ^ 2)^2)^2 :=
    sq_sum_le_card_mul_sum_sq
  have e : ∑ l ∈ s, ((h l ^ 2)^2)^2 = ∑ l ∈ s, h l ^ (2*4) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hc] at h1 h2
  rw [e] at h2
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hA : 0 ≤ ∑ l ∈ s, h l ^ 2 := by positivity
  have hB : 0 ≤ ∑ l ∈ s, (h l ^ 2)^2 := by positivity
  set A := ∑ l ∈ s, h l ^ 2
  set B := ∑ l ∈ s, (h l ^ 2)^2
  set D := ∑ l ∈ s, h l ^ (2*4)
  have h3 : A^4 ≤ (2*R)^3 * D := by
    calc A^4 = (A^2)^2 := by ring
      _ ≤ (2*R*B)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (2*R)^2 * B^2 := by ring
      _ ≤ (2*R)^2 * (2*R*D) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h4 : (1+A)^4 ≤ 8*(1+A^4) := by
    have h5 : (1+A)^2 ≤ 2*(1+A^2) := by nlinarith [sq_nonneg (A-1)]
    have h6 := pow_le_pow_left₀ (sq_nonneg _) h5 2
    nlinarith [sq_nonneg (A^2-1)]
  linarith

theorem wsq_four (hR : R ≤ k) (hR1 : 1 ≤ R) :
    Integrable (fun h => (1 + wsq k R h)^4) gaussLaw ∧
      ∫ h, (1 + wsq k R h)^4 ∂gaussLaw ≤ cfour * R^4 := by
  have hs : Integrable (fun h : ℕ → ℝ => ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*4)) gaussLaw :=
    integrable_finsetSum _ fun l _ => cell_pow_integrable l 4
  have hi : Integrable (fun h : ℕ → ℝ => 8 * (1 + (2*R)^3 *
      ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*4))) gaussLaw :=
    ((integrable_const _).add (hs.const_mul _)).const_mul _
  have h1 : Integrable (fun h => (1 + wsq k R h)^4) gaussLaw := by
    refine hi.mono' (((wsq_measurable k R).const_add 1).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun h => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact wsq_four_le hR h
  refine ⟨h1, (integral_mono h1 hi (wsq_four_le hR)).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_finsetSum _ fun l _ => cell_pow_integrable l 4]
  simp only [cell_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul]
  rw [show k + R - (k - R) = 2*R by omega]
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have h2 : (1:ℝ) ≤ R^4 := one_le_pow₀ hR1'
  unfold cfour
  push_cast
  nlinarith [mom_nonneg 4]

/-! ### The good event -/

/-- The fresh noise is not large. -/
def good (k R : ℕ) : Set (ℕ → ℝ) :=
  {h | wsq k R h ≤ 8*R ∧ (h (k-1) - bmean (lblock k R) h)^2 ≤ 16}

theorem good_measurable (k R : ℕ) : MeasurableSet (good k R) := by
  have h1 : Measurable fun h : ℕ → ℝ => h (k-1) - bmean (lblock k R) h :=
    (measurable_pi_apply _).sub (bmean_measurable _)
  exact (measurableSet_le (wsq_measurable k R) measurable_const).inter
    (measurableSet_le (h1.pow_const 2) measurable_const)

theorem good_prob (hR : R ≤ k) (hR1 : 1 ≤ R) : 1/2 ≤ gaussLaw.real (good k R) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have h1 := markov (wsq_nonneg k R) (wsq_integrable k R) (t := 8*R) (by positivity)
    (wsq_mean hR).le
  let F (h : ℕ → ℝ) : ℝ := 2 * h (k-1) ^ (2*1) + 2/R^2 * (∑ l ∈ lblock k R, h l)^(2*1)
  have hF : Integrable F gaussLaw :=
    ((cell_pow_integrable _ 1).const_mul _).add ((sum_pow_integrable _ 1).const_mul _)
  have hFm : ∫ h, F h ∂gaussLaw ≤ 4 := by
    rw [integral_add ((cell_pow_integrable _ 1).const_mul _) ((sum_pow_integrable _ 1).const_mul _),
      integral_const_mul, integral_const_mul, cell_pow, sum_pow, mom_one, card_lblock hR]
    have : 2/(R:ℝ)^2 * ((R:ℝ)^1 * 1) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h2 := markov (F := F) (fun h => by
    have := even_pow_nonneg (h (k-1)) 1
    have := even_pow_nonneg (∑ l ∈ lblock k R, h l) 1
    positivity) hF (t := 16) (by norm_num) hFm
  have h3 : (good k R)ᶜ ⊆ {h | 8*R ≤ wsq k R h} ∪ {h | 16 ≤ F h} := by
    intro h hh
    simp only [good, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hh
    rcases hh with hh | hh
    · exact Or.inl hh.le
    · refine Or.inr (hh.le.trans ?_)
      have e : bmean (lblock k R) h = (∑ l ∈ lblock k R, h l) / R := by
        rw [bmean, card_lblock hR]
      have e2 : 2/(R:ℝ)^2 * (∑ l ∈ lblock k R, h l)^(2*1) =
          2 * ((∑ l ∈ lblock k R, h l) / R)^2 := by field_simp
      simp only [F]
      rw [e, e2]
      nlinarith [sq_nonneg (h (k-1) + (∑ l ∈ lblock k R, h l) / R)]
  have h4 := (measureReal_mono h3).trans (measureReal_union_le (μ := gaussLaw) _ _)
  rw [probReal_compl_eq_one_sub (good_measurable k R)] at h4
  have h5 : 2*(R:ℝ)/(8*R) = 1/4 := by field_simp; norm_num
  rw [h5] at h1
  linarith

end OracleCount.MeshExcess
