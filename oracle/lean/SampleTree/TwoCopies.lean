import SampleTree.Shift

/-! # From two copies to the risk

Let θ_1, ..., θ_n have the same norm √E, and let the mean of exp(2⟨θ_i, θ_j⟩) over all pairs be at most X. Then every
estimator has risk at least E - 2 log X at some θ_i. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {W : Finset Node} {ι : Type} [Fintype ι] [Nonempty ι] {θ : ι → Coeff} {X E : ℝ}

omit [Fintype ι] [Nonempty ι] in
lemma log_step {S g X n : ℝ} (hS : 0 < S) (hg : 0 < g) (hX : 0 < X) (hn : 0 < n) :
    S * Real.log g ≤ S * (Real.log X - 2) + n * g + S^2 / (n * X) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < n * g / S by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < S / (n * X) by positivity)
  rw [Real.log_div (by positivity) hS.ne', Real.log_mul hn.ne' hg.ne'] at h1
  rw [Real.log_div hS.ne' (by positivity), Real.log_mul hn.ne' hX.ne'] at h2
  have h3 : Real.log g ≤ Real.log X - 2 + n * g / S + S / (n * X) := by linarith
  calc _ ≤ S * (Real.log X - 2 + n * g / S + S / (n * X)) := mul_le_mul_of_nonneg_left h3 hS.le
    _ = _ := by field_simp

/-- The second observation is integrated out. Here v is the estimate from the first one. -/
lemma second_copy (hθ : ∀ i, ∀ I ∉ W, θ i I = 0) (hX : 0 < X) {A : ι → ℝ} (hA : ∀ i, 0 < A i) (v : Coeff) :
    ∑ i, A i * (dot W v (θ i) - dot W v v / 2) ≤ (Real.log X - 2) * ∑ i, A i + Fintype.card ι +
      (∑ i, ∑ j, A i * A j * Real.exp (dot W (θ i) (θ j))) / (Fintype.card ι * X) := by
  classical
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  wlog hv : ∀ I ∉ W, v I = 0 generalizing v
  · have h := this (fun I => if I ∈ W then v I else 0) fun I hI => by simp [hI]
    have e : ∀ b, dot W (fun I => if I ∈ W then v I else 0) b = dot W v b := fun b =>
      Finset.sum_congr rfl fun I hI => by simp [hI]
    have e' : dot W v (fun I => if I ∈ W then v I else 0) = dot W v v :=
      Finset.sum_congr rfl fun I hI => by simp [hI]
    simpa only [e, e'] using h
  let S : Coeff → ℝ := fun z => ∑ i, A i * dens W (θ i) z
  have hS : ∀ z, 0 < S z := fun z => Finset.sum_pos (fun i _ => mul_pos (hA i) (dens_pos z)) Finset.univ_nonempty
  have hSS : ∀ z, S z ^ 2 = ∑ i, ∑ j, A i * A j * (dens W (θ i) z * dens W (θ j) z) := fun z => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlog : ∀ z, Real.log (dens W v z) = dot W v z - dot W v v / 2 := fun z => by
    rw [dens, Real.log_exp, dot, dot, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  have i1 : Integrable S noise := integrable_finsetSum _ fun i _ => (integrable_dens (hθ i)).const_mul _
  have i2 : Integrable (fun z => S z ^ 2) noise := by
    simp only [hSS]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dens_mul (hθ i) (hθ j)).const_mul _
  have i3 : ∀ i, Integrable (fun z => A i * (dens W (θ i) z * dot W v z - dens W (θ i) z * (dot W v v / 2))) noise :=
    fun i => ((integrable_dens_dot (hθ i)).sub ((integrable_dens (hθ i)).mul_const _)).const_mul _
  have hl : ∀ z, S z * Real.log (dens W v z) =
      ∑ i, A i * (dens W (θ i) z * dot W v z - dens W (θ i) z * (dot W v v / 2)) := fun z => by
    rw [hlog, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have key := integral_mono (μ := noise) (f := fun z => S z * Real.log (dens W v z))
    (g := fun z => S z * (Real.log X - 2) + Fintype.card ι * dens W v z + S z ^ 2 / (Fintype.card ι * X))
    (by simp only [hl]; exact integrable_finsetSum _ fun i _ => i3 i)
    (((i1.mul_const _).add ((integrable_dens hv).const_mul _)).add (i2.div_const _))
    fun z => log_step (hS z) (dens_pos z) hX hn
  have e1 : ∫ z, S z ∂noise = ∑ i, A i := by
    simp only [S]
    rw [integral_finsetSum _ fun i _ => (integrable_dens (hθ i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_dens (hθ i), mul_one]
  have e2 : ∫ z, S z ^ 2 ∂noise = ∑ i, ∑ j, A i * A j * Real.exp (dot W (θ i) (θ j)) := by
    simp only [hSS]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dens_mul (hθ i) (hθ j)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_dens_mul (hθ i) (hθ j)).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, integral_dens_mul (hθ i) (hθ j)]
  have e3 : ∫ z, S z * Real.log (dens W v z) ∂noise = ∑ i, A i * (dot W v (θ i) - dot W v v / 2) := by
    simp only [hl]
    rw [integral_finsetSum _ fun i _ => i3 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_sub (integrable_dens_dot (hθ i)) ((integrable_dens (hθ i)).mul_const _),
      integral_mul_const, integral_dens (hθ i), integral_dens_dot (hθ i), one_mul]
  have i4 : Integrable (fun z => S z * (Real.log X - 2) + Fintype.card ι * dens W v z) noise :=
    (i1.mul_const _).add ((integrable_dens hv).const_mul _)
  rw [e3, integral_add i4 (i2.div_const _),
    integral_add (i1.mul_const _) ((integrable_dens hv).const_mul _), integral_mul_const, integral_const_mul,
    integral_div, e1, e2, integral_dens hv] at key
  linarith

/-- **Two copies bound the risk.** -/
theorem two_copies (hθ : ∀ i, ∀ I ∉ W, θ i I = 0) (hE : ∀ i, dot W (θ i) (θ i) = E) (hX : 0 < X)
    (h : ∑ i, ∑ j, Real.exp (2 * dot W (θ i) (θ j)) ≤ Fintype.card ι ^ 2 * X) {m : Coeff → Coeff} (hm : Measurable m) :
    ∃ i, ENNReal.ofReal (E - 2 * Real.log X) ≤
      ∫⁻ z, ENNReal.ofReal (∑ I ∈ W, (m (fun J => θ i J + z J) I - θ i I)^2) ∂noise := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmI : ∀ I, Measurable fun z => m z I := fun I => (measurable_pi_apply I).comp hm
  let q : ι → Coeff → ℝ := fun i z => ∑ I ∈ W, (m z I - θ i I)^2
  have hq : ∀ i, Measurable (q i) := fun i =>
    Finset.measurable_fun_sum _ fun I _ => ((hmI I).sub_const _).pow_const 2
  have hq0 : ∀ i z, 0 ≤ q i z := fun i z => Finset.sum_nonneg fun I _ => sq_nonneg _
  have hqe : ∀ i z, q i z = E - 2 * (dot W (m z) (θ i) - dot W (m z) (m z) / 2) := fun i z => by
    rw [← hE i]; simp only [q, dot, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  have hr : ∀ i, ∫⁻ z, ENNReal.ofReal (∑ I ∈ W, (m (fun J => θ i J + z J) I - θ i I)^2) ∂noise =
      ∫⁻ z, ENNReal.ofReal (dens W (θ i) z * q i z) ∂noise := fun i => by
    rw [shift_lintegral (hθ i) (F := fun y => ENNReal.ofReal (q i y)) (hq i).ennreal_ofReal]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (dens_pos z).le).symm
  let H : Coeff → ℝ := fun z => (E - 2 * Real.log X + 4) * ∑ i, dens W (θ i) z - 2 * Fintype.card ι -
    2 * ((∑ i, ∑ j, dens W (θ i) z * dens W (θ j) z * Real.exp (dot W (θ i) (θ j))) / (Fintype.card ι * X))
  have hH : ∀ z, H z ≤ ∑ i, dens W (θ i) z * q i z := fun z => by
    have := second_copy hθ hX (fun i => dens_pos (W := W) (θ := θ i) z) (m z)
    have e : ∑ i, dens W (θ i) z * q i z = E * ∑ i, dens W (θ i) z -
        2 * ∑ i, dens W (θ i) z * (dot W (m z) (θ i) - dot W (m z) (m z) / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hqe]; ring
    simp only [H]; rw [e]; linarith
  have i1 : Integrable (fun z => ∑ i, dens W (θ i) z) noise := integrable_finsetSum _ fun i _ => integrable_dens (hθ i)
  have i2 : Integrable (fun z => ∑ i, ∑ j, dens W (θ i) z * dens W (θ j) z * Real.exp (dot W (θ i) (θ j))) noise :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dens_mul (hθ i) (hθ j)).mul_const _
  have i12 : Integrable (fun z => (E - 2 * Real.log X + 4) * ∑ i, dens W (θ i) z - 2 * (Fintype.card ι : ℝ)) noise :=
    (i1.const_mul (E - 2 * Real.log X + 4)).sub (integrable_const (2 * (Fintype.card ι : ℝ)))
  have i3 := (i2.div_const (Fintype.card ι * X)).const_mul 2
  have hint : Fintype.card ι * (E - 2 * Real.log X) ≤ ∫ z, H z ∂noise := by
    have e1 : ∫ z, ∑ i, dens W (θ i) z ∂noise = Fintype.card ι := by
      rw [integral_finsetSum _ fun i _ => integrable_dens (hθ i)]
      simp [integral_dens (hθ _)]
    have e2 : ∫ z, ∑ i, ∑ j, dens W (θ i) z * dens W (θ j) z * Real.exp (dot W (θ i) (θ j)) ∂noise =
        ∑ i, ∑ j, Real.exp (2 * dot W (θ i) (θ j)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_dens_mul (hθ i) (hθ j)).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (integrable_dens_mul (hθ i) (hθ j)).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_dens_mul (hθ i) (hθ j), ← Real.exp_add, two_mul]
    have e : ∫ z, H z ∂noise = (E - 2 * Real.log X + 4) * Fintype.card ι - 2 * Fintype.card ι -
        2 * ((∑ i, ∑ j, Real.exp (2 * dot W (θ i) (θ j))) / (Fintype.card ι * X)) := by
      simp only [H]
      rw [integral_sub i12 i3, integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_div, e1, e2]
      simp
    have : (∑ i, ∑ j, Real.exp (2 * dot W (θ i) (θ j))) / (Fintype.card ι * X) ≤ Fintype.card ι := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [e]; linarith
  by_contra! hc
  have hlt : ∑ i, ∫⁻ z, ENNReal.ofReal (dens W (θ i) z * q i z) ∂noise <
      ∑ _i : ι, ENNReal.ofReal (E - 2 * Real.log X) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by rw [← hr i]; exact hc i
  refine absurd hlt (not_lt.2 ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← lintegral_finsetSum _ fun i _ => by
    have := hq i; fun_prop]
  calc (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (E - 2 * Real.log X)
      = ENNReal.ofReal (Fintype.card ι * (E - 2 * Real.log X)) := by
        rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (∫ z, max (H z) 0 ∂noise) := ENNReal.ofReal_le_ofReal (hint.trans
        (integral_mono (i12.sub i3) (i12.sub i3).pos_part fun z => le_max_left _ _))
    _ = ∫⁻ z, ENNReal.ofReal (max (H z) 0) ∂noise :=
        ofReal_integral_eq_lintegral_ofReal (i12.sub i3).pos_part (.of_forall fun z => le_max_right _ _)
    _ ≤ _ := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (dens_pos z).le (hq0 i z)]
        exact ENNReal.ofReal_le_ofReal (max_le (hH z) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (dens_pos z).le (hq0 i z)))

end SampleTree
