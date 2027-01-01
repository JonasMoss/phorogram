import ClassRisk.Lower
import ClassRisk.Many

/-! # One of many places cannot be found

Densities f_j, one for each place j. Their sample laws have bounded second moments with respect to the law of one
density f₀. Then no estimator is close to most of them. This takes the place of Fano's inequality: at most one f_j is
near the estimate, and the largest of the likelihood ratios is at most about the root of the sum of their squares. -/

open Set MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace OracleCount.LogNeeded
open GeneralPilot LocalMinimax NoUniform ClassRisk

variable {ι : Type} [Fintype ι] {n : ℕ} {f₀ : ℝ → ℝ} {f : ι → ℝ → ℝ}

/-- At each sample, all but one of the f_j are far away. -/
theorem far_sum {D : ι → ℝ} (hD : ∀ j, 0 ≤ D j) {l : ι → ℝ≥0∞} {s U : ℝ} (hs : 0 ≤ s) (hU : ∀ j, D j ≤ U)
    (h : ∀ i j, i ≠ j → ENNReal.ofReal s ≤ l i ∨ ENNReal.ofReal s ≤ l j) :
    ENNReal.ofReal (s * ∑ j, D j) ≤ (∑ j, ENNReal.ofReal (D j) * l j) + ENNReal.ofReal (s * U) := by
  classical
  have e (A : Finset ι) : ENNReal.ofReal (s * ∑ j ∈ A, D j) = ∑ j ∈ A, ENNReal.ofReal (D j) * ENNReal.ofReal s := by
    rw [mul_comm, ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => hD j), ENNReal.ofReal_sum_of_nonneg fun j _ => hD j,
      Finset.sum_mul]
  by_cases h1 : ∀ j, ENNReal.ofReal s ≤ l j
  · rw [e]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_right (h1 j) _).trans le_self_add
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have h2 (j) (hj : j ∈ Finset.univ.erase i) : ENNReal.ofReal s ≤ l j :=
      (h i j (Finset.ne_of_mem_erase hj).symm).resolve_left (not_le.mpr hi)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), mul_add,
      ENNReal.ofReal_add (mul_nonneg hs (Finset.sum_nonneg fun j _ => hD j)) (mul_nonneg hs (hD i)), e]
    refine add_le_add ((Finset.sum_le_sum fun j hj => mul_le_mul_right (h2 j hj) _).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))) (ENNReal.ofReal_le_ofReal ?_)
    gcongr; exact hU i

/-- **Many places.** The mean of the losses on E over the places j is at least s/2. -/
theorem hidden [Nonempty ι] (hm0 : Measurable f₀) (hm : ∀ j, Measurable (f j)) (l0 : ∀ x, 1/2 ≤ f₀ x) (u0 : ∀ x, f₀ x ≤ 2)
    (l1 : ∀ j x, 0 ≤ f j x) (u1 : ∀ j x, f j x ≤ 2) (m0 : ∫ x, f₀ x ∂unif = 1) (m1 : ∀ j, ∫ x, f j x ∂unif = 1)
    (hr : ∀ j, (∫ x, f j x ^ 2 / f₀ x ∂unif)^n ≤ Fintype.card ι / 4) {E : Set ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ i j, i ≠ j → ENNReal.ofReal (4*s) ≤ ∫⁻ x in E, ENNReal.ofReal ((f i x - f j x)^2))
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ENNReal.ofReal (Fintype.card ι * (s/2)) ≤
      ∑ j, ∫⁻ X, (∫⁻ x in E, ENNReal.ofReal ((est X x - f j x)^2)) ∂sampleLaw (f j) n := by
  set G : ℝ := (Fintype.card ι : ℝ) with hG
  have hG0 : 0 < G := Nat.cast_pos.mpr Fintype.card_pos
  have p0 (x) : 0 < f₀ x := by linarith [l0 x]
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ => unif
  let r (j : ι) (x : ℝ) := f j x ^ 2 / f₀ x
  let l (j : ι) (X : Fin n → ℝ) : ℝ≥0∞ := ∫⁻ x in E, ENNReal.ofReal ((est X x - f j x)^2)
  let U (X : Fin n → ℝ) : ℝ := G/4 * dens f₀ X + 1/G * ∑ j, dens (r j) X
  have rm (j) : Measurable (r j) := ((hm j).pow_const 2).div hm0
  have r0 (j x) : 0 ≤ r j x := div_nonneg (sq_nonneg _) (p0 x).le
  have r8 (j x) : r j x ≤ 8 := by
    simp only [r]; rw [div_le_iff₀ (p0 x)]; nlinarith [l1 j x, u1 j x, l0 x]
  have lm (j) : Measurable (l j) :=
    (((hest.sub ((hm j).comp measurable_snd)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  have j0 : Integrable (dens (n := n) f₀) π := dens_int hm0 (fun x => (p0 x).le) u0
  have jf (j) : Integrable (dens (n := n) (f j)) π := dens_int (hm j) (l1 j) (u1 j)
  have jr (j) : Integrable (dens (n := n) (r j)) π := dens_int (rm j) (r0 j) (r8 j)
  have jU : Integrable U π := (j0.const_mul _).add ((integrable_finsetSum _ fun j _ => jr j).const_mul _)
  have hU (j X) : dens (f j) X ≤ U X := by
    have a := dens_pos p0 X
    have e : dens (r j) X = dens (f j) X ^ 2 / dens f₀ X := by
      simp only [dens, r, Finset.prod_div_distrib, Finset.prod_pow]
    have h1 : dens (r j) X ≤ ∑ j, dens (r j) X :=
      Finset.single_le_sum (fun j _ => dens_nonneg (r0 j) X) (Finset.mem_univ j)
    have h2 : 1/G * dens (r j) X ≤ 1/G * ∑ j, dens (r j) X := by gcongr
    refine le_trans ?_ (add_le_add le_rfl h2)
    rw [e]
    have h3 : G/4 * dens f₀ X + 1/G * (dens (f j) X ^ 2 / dens f₀ X) - dens (f j) X =
        (G * dens f₀ X - 2 * dens (f j) X)^2/(4*G*dens f₀ X) := by field_simp; ring
    have h4 : 0 ≤ (G * dens f₀ X - 2 * dens (f j) X)^2/(4*G*dens f₀ X) := by positivity
    linarith
  have iU : ∫ X, U X ∂π ≤ G/2 := by
    have e1 := integral_add (j0.const_mul (G/4)) ((integrable_finsetSum Finset.univ fun j _ => jr j).const_mul (1/G))
    simp only [integral_const_mul] at e1
    rw [integral_finsetSum _ fun j _ => jr j] at e1
    have e2 : ∫ X, dens (n := n) f₀ X ∂π = 1 := by rw [dens_integral, m0, one_pow]
    have e3 : ∑ j, ∫ X, dens (n := n) (r j) X ∂π ≤ G * (G/4) := by
      refine (Finset.sum_le_sum fun j _ => (dens_integral (n := n) (μ := unif) (f := r j)).trans_le (hr j)).trans_eq ?_
      simp [hG]
    refine e1.trans_le ?_
    rw [e2]
    calc _ ≤ G/4*1 + 1/G*(G*(G/4)) := by gcongr
      _ = _ := by field_simp; ring
  have eL (j) : ∫⁻ X, l j X ∂sampleLaw (f j) n = ∫⁻ X, ENNReal.ofReal (dens (f j) X) * l j X ∂π := by
    have e : sampleLaw (f j) n = π.withDensity fun X => ENNReal.ofReal (dens (f j) X) :=
      iid_density (μ := unif) (hm j) (l1 j) (u1 j)
    rw [e, lintegral_withDensity_eq_lintegral_mul _ (dens_meas (hm j)).ennreal_ofReal (lm j)]
    rfl
  have pm (j) : Measurable fun X => ENNReal.ofReal (dens (f j) X) * l j X := (dens_meas (hm j)).ennreal_ofReal.mul (lm j)
  change _ ≤ ∑ j, ∫⁻ X, l j X ∂sampleLaw (f j) n
  simp only [eL]
  rw [← lintegral_finsetSum _ fun j _ => pm j]
  have key := lintegral_mono (μ := π) fun X => far_sum (D := fun j => dens (f j) X) (l := fun j => l j X) (s := s)
    (fun j => dens_nonneg (l1 j) X) hs (fun j => hU j X) fun i j hij =>
      one_large (by
        have := (hd i j hij).trans (dist_split (hest.comp measurable_prodMk_left : Measurable (est X)) (hm i))
        rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at this)
  rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => pm j)] at key
  have a1 : ∫⁻ X, ENNReal.ofReal (s * ∑ j, dens (f j) X) ∂π = ENNReal.ofReal (G*(s/2)) + ENNReal.ofReal (G*(s/2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun j _ => jf j).const_mul s)
      (ae_of_all _ fun X => mul_nonneg hs (Finset.sum_nonneg fun j _ => dens_nonneg (l1 j) X)), integral_const_mul,
      integral_finsetSum _ fun j _ => jf j, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have e (j) : ∫ X, dens (n := n) (f j) X ∂π = 1 := by rw [dens_integral, m1 j, one_pow]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hG]
    ring
  have a2 : ∫⁻ X, ENNReal.ofReal (s * U X) ∂π ≤ ENNReal.ofReal (G*(s/2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (jU.const_mul s) (ae_of_all _ fun X => mul_nonneg hs
      ((dens_nonneg (l1 (Classical.arbitrary ι)) X).trans (hU _ X))), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left iU hs).trans_eq (by ring))
  rw [a1] at key
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (key.trans (add_le_add le_rfl a2))

end OracleCount.LogNeeded
