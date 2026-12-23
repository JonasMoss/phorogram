module

public import SampleMenu.Resample

/-! # The spread of the best cost of a window

`spread`: the variance of the best cost of a window is at most 32 S times its mean plus an error
that is small if every cell contains many observations. So the cost of m cells differs from its
mean by O(√m), whatever the window is. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n m : ℕ} {q : ℕ → ℝ}

/-- The part of the bound for one step that is not a multiple of its cost. -/
def restW (S u v : ℝ) : ℝ := 8*S/v + (16*|u|^3 + 4*|u|)/v^2

theorem restW_nonneg {S u v : ℝ} (hS : 0 ≤ S) (hv : 0 ≤ v) : 0 ≤ restW S u v := by
  unfold restW; positivity

theorem step_bound {S u v P : ℝ} (hS : 0 ≤ S) (hv : 0 < v) (hP : P ≤ S * v) :
    2 * (((2*|u| + 1)/v)^2 * (u + 2*P)) ≤ 32*S * (u^2/v) + restW S u v := by
  have hu := abs_nonneg u
  have h1 : u + 2*P ≤ |u| + 2*(S*v) := by linarith [le_abs_self u]
  have h2 : (2*|u| + 1)^2 ≤ 8*u^2 + 2 := by nlinarith [sq_abs u, sq_nonneg (2*|u| - 1)]
  have h3 : (2*|u| + 1)^2 * (u + 2*P) ≤ (8*u^2+2) * (|u| + 2*(S*v)) :=
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  have e : 32*S * (u^2/v) + restW S u v = 2 * (((8*u^2+2) * (|u| + 2*(S*v)))/v^2) := by
    have : |u|^3 = u^2 * |u| := by rw [← sq_abs]; ring
    rw [restW, this]; field_simp; ring
  rw [e, div_pow, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) zero_le_two

/-- Second and fourth powers bound the rest. -/
theorem restW_le {S u v : ℝ} (hv : 1 ≤ v) :
    restW S u v ≤ 8*S/v + (8*(u^4/√v + √v*u^2) + 2*(u^2+1))/v^2 := by
  have hv0 : 0 < v := by linarith
  have hs := Real.sqrt_pos.2 hv0
  have h1 : 2*|u|^3 ≤ u^4/√v + √v*u^2 := by
    have h : 0 ≤ u^2 * (|u| - √v)^2 / √v := by positivity
    have e : u^2 * (|u| - √v)^2 / √v = u^4/√v + √v*u^2 - 2*|u|^3 := by
      have a : |u|^3 = u^2 * |u| := by rw [← sq_abs]; ring
      have b : (|u| - √v)^2 = u^2 - 2*√v*|u| + √v^2 := by rw [← sq_abs u]; ring
      rw [a, b]; field_simp; ring
    linarith
  have h2 : 2*|u| ≤ u^2 + 1 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  unfold restW
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith

theorem restW_measurable (f : ℝ → ℝ) (n : ℕ) (S v l r : ℝ) :
    Measurable fun X : Fin n → ℝ => restW S (n * massErr f X l r) v := by
  have h := (measurable_massErr_left f n l r).const_mul (n:ℝ)
  have h' : Measurable fun X : Fin n → ℝ => |n * massErr f X l r| :=
    continuous_abs.measurable.comp h
  unfold restW
  exact ((((h'.pow_const 3).const_mul _).add (h'.const_mul _)).div_const _).const_add _

theorem restW_mean : ∃ M : ℝ, 0 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (l r : ℝ), 0 < n →
    0 ≤ l → l < r → r ≤ 1 → 1 ≤ n * (r-l) →
    Integrable (fun X : Fin n → ℝ => restW (supBd g) (n * massErr f X l r) (n * (r-l)))
      (iidLaw (densLaw f) n) ∧
    ∫ X, restW (supBd g) (n * massErr f X l r) (n * (r-l)) ∂iidLaw (densLaw f) n ≤
      M * (supBd g + 1)^2 / √(n * (r-l)) := by
  obtain ⟨M, hM, h⟩ := mass4
  refine ⟨18 + 8*M, by linarith, fun f g hD n l r hn hl hlr hr h1 => ?_⟩
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨i4, e4⟩ := h f g hD n hn l r hl hlr.le hr
  obtain ⟨i2, e2⟩ := hD.mass_var hn hl hlr.le hr
  have hP := dens_mass_le hD hl hlr.le hr
  have hP0 : 0 ≤ prim f r - prim f l := sub_nonneg.2 (hD.mono hlr.le)
  have hS := supBd_pos g
  set S := supBd g
  set v := (n:ℝ) * (r-l)
  have hv : 0 < v := by linarith
  have hs := Real.sqrt_pos.2 hv
  have hs1 : 1 ≤ √v := Real.one_le_sqrt.2 h1
  have hs2 : √v * √v = v := Real.mul_self_sqrt hv.le
  have hnP : n * (prim f r - prim f l) ≤ S*v := by
    have := mul_le_mul_of_nonneg_left hP hn'.le
    simp only [S, supBd, v]; linarith
  have j2 : Integrable (fun X : Fin n → ℝ => (n * massErr f X l r)^2) (iidLaw (densLaw f) n) := by
    simp only [mul_pow]; exact i2.const_mul _
  have f2 : ∫ X, (n * massErr f X l r)^2 ∂iidLaw (densLaw f) n ≤ S*v := by
    simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_trans (le_of_eq ?_) hnP)
    field_simp
  have f4 : ∫ X, (n * massErr f X l r)^4 ∂iidLaw (densLaw f) n ≤ M * ((S+1)*v)^2 := by
    refine e4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by linarith))
    linarith
  have hB : Integrable (fun X : Fin n → ℝ => 8*S/v + (8*((n * massErr f X l r)^4/√v +
      √v*(n * massErr f X l r)^2) + 2*((n * massErr f X l r)^2+1))/v^2) (iidLaw (densLaw f) n) :=
    (integrable_const _).add ((((((i4.div_const _).add (j2.const_mul _)).const_mul 8).add
      ((j2.add (integrable_const 1)).const_mul 2))).div_const _)
  have hle (X : Fin n → ℝ) := restW_le (S := S) (u := n * massErr f X l r) h1
  refine ⟨hB.mono' (restW_measurable f n S v l r).aestronglyMeasurable
    (ae_of_all _ fun X => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (restW_nonneg hS.le hv.le)]; exact hle X
  · have hi : Integrable (fun X => restW S (n * massErr f X l r) v) (iidLaw (densLaw f) n) :=
      hB.mono' (restW_measurable f n S v l r).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (restW_nonneg hS.le hv.le)]; exact hle X)
    refine (integral_mono hi hB hle).trans ?_
    have e : ∫ X, (8*S/v + (8*((n * massErr f X l r)^4/√v +
        √v*(n * massErr f X l r)^2) + 2*((n * massErr f X l r)^2+1))/v^2) ∂iidLaw (densLaw f) n =
        8*S/v + (8*((∫ X, (n * massErr f X l r)^4 ∂iidLaw (densLaw f) n)/√v +
          √v*∫ X, (n * massErr f X l r)^2 ∂iidLaw (densLaw f) n) +
          2*((∫ X, (n * massErr f X l r)^2 ∂iidLaw (densLaw f) n)+1))/v^2 := by
      have a1 := (i4.div_const (√v)).add (j2.const_mul (√v))
      have a2 := j2.add (integrable_const (1:ℝ))
      have b1 := integral_add (integrable_const (8*S/v)) (((a1.const_mul 8).add
        (a2.const_mul 2)).div_const (v^2))
      have b2 := integral_add (a1.const_mul 8) (a2.const_mul 2)
      have b3 := integral_add (i4.div_const (√v)) (j2.const_mul (√v))
      have b4 := integral_add j2 (integrable_const (1:ℝ))
      simp only [Pi.add_apply] at b1 b2 b3 b4
      rw [b1, integral_const, probReal_univ, one_smul, integral_div (v^2), b2,
        integral_const_mul, integral_const_mul, b3, b4, integral_div, integral_const_mul]
      simp
    rw [e]
    set A := ∫ X, (n * massErr f X l r)^2 ∂iidLaw (densLaw f) n
    set B := ∫ X, (n * massErr f X l r)^4 ∂iidLaw (densLaw f) n
    calc _ ≤ 8*S/v + (8*(M * ((S+1)*v)^2/√v + √v*(S*v)) + 2*(S*v+1))/v^2 := by gcongr
      _ = 8*S/v + 8*M*(S+1)^2/√v + 8*S*(√v/v) + 2*S/v + 2/v^2 := by field_simp; ring
      _ ≤ 8*S/√v + 8*M*(S+1)^2/√v + 8*S/√v + 2*S/√v + 2/√v := by
        have c1 : √v ≤ v := by nlinarith
        have c2 : √v/v = 1/√v := by rw [div_eq_div_iff hv.ne' hs.ne']; linarith
        have c3 : √v ≤ v^2 := by nlinarith
        rw [c2, mul_one_div]
        gcongr
      _ = (18*S + 2 + 8*M*(S+1)^2)/√v := by ring
      _ ≤ _ := by gcongr; nlinarith

/-- The best cost of a window is bounded. -/
theorem window_bdd (hD : Dens f g) (hq : Win q m) :
    ∃ K, ∀ X : Fin n → ℝ, |opt (meshCost f X q) m| ≤ K := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun X => by simp [opt_zero]⟩
  have hw := hq.lt 0 m hm le_rfl
  refine ⟨n * SharpRisk.bias f (q 0) (q m) + n * 1 / (q m - q 0), fun X => ?_⟩
  rw [abs_of_nonneg (meshOpt_nonneg f X hq)]
  refine (opt_le_one _ hm).trans ?_
  rw [meshCost_split hD.cont X hw]
  have h1 := massErr_abs_le hD X hq.nonneg hw.le hq.le_one
  have h2 : massErr f X (q 0) (q m) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  have := sub_pos.2 hw
  gcongr

/-- **The variance of the best cost of a window.** Every cell has mean count at least D/S. -/
theorem spread : ∃ M : ℝ, 0 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n m : ℕ) (q : ℕ → ℝ) (D : ℝ),
    0 < n → Win q m → 1 ≤ D → (∀ i < m, D ≤ n * (q (i+1) - q i)) →
    variance (fun X : Fin n → ℝ => opt (meshCost f X q) m) (iidLaw (densLaw f) n) ≤
      32 * supBd g * ∫ X, opt (meshCost f X q) m ∂iidLaw (densLaw f) n +
        (m+1)^2 * (M * (supBd g + 1)^2 / √D) := by
  obtain ⟨M, hM, h⟩ := restW_mean
  refine ⟨M, hM, fun f g hD n m q D hn hq hD1 hcell => ?_⟩
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hS := supBd_pos g
  set S := supBd g with hSdef
  let Λ (X : Fin n → ℝ) : ℝ := opt (meshCost f X q) m
  have hΛm : Measurable Λ := meshOpt_measurable hD.cont n hq
  obtain ⟨K, hK⟩ := window_bdd (n := n) hD hq
  let I := (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ m
  let Y (p : ℕ × ℕ) (X : Fin n → ℝ) : ℝ :=
    restW S (n * massErr f X (q p.1) (q p.2)) (n * (q p.2 - q p.1))
  have hlen (i j : ℕ) (hij : i < j) (hj : j ≤ m) : D ≤ n * (q j - q i) := by
    refine (hcell i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
    linarith [hq.le (show i+1 ≤ j from hij) hj]
  have hY (p) (hp : p ∈ I) : Integrable (Y p) (iidLaw (densLaw f) n) ∧
      ∫ X, Y p X ∂iidLaw (densLaw f) n ≤ M * (S+1)^2 / √D := by
    obtain ⟨hij, hj⟩ := (Finset.mem_filter.1 hp).2
    have h1 := hlen _ _ hij hj
    obtain ⟨a, b⟩ := h f g hD n _ _ hn (hq.mem (hij.le.trans hj)).1 (hq.lt _ _ hij hj)
      (hq.mem hj).2 (hD1.trans h1)
    refine ⟨a, b.trans ?_⟩
    have : 0 < √D := Real.sqrt_pos.2 (by linarith)
    gcongr
  have hYi : Integrable (fun X => ∑ p ∈ I, Y p X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun p hp => (hY p hp).1
  have hΛi : Integrable Λ (iidLaw (densLaw f) n) := meshOpt_integrable hD hn hq
  have hpath (X : Fin n → ℝ) : ∑ k : Fin n, ∫ Y, (max (Λ (Function.update X k (Y k)) - Λ X) 0)^2
      ∂iidLaw (densLaw f) n ≤ 32 * S * Λ X + ∑ p ∈ I, Y p X := by
    obtain ⟨C, hC, h1, h2⟩ := resample_sum hD hn hq X
    refine h2.trans ?_
    have hCI : C ⊆ I := fun p hp => by
      have := hC.lt p hp
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have h0 (p) (hp : p ∈ I) : 0 ≤ Y p X := by
      obtain ⟨hij, hj⟩ := (Finset.mem_filter.1 hp).2
      exact restW_nonneg hS.le (by linarith [hlen _ _ hij hj])
    refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hCI
      fun p hp _ => h0 p hp))
    simp only [Λ]
    rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hij, hj⟩ := hC.lt p hp
    have hw := hq.lt _ _ hij hj
    have hw' := sub_pos.2 hw
    have h3 := mul_le_mul_of_nonneg_left (dens_mass_le hD (hq.mem (hij.le.trans hj)).1 hw.le
      (hq.mem hj).2) hn'.le
    have h4 := step_bound (S := S) (u := n * massErr f X (q p.1) (q p.2))
      (v := n * (q p.2 - q p.1)) (P := n * (prim f (q p.2) - prim f (q p.1))) hS.le
      (by positivity) (by simp only [S, supBd]; linarith)
    refine h4.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    rw [meshCost_split hD.cont X hw]
    have h5 := mul_nonneg hn'.le (bias_nonneg (f := f) hw.le)
    have h6 : (n * massErr f X (q p.1) (q p.2))^2 / (n * (q p.2 - q p.1)) =
        n * massErr f X (q p.1) (q p.2) ^ 2 / (q p.2 - q p.1) := by field_simp
    rw [h6]; linarith
  have hES := efron_stein (densLaw f) hΛm hK
  have hm (k : Fin n) : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (max (Λ (Function.update p.1 k (p.2 k)) - Λ p.1) 0)^2)
      ((iidLaw (densLaw f) n).prod (iidLaw (densLaw f) n)) := by
    have h1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => Function.update p.1 k (p.2 k) := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : i = k
      · subst h; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne h]; fun_prop
    refine Integrable.of_bound ((((hΛm.comp h1).sub (hΛm.comp measurable_fst)).max
      measurable_const).pow_const 2).aestronglyMeasurable ((K+K)^2) (ae_of_all _ fun p => ?_)
    have a := abs_le.1 (hK (Function.update p.1 k (p.2 k)))
    have b := abs_le.1 (hK p.1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp only [Λ]; linarith)
      (by linarith)) 2
  refine hES.trans ?_
  change ∑ k : Fin n, ∫ p, _ ∂((iidLaw (densLaw f) n).prod (iidLaw (densLaw f) n)) ≤ _
  have hI2 : ∑ k : Fin n, ∫ p, (max (Λ (Function.update p.1 k (p.2 k)) - Λ p.1) 0)^2
      ∂((iidLaw (densLaw f) n).prod (iidLaw (densLaw f) n)) = ∫ X, ∑ k : Fin n, ∫ Y,
        (max (Λ (Function.update X k (Y k)) - Λ X) 0)^2 ∂iidLaw (densLaw f) n
        ∂iidLaw (densLaw f) n := by
    rw [integral_finsetSum _ fun k _ => (hm k).integral_prod_left]
    exact Finset.sum_congr rfl fun k _ => integral_prod _ (hm k)
  rw [hI2]
  refine (integral_mono (integrable_finsetSum _ fun k _ => (hm k).integral_prod_left)
    ((hΛi.const_mul _).add hYi) hpath).trans ?_
  rw [integral_add' (hΛi.const_mul _) hYi, integral_const_mul, integral_finsetSum _ fun p hp =>
    (hY p hp).1]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ fun p hp => (hY p hp).2).trans ?_)
  rw [nsmul_eq_mul]
  have h7 : (I.card : ℝ) ≤ (m+1)^2 := by
    have := Finset.card_filter_le (Finset.range (m+1) ×ˢ Finset.range (m+1))
      fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ m
    rw [Finset.card_product, Finset.card_range, ← pow_two] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h7 (by positivity)

/-- The mean distance to the mean is at most the root of the variance. -/
theorem dev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {V : ℝ} (hV : variance Z P ≤ V) :
    ∫ w, |Z w - ∫ w, Z w ∂P| ∂P ≤ √V := by
  set c := ∫ w, Z w ∂P
  have h1 : MemLp (fun w => |Z w - c|) 2 P := (hZ.sub (memLp_const c)).abs
  have h2 : (∫ w, |Z w - c| ∂P)^2 ≤ variance Z P := by
    rw [variance_eq_integral hZ.aemeasurable]
    have h3 := variance_nonneg (fun w => |Z w - c|) P
    rw [variance_eq_sub h1] at h3
    simp only [Pi.pow_apply, sq_abs] at h3
    linarith
  exact Real.le_sqrt_of_sq_le (h2.trans hV)

end OracleCount.SampleMenu
