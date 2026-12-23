module

public import SampleMenu.Chain
public import SampleMenu.Stein

/-! # One new observation

`resample_sum`: for a fixed sample X the sum over k of the mean squared increase of the best cost of
a window, when the observation k is replaced by a new one, is at most a sum over the steps of the
best chain of X. Each observation lies in at most one step. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n m : ℕ} {q : ℕ → ℝ} {C : Finset (ℕ × ℕ)}

/-- One if x is in [l,r), zero otherwise. -/
def ind (l r x : ℝ) : ℝ := if l ≤ x ∧ x < r then 1 else 0

theorem ind_or (l r x : ℝ) : ind l r x = 0 ∨ ind l r x = 1 := by
  unfold ind; split_ifs <;> simp

theorem ind_nonneg (l r x : ℝ) : 0 ≤ ind l r x := by
  rcases ind_or l r x with h | h <;> rw [h]; exact zero_le_one

theorem ind_eq (l r : ℝ) : ind l r = (Ico l r).indicator fun _ => 1 := by
  funext x; simp only [ind, indicator_apply, mem_Ico]

/-- The number of observations in [l,r). -/
theorem ind_sum (hn : 0 < n) (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    ∑ k, ind l r (X k) = n * massErr f X l r + n * (prim f r - prim f l) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [massErr, sampleMass]
  simp only [ind]
  field_simp; ring

theorem mass_update (hn : 0 < n) (f : ℝ → ℝ) (X : Fin n → ℝ) (k : Fin n) (y l r : ℝ) :
    n * massErr f (Function.update X k y) l r =
      n * massErr f X l r - ind l r (X k) + ind l r y := by
  have h1 := ind_sum hn f (Function.update X k y) l r
  have h2 := ind_sum hn f X l r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1 h2
  have h3 : ∑ i ∈ Finset.univ.erase k, ind l r (Function.update X k y i) =
      ∑ i ∈ Finset.univ.erase k, ind l r (X i) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, h3] at h1
  linarith

theorem ind_integral (hD : Dens f g) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (k : Fin n) : Integrable (fun Y : Fin n → ℝ => ind l r (Y k)) (iidLaw (densLaw f) n) ∧
      ∫ Y, ind l r (Y k) ∂iidLaw (densLaw f) n = prim f r - prim f l := by
  have := hD.prob
  have h1 := measurePreserving_eval (fun _ : Fin n => densLaw f) k
  have h2 : Integrable (ind l r) (densLaw f) := by
    rw [ind_eq]; exact (integrable_const 1).indicator measurableSet_Ico
  refine ⟨h1.integrable_comp_of_integrable h2, ?_⟩
  have h3 := integral_map h1.measurable.aemeasurable (f := ind l r)
    (by rw [h1.map_eq]; exact h2.aestronglyMeasurable)
  rw [h1.map_eq] at h3
  refine h3.symm.trans ?_
  rw [ind_eq, integral_indicator_const _ measurableSet_Ico, densLaw_Ico hD hl hlr hr, smul_eq_mul,
    mul_one]

/-- The weight of a step: a bound for the change of its cost. -/
def stepW (f : ℝ → ℝ) (X : Fin n → ℝ) (q : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (2 * |n * massErr f X (q p.1) (q p.2)| + 1) / (n * (q p.2 - q p.1))

/-- One new observation raises the cost of a bin by at most its weight for each of the two
observations inside. -/
theorem cost_update (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) (k : Fin n) (y : ℝ)
    {p : ℕ × ℕ} (h : q p.1 < q p.2) :
    meshCost f (Function.update X k y) q p.1 p.2 ≤ meshCost f X q p.1 p.2 +
      stepW f X q p * (ind (q p.1) (q p.2) (X k) + ind (q p.1) (q p.2) y) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.2 h
  rw [meshCost_split hf _ h, meshCost_split hf _ h, stepW]
  have h1 := mass_update hn f X k y (q p.1) (q p.2)
  set u := (n:ℝ) * massErr f X (q p.1) (q p.2)
  set u' := (n:ℝ) * massErr f (Function.update X k y) (q p.1) (q p.2)
  set a := ind (q p.1) (q p.2) (X k)
  set b := ind (q p.1) (q p.2) y
  have e (z : ℝ) : (n:ℝ) * z^2 / (q p.2 - q p.1) = (n*z)^2 / (n * (q p.2 - q p.1)) := by
    field_simp
  rw [e, e, add_assoc, add_le_add_iff_left, div_mul_eq_mul_div, ← add_div]
  change u'^2 / _ ≤ (u^2 + _) / _
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [h1]
  have h2 := le_abs_self u
  have h3 := neg_abs_le u
  rcases ind_or (q p.1) (q p.2) (X k) with ha | ha <;>
    rcases ind_or (q p.1) (q p.2) y with hb | hb <;> simp only [a, b, ha, hb] <;> nlinarith

/-- At most one of the disjoint steps contains x. -/
theorem steps_sq (hq : Win q m) (hC : Steps C m) (w : ℕ × ℕ → ℝ) (x : ℝ) :
    (∑ p ∈ C, w p * ind (q p.1) (q p.2) x)^2 = ∑ p ∈ C, w p ^ 2 * ind (q p.1) (q p.2) x := by
  by_cases h : ∃ p ∈ C, ind (q p.1) (q p.2) x ≠ 0
  · obtain ⟨p, hp, hx⟩ := h
    have h1 : ∀ p' ∈ C, p' ≠ p → ind (q p'.1) (q p'.2) x = 0 := fun p' hp' hne => by
      by_contra h2
      have a : q p.1 ≤ x ∧ x < q p.2 := by
        by_contra h3; exact hx (by rw [ind]; exact ite_eq_right h3)
      have b : q p'.1 ≤ x ∧ x < q p'.2 := by
        by_contra h3; exact h2 (by rw [ind]; exact ite_eq_right h3)
      have h3 := (hC.lt p hp).2
      have h4 := (hC.lt p' hp').2
      have h5 := (hC.lt p hp).1
      have h6 := (hC.lt p' hp').1
      rcases hC.sep p' hp' p hp hne with h | h
      · linarith [hq.le h (h5.le.trans h3), a.1, b.2]
      · linarith [hq.le h (h6.le.trans h4), a.2, b.1]
    rw [Finset.sum_eq_single_of_mem p hp fun p' h2 h3 => by rw [h1 p' h2 h3, mul_zero],
      Finset.sum_eq_single_of_mem p hp fun p' h2 h3 => by rw [h1 p' h2 h3, mul_zero]]
    rcases ind_or (q p.1) (q p.2) x with h | h
    · exact absurd h hx
    · rw [h]; ring
  · push Not at h
    rw [Finset.sum_eq_zero fun p hp => by rw [h p hp, mul_zero],
      Finset.sum_eq_zero fun p hp => by rw [h p hp, mul_zero]]
    ring

/-- **All new observations together.** -/
theorem resample_sum (hD : Dens f g) (hn : 0 < n) (hq : Win q m) (X : Fin n → ℝ) :
    ∃ C, Steps C m ∧ opt (meshCost f X q) m = ∑ p ∈ C, meshCost f X q p.1 p.2 ∧
    ∑ k : Fin n, ∫ Y, (max (opt (meshCost f (Function.update X k (Y k)) q) m -
      opt (meshCost f X q) m) 0)^2 ∂iidLaw (densLaw f) n ≤
      2 * ∑ p ∈ C, stepW f X q p ^ 2 * (n * massErr f X (q p.1) (q p.2) +
        2 * (n * (prim f (q p.2) - prim f (q p.1)))) := by
  have := hD.prob
  obtain ⟨C, hC, h1, h2⟩ := exists_chain (meshCost f X q) m
  refine ⟨C, hC, h1, ?_⟩
  have hin (p) (hp : p ∈ C) : 0 ≤ q p.1 ∧ q p.1 < q p.2 ∧ q p.2 ≤ 1 := by
    obtain ⟨a, b⟩ := hC.lt p hp
    exact ⟨(hq.mem (a.le.trans b)).1, hq.lt _ _ a b, (hq.mem b).2⟩
  have hk (k : Fin n) (y : ℝ) : (max (opt (meshCost f (Function.update X k y) q) m -
      opt (meshCost f X q) m) 0)^2 ≤ 2 * ∑ p ∈ C, stepW f X q p ^ 2 *
        (ind (q p.1) (q p.2) (X k) + ind (q p.1) (q p.2) y) := by
    let W := stepW f X q
    have hW (p) (hp : p ∈ C) : 0 ≤ W p := by
      have := sub_pos.2 (hin p hp).2.1
      simp only [W, stepW]; positivity
    have h3 : opt (meshCost f (Function.update X k y) q) m - opt (meshCost f X q) m ≤
        (∑ p ∈ C, W p * ind (q p.1) (q p.2) (X k)) + ∑ p ∈ C, W p * ind (q p.1) (q p.2) y := by
      rw [sub_le_iff_le_add', h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (h2 _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [← mul_add]
      exact cost_update hD.cont hn X k y (hin p hp).2.1
    have h4 (x : ℝ) : 0 ≤ ∑ p ∈ C, W p * ind (q p.1) (q p.2) x :=
      Finset.sum_nonneg fun p hp => mul_nonneg (hW p hp) (ind_nonneg _ _ _)
    have h5 := pow_le_pow_left₀ (le_max_right _ (0:ℝ))
      (max_le h3 (add_nonneg (h4 _) (h4 _))) 2
    refine h5.trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← steps_sq hq hC W, ← steps_sq hq hC W]
    nlinarith [sq_nonneg ((∑ p ∈ C, W p * ind (q p.1) (q p.2) (X k)) -
      ∑ p ∈ C, W p * ind (q p.1) (q p.2) y)]
  have hi (k : Fin n) (p) (hp : p ∈ C) := ind_integral (n := n) hD (hin p hp).1
    (hin p hp).2.1.le (hin p hp).2.2 k
  have hI (k : Fin n) : Integrable (fun Y : Fin n → ℝ => 2 * ∑ p ∈ C, stepW f X q p ^ 2 *
      (ind (q p.1) (q p.2) (X k) + ind (q p.1) (q p.2) (Y k))) (iidLaw (densLaw f) n) :=
    (integrable_finsetSum _ fun p hp =>
      ((integrable_const _).add (hi k p hp).1).const_mul _).const_mul 2
  refine (Finset.sum_le_sum fun k _ => integral_mono_of_nonneg
    (ae_of_all _ fun Y => sq_nonneg _) (hI k) (ae_of_all _ fun Y => hk k (Y k))).trans_eq ?_
  have h6 (k : Fin n) : ∫ Y : Fin n → ℝ, 2 * ∑ p ∈ C, stepW f X q p ^ 2 *
      (ind (q p.1) (q p.2) (X k) + ind (q p.1) (q p.2) (Y k)) ∂iidLaw (densLaw f) n =
      2 * ∑ p ∈ C, stepW f X q p ^ 2 *
        (ind (q p.1) (q p.2) (X k) + (prim f (q p.2) - prim f (q p.1))) := by
    rw [integral_const_mul]
    refine congrArg (2 * ·) ((integral_finsetSum _ fun p hp =>
      ((integrable_const _).add (hi k p hp).1).const_mul _).trans ?_)
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) (hi k p hp).1, (hi k p hp).2,
      integral_const, probReal_univ, one_smul]
  simp only [h6]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ind_sum hn f X, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OracleCount.SampleMenu
