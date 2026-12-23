module

public import GridGeneral.Lattice
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # No ties

Lemma B2 of the note: almost surely a chain through o and a chain that jumps over o have different
costs. Along a suitable direction the first cost is a quadratic polynomial and the second is
constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {θ : ℝ} {o R d₁ d₂ i j a b : ℕ}

/-! ### Null sets, line by line -/

/-- The first K normal variables have a density. -/
theorem gauss_ac (K : ℕ) :
    Measure.pi (fun _ : Fin K => gaussianReal 0 1) ≪ (volume : Measure (Fin K → ℝ)) := by
  rw [volume_pi]
  induction K with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ K ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => gaussianReal 0 1) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K+1) => (volume : Measure ℝ)) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map h1.measurable

/-- An event on finitely many cells is null if it meets every line of direction v in a null set. -/
theorem null_of_lines {A : Set (ℕ → ℝ)} {K : ℕ} (hA : OnCells A (Finset.range K))
    (mA : MeasurableSet A) (v : ℕ → ℝ)
    (h : ∀ ξ : ℕ → ℝ, {t : ℝ | (fun l => ξ l + t * v l) ∈ A}.Finite) :
    gaussLaw A = 0 := by
  let ex (y : Fin K → ℝ) (l : ℕ) : ℝ := if h : l < K then y ⟨l, h⟩ else 0
  have hex : Measurable ex := measurable_pi_iff.2 fun l => by
    by_cases h : l < K
    · simpa only [ex, dite_eq_left h] using measurable_pi_apply _
    · simpa only [ex, dite_eq_right h] using measurable_const
  have e : A = (fun (ξ : ℕ → ℝ) (i : Fin K) => ξ i) ⁻¹' (ex ⁻¹' A) := by
    ext ξ
    have h (l) (hl : l ∈ Finset.range K) : ξ l = ex (fun i : Fin K => ξ i) l := by
      simp [ex, Finset.mem_range.1 hl]
    exact ⟨hA _ _ h, hA _ _ fun l hl => (h l hl).symm⟩
  rw [e, ← Measure.map_apply (by fun_prop) (hex mA), gaussLaw_fin]
  refine gauss_ac K ?_
  let L : ℝ →ₗ[ℝ] (Fin K → ℝ) := LinearMap.toSpanSingleton ℝ _ fun l => v l
  have h1 := ae_mem_of_ae_add_linearMap_mem L volume volume (s := (ex ⁻¹' A)ᶜ) (hex mA).compl
    fun y => by
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) ((h (ex y)).measure_zero volume)
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_not] at ht ⊢
      refine hA _ _ (fun l hl => ?_) ht
      simp [ex, Finset.mem_range.1 hl, L]
  rw [ae_iff] at h1
  simp only [mem_compl_iff, not_not] at h1
  exact h1

/-! ### Costs along a line -/

theorem latCost_congr {ξ ξ' : ℕ → ℝ} (h : ∀ l, i ≤ l → l < j → ξ l = ξ' l) :
    latCost θ ξ i j = latCost θ ξ' i j := by
  unfold latCost modelCost
  rw [Finset.sum_congr rfl fun l hl => h l (Finset.mem_Ico.1 hl).1 (Finset.mem_Ico.1 hl).2]

/-- The optimum only sees the cells in between. -/
theorem latOpt_congr {ξ ξ' : ℕ → ℝ} (h : ∀ l, i ≤ l → l < j → ξ l = ξ' l) :
    optBetween (latCost θ ξ) i j = optBetween (latCost θ ξ') i j :=
  opt_congr fun a b h1 h2 => latCost_congr fun l h3 h4 => h l (by omega) (by omega)

theorem latOpt_measurable (θ : ℝ) (i j : ℕ) :
    Measurable fun ξ => optBetween (latCost θ ξ) i j :=
  (optBetween_continuous i j).measurable.comp (latCost_measurable θ)

/-- The direction: 1/|A| on A = [i,o) and -1/|A'| on A' = [o,j). -/
def tieDir (i o j l : ℕ) : ℝ :=
  if i ≤ l ∧ l < o then ((o:ℝ) - i)⁻¹ else if o ≤ l ∧ l < j then -((j:ℝ) - o)⁻¹ else 0

theorem tieDir_left (h1 : a ≤ i) (h2 : i < o) : ∑ l ∈ Finset.Ico a o, tieDir i o j l = 1 := by
  rw [← Finset.sum_Ico_consecutive _ h1 h2.le, Finset.sum_eq_zero fun l hl => ?_,
    Finset.sum_congr (s₁ := Finset.Ico i o) rfl fun l hl =>
      show tieDir i o j l = ((o:ℝ) - i)⁻¹ from ite_eq_left (Finset.mem_Ico.1 hl)]
  · have : (o:ℝ) - i ≠ 0 := (sub_pos.2 (by exact_mod_cast h2)).ne'
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2.le, mul_inv_cancel₀ this,
      zero_add]
  · have := Finset.mem_Ico.1 hl
    rw [tieDir, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem tieDir_right (h1 : o < j) (h2 : j ≤ b) : ∑ l ∈ Finset.Ico o b, tieDir i o j l = -1 := by
  rw [← Finset.sum_Ico_consecutive _ h1.le h2,
    Finset.sum_congr (s₁ := Finset.Ico o j) rfl fun l hl =>
      show tieDir i o j l = -((j:ℝ) - o)⁻¹ by
        have := Finset.mem_Ico.1 hl
        rw [tieDir, ite_eq_right (by omega), ite_eq_left this],
    Finset.sum_eq_zero (s := Finset.Ico j b) fun l hl => ?_]
  · have : (j:ℝ) - o ≠ 0 := (sub_pos.2 (by exact_mod_cast h1)).ne'
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1.le, mul_neg,
      mul_inv_cancel₀ this, add_zero]
  · have := Finset.mem_Ico.1 hl
    rw [tieDir, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Two chains with fixed steps at o tie with probability zero. -/
theorem tie_null (hθ : 0 ≤ θ) (hao : a < o) (hob : o < b) (hb : b ≤ d₂) (hio : i < o)
    (hoj : o < j) (hj : j ≤ d₂) :
    gaussLaw {ξ | optBetween (latCost θ ξ) d₁ a + latCost θ ξ a o +
      (latCost θ ξ o b + optBetween (latCost θ ξ) b d₂) =
      optBetween (latCost θ ξ) d₁ i + latCost θ ξ i j + optBetween (latCost θ ξ) j d₂} = 0 := by
  have hm (i j) : Measurable fun ξ => latCost θ ξ i j :=
    (measurable_pi_iff.1 (measurable_pi_iff.1 (latCost_measurable θ) i) j)
  have hO := latOpt_measurable θ
  set p := max a i
  set q := min b j
  have hp1 : a ≤ p := le_max_left _ _
  have hp2 : i ≤ p := le_max_right _ _
  have hp : p < o := max_lt hao hio
  have hq1 : q ≤ b := min_le_left _ _
  have hq2 : q ≤ j := min_le_right _ _
  have hq : o < q := lt_min hob hoj
  refine null_of_lines (K := d₂) (fun ξ ξ' h h1 => ?_) (measurableSet_eq_fun
    (((hO _ _).add (hm _ _)).add ((hm _ _).add (hO _ _))) (((hO _ _).add (hm _ _)).add (hO _ _)))
    (tieDir p o q) fun ξ => ?_
  · have h' (l) (hl : l < d₂) := h l (Finset.mem_range.2 hl)
    simp only [mem_ofPred_eq] at h1 ⊢
    rwa [latOpt_congr (ξ := ξ) (ξ' := ξ') fun l _ hl => h' l (by omega),
      latCost_congr (ξ := ξ) (ξ' := ξ') fun l _ hl => h' l (by omega),
      latCost_congr (ξ := ξ) (ξ' := ξ') (i := o) fun l _ hl => h' l (by omega),
      latOpt_congr (ξ := ξ) (ξ' := ξ') (i := b) fun l _ hl => h' l (by omega),
      latOpt_congr (ξ := ξ) (ξ' := ξ') (j := i) fun l _ hl => h' l (by omega),
      latCost_congr (ξ := ξ) (ξ' := ξ') (i := i) fun l _ hl => h' l (by omega),
      latOpt_congr (ξ := ξ) (ξ' := ξ') (i := j) fun l _ hl => h' l (by omega)] at h1
  -- cells outside [p,q) do not move
  have h0 (l : ℕ) (h : l < p ∨ q ≤ l) (t : ℝ) : ξ l + t * tieDir p o q l = ξ l := by
    rw [tieDir, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
  have hs (t : ℝ) (u v : ℕ) : ∑ l ∈ Finset.Ico u v, (ξ l + t * tieDir p o q l) =
      ∑ l ∈ Finset.Ico u v, ξ l + t * ∑ l ∈ Finset.Ico u v, tieDir p o q l := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  set S := ∑ l ∈ Finset.Ico a o, ξ l
  set T := ∑ l ∈ Finset.Ico o b, ξ l
  have hu : (0:ℝ) < (o:ℝ) - a := sub_pos.2 (by exact_mod_cast hao)
  have hv : (0:ℝ) < (b:ℝ) - o := sub_pos.2 (by exact_mod_cast hob)
  set u := (o:ℝ) - a
  set v := (b:ℝ) - o
  let C := optBetween (latCost θ ξ) d₁ a + θ * u^3/12 + (θ * v^3/12 + optBetween (latCost θ ξ) b d₂)
    - (optBetween (latCost θ ξ) d₁ i + latCost θ ξ i j + optBetween (latCost θ ξ) j d₂)
  let P : Polynomial ℝ := Polynomial.C (1/u + 1/v) * Polynomial.X^2 +
    Polynomial.C (2*S/u - 2*T/v) * Polynomial.X + Polynomial.C (S^2/u + T^2/v + C)
  have hP : P ≠ 0 := by
    have h1 : (0:ℝ) < 1/u + 1/v := by positivity
    rw [← Polynomial.leadingCoeff_ne_zero, Polynomial.leadingCoeff_quadratic h1.ne']
    exact h1.ne'
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun t ht => ?_
  simp only [mem_ofPred_eq] at ht
  rw [latOpt_congr (ξ' := ξ) fun l _ hl => h0 l (by omega) t,
    latOpt_congr (ξ' := ξ) (i := b) fun l hl _ => h0 l (by omega) t,
    latOpt_congr (ξ' := ξ) (j := i) fun l _ hl => h0 l (by omega) t,
    latOpt_congr (ξ' := ξ) (i := j) fun l hl _ => h0 l (by omega) t,
    latCost_eq hθ _ a o, latCost_eq hθ _ o b, hs, hs, tieDir_left hp1 hp, tieDir_right hq hq1] at ht
  have h3 : latCost θ (fun l => ξ l + t * tieDir p o q l) i j = latCost θ ξ i j := by
    rw [latCost_eq hθ, latCost_eq hθ, hs, ← Finset.sum_Ico_consecutive (tieDir p o q) hio.le hoj.le,
      tieDir_left hp2 hp, tieDir_right hq hq2]
    ring_nf
  rw [h3] at ht
  simp only [mem_ofPred_eq, P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, C]
  linear_combination ht

/-- **Lemma B2.** No ties between chains through o and chains over o. -/
theorem no_tie (hθ : 0 ≤ θ) (o : ℕ) : ∀ᵐ ξ ∂gaussLaw, ∀ d₁ d₂ i j, d₁ ≤ i → i < o → o < j →
    j ≤ d₂ → optBetween (latCost θ ξ) d₁ o + optBetween (latCost θ ξ) o d₂ ≠
      optBetween (latCost θ ξ) d₁ i + latCost θ ξ i j + optBetween (latCost θ ξ) j d₂ := by
  simp only [ae_all_iff]
  intro d₁ d₂ i j h1 h2 h3 h4
  have h : ∀ a b : ℕ, ∀ᵐ ξ ∂gaussLaw, d₁ ≤ a → a < o → o < b → b ≤ d₂ →
      optBetween (latCost θ ξ) d₁ a + latCost θ ξ a o +
      (latCost θ ξ o b + optBetween (latCost θ ξ) b d₂) ≠
      optBetween (latCost θ ξ) d₁ i + latCost θ ξ i j + optBetween (latCost θ ξ) j d₂ := by
    intro a b
    simp only [eventually_imp_distrib_left]
    intro _ a2 a3 a4
    rw [ae_iff]
    simpa only [not_not] using tie_null hθ a2 a3 a4 h2 h3 h4
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (h a)] with ξ hξ
  obtain ⟨a, a1, a2, a3⟩ := optBetween_last (latCost θ ξ) (h1.trans_lt h2)
  obtain ⟨b, b1, b2, b3⟩ := optBetween_first (latCost θ ξ) (h3.trans_le h4)
  rw [a3, b3]
  exact hξ a b a1 a2 b1 b2

end OracleCount.GridGeneral
