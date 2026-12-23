module

public import Tolerance.Stop
public import Tolerance.Pattern
public import GridH1.LevelBound
import Mathlib.Tactic

/-! # All levels at once

A countable family of level curves with weights of sum at most one is given. For each curve the
windows of the stopping rule start where the path is close to the curve. The products of the weights
of the windows have mean at most one. So one random variable of logarithmic mean controls the
number of observations and the number of patterns in the windows, for all curves at once
(`union_bound`). -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk

variable {n : ℕ} {t₀ η : ℝ} {M N : ℕ} {Good : ℕ → Prop} {ι : Type}

/-- The centered number of points before t. -/
def pathAt (n : ℕ) (t : ℝ) (w : Batch) : ℝ := countIn (Ico 0 t) w - n*t

/-- The left end of the fine cell j. -/
def meshPt (t₀ η : ℝ) (j : ℕ) : ℝ := t₀ + j*η

/-- The window from j is good, and the path is close to the level v j there. -/
def Close (n : ℕ) (t₀ η δ : ℝ) (Good : ℕ → Prop) (v : ℕ → ℝ) (j : ℕ) (w : Batch) : Prop :=
  Good j ∧ |pathAt n (meshPt t₀ η j) w - v j| ≤ δ

theorem mesh_mono (hη : 0 ≤ η) {i j : ℕ} (h : i ≤ j) : meshPt t₀ η i ≤ meshPt t₀ η j := by
  unfold meshPt
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  nlinarith

theorem mesh_add (t₀ η : ℝ) (j M : ℕ) : meshPt t₀ η (j+M) = meshPt t₀ η j + M*η := by
  unfold meshPt; push_cast; ring

/-- The weight of the window from j. -/
def winWt (ω : ℝ → Batch → ℝ≥0∞) (t₀ η : ℝ) (M N j : ℕ) (w : Batch) : ℝ≥0∞ :=
  if j + M ≤ N then ω (meshPt t₀ η j) w else 1

/-- The product over the stopping windows has mean at most one. -/
theorem stop_mean (ht : 0 ≤ t₀) (hη : 0 ≤ η) (hN : t₀ + N*η ≤ 1) (δ : ℝ) (v : ℕ → ℝ)
    {ω : ℝ → Batch → ℝ≥0∞}
    (h1 : ∀ a, Measurable[regionField (Ico a (a+M*η))] (ω a))
    (h2 : ∀ a, 0 ≤ a → a+M*η ≤ 1 → ∫⁻ w, ω a w ∂poissonSample uniformTime n ≤ 1) (k : ℕ) :
    Measurable (stopProd (Close n t₀ η δ Good v) (winWt ω t₀ η M N) M k 0) ∧
    ∫⁻ w, stopProd (Close n t₀ η δ Good v) (winWt ω t₀ η M N) M k 0 w
      ∂poissonSample uniformTime n ≤ 1 := by
  have hm0 (j : ℕ) : 0 ≤ meshPt t₀ η j := by unfold meshPt; positivity
  let F (j : ℕ) : MeasurableSpace Batch := regionField (Ico 0 (meshPt t₀ η j))
  have hF (i j : ℕ) (hij : i ≤ j) : F i ≤ F j :=
    region_mono measurableSet_Ico measurableSet_Ico (Ico_subset_Ico_right (mesh_mono hη hij))
  have hF0 (j : ℕ) : F j ≤ (inferInstance : MeasurableSpace Batch) := region_le measurableSet_Ico
  have hA (j : ℕ) : MeasurableSet[F j] {w | Close n t₀ η δ Good v j w} := by
    have h3 : Measurable[F j] fun w => |pathAt n (meshPt t₀ η j) w - v j| := by
      have h4 := region_count (measurableSet_Ico (a := (0:ℝ)) (b := meshPt t₀ η j))
        measurableSet_Ico Subset.rfl
      exact (Measurable.of_discrete (f := fun k : ℕ =>
        |(k:ℝ) - n*meshPt t₀ η j - v j|)).comp h4
    have h5 : MeasurableSet[F j] {w | |pathAt n (meshPt t₀ η j) w - v j| ≤ δ} :=
      h3 measurableSet_Iic
    by_cases hG : Good j
    · convert h5 using 1; ext w; simp [Close, hG]
    · convert @MeasurableSet.empty _ (F j) using 1; ext w; simp [Close, hG]
  have hsub (j : ℕ) : Ico (meshPt t₀ η j) (meshPt t₀ η j + M*η) ⊆ Ico 0 (meshPt t₀ η (j+M)) := by
    rw [mesh_add]; exact Ico_subset_Ico_left (hm0 j)
  have hξ (j : ℕ) : Measurable[F (j+M)] (winWt ω t₀ η M N j) := by
    unfold winWt
    split
    · exact (h1 _).mono (region_mono measurableSet_Ico measurableSet_Ico (hsub j)) le_rfl
    · exact measurable_const
  have hmean (j : ℕ) (Y : Batch → ℝ≥0∞) (hY : Measurable[F j] Y) :
      ∫⁻ w, Y w * winWt ω t₀ η M N j w ∂poissonSample uniformTime n ≤
        ∫⁻ w, Y w ∂poissonSample uniformTime n := by
    unfold winWt
    split
    · next hj =>
      refine region_mul n measurableSet_Ico measurableSet_Ico ?_ hY (h1 _) (h2 _ (hm0 j) ?_)
      · exact Set.disjoint_left.mpr fun x hx hx' => hx.2.not_ge hx'.1
      · rw [← mesh_add]
        refine le_trans (mesh_mono hη hj) ?_
        exact hN
    · simp
  refine ⟨stopProd_meas (fun j => hF0 j _ (hA j)) (fun j => (hξ j).mono (hF0 _) le_rfl) _ _, ?_⟩
  have h3 := stopProd_mean (P := poissonSample uniformTime n) hF hF0 hA hξ hmean k 0
    (fun _ => 1) measurable_const
  simpa using h3

/-- One variable for all curves. -/
theorem stop_union : ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ (t₀ η δ : ℝ) (M N : ℕ) (Good : ℕ → Prop)
    (ι : Type) [Countable ι] (v : ι → ℕ → ℝ) (W : ι → ℝ≥0∞) (ω : ℝ → Batch → ℝ≥0∞),
    0 ≤ t₀ → 0 ≤ η → t₀ + N*η ≤ 1 → ∑' i, W i ≤ 1 →
    (∀ a, Measurable[regionField (Ico a (a+M*η))] (ω a)) →
    (∀ a, 0 ≤ a → a+M*η ≤ 1 → ∫⁻ w, ω a w ∂poissonSample uniformTime n ≤ 1) →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ 1 + log (D*√n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i κ t, ENNReal.ofReal (exp (-κ)) ≤ W i →
        ENNReal.ofReal (exp t) ≤
          stopProd (Close n t₀ η δ Good (v i)) (winWt ω t₀ η M N) M N 0 (times f X) →
        t ≤ κ + Z X := by
  obtain ⟨D, hD, henv⟩ := GridH1.dens_envelope
  refine ⟨D, hD, fun n hn t₀ η δ M N Good ι _ v W ω ht hη hN hW h1 h2 {f g} hf => ?_⟩
  have hst (i : ι) := stop_mean (n := n) (Good := Good) ht hη hN δ (v i) h1 h2 N
  let F (w : Batch) : ℝ≥0∞ := ∑' i, W i *
    stopProd (Close n t₀ η δ Good (v i)) (winWt ω t₀ η M N) M N 0 w
  have hF : Measurable F := Measurable.tsum fun i => (hst i).1.const_mul _
  have hI : ∫⁻ w, F w ∂poissonSample uniformTime n ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    simp only [F]
    rw [lintegral_tsum fun i => ((hst i).1.const_mul _).aemeasurable]
    refine le_trans (tsum_le_tsum fun i => ?_) hW
    rw [lintegral_const_mul _ (hst i).1]
    exact mul_le_of_le_one_right' (hst i).2
  obtain ⟨Z, z1, z2, z3, z4⟩ := henv n hn F 1 hF le_rfl hI hf
  rw [mul_one] at z3
  refine ⟨Z, z1, z2, z3, ?_⟩
  filter_upwards [z4] with X hX i κ t hκ ht'
  have h3 := hX (t-κ) (by
    refine le_trans ?_ (le_tsum _ i)
    rw [show t-κ = -κ+t by ring, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul' hκ ht')
  linarith

/-- The stopping windows of a sample. -/
def winSet (n : ℕ) (t₀ η δ : ℝ) (Good : ℕ → Prop) (M N : ℕ) (v : ℕ → ℝ) (w : Batch) : Finset ℕ :=
  stops (Close n t₀ η δ Good v) M N 0 w

theorem prod_exp (S : Finset ℕ) (φ : ℕ → ℝ) :
    ∏ j ∈ S, ENNReal.ofReal (exp (φ j)) = ENNReal.ofReal (exp (∑ j ∈ S, φ j)) := by
  rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun j _ => (exp_pos _).le]

/-- **The bound for all curves at once.** -/
theorem union_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ (t₀ η δ p₀ : ℝ) (M N : ℕ)
    (Good : ℕ → Prop) (ι : Type) [Countable ι] (v : ι → ℕ → ℝ) (W : ι → ℝ≥0∞),
    0 ≤ t₀ → 0 < η → 0 < M → t₀ + N*η ≤ 1 → ∑' i, W i ≤ 1 → (∀ j, Good j → j + M ≤ N) →
    (∀ a, 0 ≤ a → a+M*η ≤ 1 → p₀ ≤ (poissonSample uniformTime n).real (patternSet n a (M*η))) →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ 2*(1 + log (D*√n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i κ, ENNReal.ofReal (exp (-κ)) ≤ W i →
        ((∑ j ∈ winSet n t₀ η δ Good M N (v i) (times f X),
            countIn (Ico (meshPt t₀ η j) (meshPt t₀ η j + M*η)) (times f X) : ℕ):ℝ) ≤
          2*(n*(M*η))*(winSet n t₀ η δ Good M N (v i) (times f X)).card + κ + Z X ∧
        p₀/2*(winSet n t₀ η δ Good M N (v i) (times f X)).card ≤
          log 2 * ((winSet n t₀ η δ Good M N (v i) (times f X)).filter fun j =>
            times f X ∈ patternSet n (meshPt t₀ η j) (M*η)).card + κ + Z X := by
  obtain ⟨D, hD, H⟩ := stop_union
  refine ⟨D, hD, fun n hn t₀ η δ p₀ M N Good ι _ v W ht hη hM hN hW hG hp {f g} hf => ?_⟩
  have hh : 0 < M*η := by positivity
  obtain ⟨Z₁, a1, a2, a3, a4⟩ := H n hn t₀ η δ M N Good ι v W (fun a => countWt n a (M*η)) ht hη.le
    hN hW (fun a => countWt_region n a _) (fun a ha ha' => countWt_mean n ha hh ha') hf
  obtain ⟨Z₂, b1, b2, b3, b4⟩ := H n hn t₀ η δ M N Good ι v W (fun a => patWt p₀ n a (M*η)) ht hη.le
    hN hW (fun a => patWt_region p₀ n a hh) (fun a ha ha' => patWt_mean n hh (hp a ha ha')) hf
  refine ⟨fun X => Z₁ X + Z₂ X, a1.add b1, fun X => add_nonneg (a2 X) (b2 X), ?_, ?_⟩
  · rw [integral_add a1 b1]; linarith
  filter_upwards [a4, b4] with X hX hX' i κ hκ
  let S := winSet n t₀ η δ Good M N (v i) (times f X)
  have hS (j) (hj : j ∈ S) : j + M ≤ N := hG j (stops_mem hj).1.1
  have k1 := hX i κ (∑ j ∈ S, ((countIn (Ico (meshPt t₀ η j) (meshPt t₀ η j + M*η))
    (times f X):ℝ) - 2*(n*(M*η)))) hκ (by
      rw [stopProd_eq hM, ← prod_exp]
      refine le_of_eq (Finset.prod_congr rfl fun j hj => ?_)
      rw [winWt, ite_eq_left (hS j hj)]; rfl)
  have k2 := hX' i κ (∑ j ∈ S, (p₀/2 - log 2 * if times f X ∈ patternSet n (meshPt t₀ η j) (M*η)
    then 1 else 0)) hκ (by
      rw [stopProd_eq hM, ← prod_exp]
      refine le_of_eq (Finset.prod_congr rfl fun j hj => ?_)
      rw [winWt, ite_eq_left (hS j hj)]; rfl)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at k1 k2
  rw [← Finset.mul_sum, Finset.sum_boole] at k2
  have z1 := a2 X
  have z2 := b2 X
  constructor
  · push_cast
    change _ ≤ 2*(n*(M*η))*(S.card:ℝ) + κ + (Z₁ X + Z₂ X)
    linarith
  · change p₀/2*(S.card:ℝ) ≤ log 2 * ((S.filter fun j => _).card:ℝ) + κ + (Z₁ X + Z₂ X)
    linarith

end OracleCount.Tolerance
