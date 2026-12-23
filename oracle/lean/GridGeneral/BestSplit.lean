module

public import GridGeneral.BestPhi
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Cutting cells into halves

The noise on half cells is built from two independent copies of the noise: g for the sums over the
whole cells, z for the differences inside them (`gaussLaw_fine`). A bin may be cut once, after its
first half cell. Whatever g is, the cut gains δ³/16 up to the square of the distance of z from a
number that depends on g only (`split_cost`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

/-- Noise on half cells: sums from g, differences from z. -/
def fine (p : (ℕ → ℝ) × (ℕ → ℝ)) (l : ℕ) : ℝ :=
  (√2)⁻¹ * if l % 2 = 0 then p.1 (l/2) - p.2 (l/2) else p.1 (l/2) + p.2 (l/2)

theorem fine_even (g z : ℕ → ℝ) (i : ℕ) : fine (g, z) (2*i) = (√2)⁻¹ * (g i - z i) := by
  simp [fine]

theorem fine_odd (g z : ℕ → ℝ) (i : ℕ) : fine (g, z) (2*i+1) = (√2)⁻¹ * (g i + z i) := by
  have h1 : (2*i+1) % 2 = 1 := by omega
  have h2 : (2*i+1) / 2 = i := by omega
  simp [fine, h2]

theorem fine_measurable : Measurable fine := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold fine
  split_ifs <;> fun_prop

/-- Pairs of a sequence. -/
def pairs (h : ℕ → ℝ) (i : ℕ) : ℝ × ℝ := (h (2*i), h (2*i+1))

/-- The sequence of the entries of the pairs. -/
def unpair (w : ℕ → ℝ × ℝ) (l : ℕ) : ℝ := if l % 2 = 0 then (w (l/2)).1 else (w (l/2)).2

theorem unpair_measurable : Measurable unpair := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold unpair
  split_ifs <;> fun_prop

theorem unpair_pairs (h : ℕ → ℝ) : unpair (pairs h) = h := by
  funext l
  unfold unpair pairs
  split_ifs with h1
  · exact congrArg h (by omega)
  · exact congrArg h (by omega)

/-- Pairs of the noise are independent and have the product law. -/
theorem gaussLaw_pairs : gaussLaw.map pairs =
    Measure.infinitePi fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hinj : Function.Injective fun p : ℕ × Fin 2 => 2 * p.1 + (p.2:ℕ) := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h
    have h1 := r.isLt
    have h2 := s.isLt
    simp only at h
    exact Prod.ext (by simp only; omega) (Fin.ext (by simp only; omega))
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) hinj
  have h2 := Measure.infinitePi_map_curry (X := ℝ)
    fun (_ : ℕ) (_ : Fin 2) => gaussianReal 0 1
  have h3 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : Fin 2 => gaussianReal 0 1)
    (f := fun _ y => (y 0, y 1)) (fun _ => by fun_prop)
  have h4 : (Measure.infinitePi fun _ : Fin 2 => gaussianReal 0 1).map
      (fun y => (y 0, y 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  simp only [h4] at h3
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h3
  exact h3

/-- **The noise on half cells.** -/
theorem gaussLaw_fine : (gaussLaw.prod gaussLaw).map fine = gaussLaw := by
  let rot := ContinuousLinearMap.rotation (E := ℝ) (-(Real.pi/4))
  have h1 : (gaussLaw.prod gaussLaw).map (fun p i => (p.1 i, p.2 i)) =
      Measure.infinitePi fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    Measure.infinitePi_prod_infinitePi (fun _ : ℕ => gaussianReal 0 1)
  have h2 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ => rot) (fun _ => rot.continuous.measurable)
  have h3 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map rot =
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    IsGaussian.map_rotation_eq_self (by simp) _
  simp only [h3] at h2
  have hr : Measurable fun (w : ℕ → ℝ × ℝ) i => rot (w i) :=
    measurable_pi_iff.2 fun i => rot.continuous.measurable.comp (measurable_pi_apply i)
  have hp : Measurable fun (p : (ℕ → ℝ) × (ℕ → ℝ)) i => (p.1 i, p.2 i) := by fun_prop
  have hq : Measurable pairs := by unfold pairs; fun_prop
  have e : fine = unpair ∘ (fun (w : ℕ → ℝ × ℝ) i => rot (w i)) ∘ fun p i => (p.1 i, p.2 i) := by
    funext p l
    have hs : √2 / 2 = (√2)⁻¹ := by
      rw [div_eq_iff two_ne_zero, ← div_eq_inv_mul, eq_div_iff (by positivity),
        Real.mul_self_sqrt two_pos.le]
    simp only [Function.comp, unpair, fine, rot, ContinuousLinearMap.rotation_apply,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, hs, smul_eq_mul]
    split_ifs <;> ring
  rw [e, ← Measure.map_map unpair_measurable (hr.comp hp), ← Measure.map_map hr hp, h1, h2,
    ← gaussLaw_pairs, Measure.map_map unpair_measurable hq]
  have : unpair ∘ pairs = id := funext unpair_pairs
  rw [this, Measure.map_id]

/-! ### Costs -/

theorem fine_sum (g z : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ l ∈ Finset.Ico (2*i) (2*j), fine (g, z) l = √2 * ∑ l ∈ Finset.Ico i j, g l := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hs : (√2)⁻¹ * 2 = √2 := by
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt two_pos.le]
    rw [show 2*(j+1) = 2*j+1+1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top h, fine_even, fine_odd,
      mul_add]
    linear_combination g j * hs

/-- A bin of whole cells costs the same on both meshes. -/
theorem fine_cost (δ : ℝ) (g z : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    modelCost 1 1 (δ/2) (fine (g, z)) (2*i) (2*j) = modelCost 1 1 δ g i j := by
  have h1 : (j:ℝ) - i ≠ 0 := (sub_pos.2 (Nat.cast_lt.2 h)).ne'
  unfold modelCost
  rw [fine_sum g z h.le, mul_pow (√2), Real.sq_sqrt two_pos.le]
  push_cast
  rw [← mul_sub]
  field_simp

/-- The point near which z has to be. -/
def center (g : ℕ → ℝ) (i j : ℕ) : ℝ := g i - (∑ l ∈ Finset.Ico i j, g l) / ((j:ℝ) - i)

/-- One cut after the first half cell. -/
theorem split_cost {δ : ℝ} (hδ : 0 < δ) (g z : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    modelCost 1 1 (δ/2) (fine (g, z)) (2*i) (2*i+1) +
      modelCost 1 1 (δ/2) (fine (g, z)) (2*i+1) (2*j) ≤
    modelCost 1 1 δ g i j - (δ^3/16 - (z i - center g i j)^2) := by
  have hs2 : (√2)^2 = 2 := Real.sq_sqrt two_pos.le
  have hs0 : 0 < √2 := by positivity
  have h1 : ∑ l ∈ Finset.Ico (2*i) (2*i+1), fine (g, z) l = fine (g, z) (2*i) := by simp
  have h2 : ∑ l ∈ Finset.Ico (2*i+1) (2*j), fine (g, z) l =
      √2 * (∑ l ∈ Finset.Ico i j, g l) - fine (g, z) (2*i) := by
    rw [← fine_sum g z h.le, ← Finset.sum_Ico_consecutive (fine (g, z))
      (show 2*i ≤ 2*i+1 by omega) (show 2*i+1 ≤ 2*j by omega), h1]
    ring
  unfold modelCost center
  rw [h1, h2, fine_even]
  set S := ∑ l ∈ Finset.Ico i j, g l
  push_cast
  have hn : (1:ℝ) ≤ (j:ℝ) - i := by
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = (j:ℝ) - i := ⟨_, rfl⟩
  have e1 : (2:ℝ)*j - (2*i+1) = 2*n - 1 := by rw [hn']; ring
  have e2 : (2:ℝ)*i + 1 - 2*i = 1 := by ring
  rw [e1, e2, ← hn']
  rw [← hn'] at hn
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < 2*n - 1 := by linarith
  -- the squares
  obtain ⟨u, hu⟩ : ∃ u, u = (√2)⁻¹ * (g i - z i) := ⟨_, rfl⟩
  have hu2 : g i - z i = √2 * u := by rw [hu, mul_inv_cancel_left₀ hs0.ne']
  rw [← hu]
  have e3 : u^2 + (√2*S - u)^2/(2*n-1) = S^2/n + n/(2*n-1) * (√2*u - S/n)^2 := by
    have h3 : (√2*S - u)^2 = 2*S^2 - 2*(√2*S*u) + u^2 := by
      linear_combination S^2 * hs2
    have h4 : (√2*u - S/n)^2 = 2*u^2 - 2*(√2*S*u)/n + S^2/n^2 := by
      linear_combination u^2 * hs2
    rw [h3, h4]; generalize √2*S*u = v; field_simp; ring
  have e4 : n/(2*n-1) * (√2*u - S/n)^2 ≤ (z i - (g i - S/n))^2 := by
    have h5 : (z i - (g i - S/n))^2 = (√2*u - S/n)^2 := by rw [← hu2]; ring
    rw [h5]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [div_le_one hm0]; linarith
  -- the cubes
  have e5 : (δ/2)^3/12 + ((2*n-1)*(δ/2))^3/12 ≤ (n*δ)^3/12 - δ^3/16 := by
    have h7 : (n*δ)^3/12 - δ^3/16 - ((δ/2)^3/12 + ((2*n-1)*(δ/2))^3/12) =
        δ^3 * ((n-1)*(2*n+1)/16) := by ring
    have h8 : 0 ≤ δ^3 * ((n-1)*(2*n+1)/16) :=
      mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
    linarith
  simp only [one_pow, one_mul, div_one]
  linarith

end OracleCount.GridGeneral
