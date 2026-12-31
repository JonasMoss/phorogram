import ScanCount.Curve
import Mathlib.Tactic

/-! # Finitely many cells reach the limit curve

For every number of bins per unit x between δ and M there are a price p and a plan, that is, a number
of wide bins and a number of narrow bins for every cell, that costs little more than curve p - p x. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {c F K : ℝ}

/-- The best number of wide bins per unit. -/
def wide (α s : ℝ) : ℝ := (2*α/s)^(1/3:ℝ)

theorem wide_opt {α s : ℝ} (hα : 0 < α) (hs : 0 < s) : 0 < wide α s ∧
    α/wide α s^2 + s*wide α s = psi α s ∧ α/wide α s^2 = s*wide α s/2 := by
  have h0 : 0 < wide α s := by unfold wide; positivity
  have h1 : wide α s^3 = 2*α/s := root_cube (by positivity)
  have h2 : α = s/2*wide α s^3 := by rw [h1]; field_simp
  have h3 : α/wide α s^2 = s*wide α s/2 := by
    rw [div_eq_iff (by positivity)]; linarith
  refine ⟨h0, ?_, h3⟩
  have h4 : α^(1/3:ℝ) = (s/2)^(1/3:ℝ)*wide α s := by
    have : wide α s = (wide α s^3)^(1/3:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    rw [this, ← Real.mul_rpow (by positivity) (by positivity), ← h2]
  have h5 : (s/2)^(1/3:ℝ)*(s/2)^(2/3:ℝ) = s/2 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [h3, psi, h4]
  calc s*wide α s/2 + s*wide α s = 3*wide α s*(s/2) := by ring
    _ = 3*wide α s*((s/2)^(1/3:ℝ)*(s/2)^(2/3:ℝ)) := by rw [h5]
    _ = _ := by ring

/-- The share of cuts with a narrow bin: 0 up to the price, 1 from ε above it. -/
def ramp (ε p v : ℝ) : ℝ := max 0 (min 1 ((v-p)/ε))

theorem ramp_mem (ε p v : ℝ) : 0 ≤ ramp ε p v ∧ ramp ε p v ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cost of one cell at the optimum. -/
theorem cell_cost {α ε p v : ℝ} (hα : 0 < α) (hε : 0 < ε) (hs : 0 < ps p v) :
    α/wide α (ps p v)^2 - v*(ramp ε p v*wide α (ps p v)) ≤
      psi α (ps p v) - p*(wide α (ps p v) + ramp ε p v*wide α (ps p v)) + ε*wide α (ps p v) := by
  obtain ⟨h0, h1, _⟩ := wide_opt hα hs
  set u := wide α (ps p v)
  rw [← h1]
  have hr := ramp_mem ε p v
  have key : p - ps p v + (p - v)*ramp ε p v ≤ ε := by
    unfold ps
    rcases le_total v p with h | h
    · rw [max_eq_right (by linarith)]
      have : ramp ε p v = 0 := by
        unfold ramp
        exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
      rw [this]; linarith
    · rw [max_eq_left (by linarith)]
      rcases le_total (v-p) ε with h' | h'
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) hr.1]
      · have : ramp ε p v = 1 := by
          unfold ramp
          rw [min_eq_left ((one_le_div hε).mpr h')]; exact max_eq_right zero_le_one
        rw [this]; linarith
  have := mul_le_mul_of_nonneg_right key h0.le
  linarith

/-- A plan for J cells: the bounds α and v of the cells, and the numbers u and y of wide and of
narrow bins per unit. -/
structure Plan (f g : ℝ → ℝ) (J : ℕ) (α v u y : ℕ → ℝ) (ζ : ℝ) : Prop where
  top : ∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), g x^2/12 + ζ ≤ α j
  low : ∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), v j ≤ f x
  v_nonneg : ∀ j < J, 0 ≤ v j
  u_pos : ∀ j < J, 0 < u j
  y_nonneg : ∀ j < J, 0 ≤ y j
  y_le : ∀ j < J, y j ≤ u j

/-- The average over the cells. -/
def mid (J : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range J, 1/(J:ℝ)*φ j

theorem mid_mono {J : ℕ} {φ ψ : ℕ → ℝ} (h : ∀ j < J, φ j ≤ ψ j) : mid J φ ≤ mid J ψ :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj)) (by positivity)

theorem mid_add {J : ℕ} (φ ψ : ℕ → ℝ) : mid J (fun j => φ j + ψ j) = mid J φ + mid J ψ := by
  simp only [mid, mul_add, Finset.sum_add_distrib]

theorem mid_mul {J : ℕ} (a : ℝ) (φ : ℕ → ℝ) : mid J (fun j => a*φ j) = a*mid J φ := by
  simp only [mid, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem mid_const {J : ℕ} (hJ : 0 < J) (a : ℝ) : mid J (fun _ => a) = a := by
  have : (0:ℝ) < J := by exact_mod_cast hJ
  simp only [mid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

theorem mid_single {J : ℕ} (hJ : 0 < J) {i : ℕ} (hi : i < J) (a : ℝ) :
    mid J (fun j => if j = i then J*a else 0) = a := by
  have : (0:ℝ) < J := by exact_mod_cast hJ
  simp only [mid, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hi, if_true]
  field_simp

theorem cell_mem {J j : ℕ} (hj : j < J) {x : ℝ} (hx : x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J)) :
    x ∈ Icc (0:ℝ) 1 := by
  have : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have h1 : (((j+1:ℕ):ℝ)/J) ≤ 1 := by rw [div_le_one this]; exact_mod_cast hj
  exact ⟨le_trans (by positivity) hx.1, hx.2.trans h1⟩

theorem cell_sum {J : ℕ} (hJ : 0 < J) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ∑ j ∈ Finset.range J, ∫ x in ((j:ℝ)/J)..(((j+1:ℕ):ℝ)/J), φ x = ∫ x in (0:ℝ)..1, φ x := by
  have h0 : (0:ℝ) < J := by exact_mod_cast hJ
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/J)]
  · simp [h0.ne']
  · intro j hj
    refine (hφ.mono ?_).intervalIntegrable
    have h1 : (j:ℝ)/J ≤ ((j+1:ℕ):ℝ)/J := by gcongr; exact_mod_cast Nat.le_succ j
    rw [uIcc_of_le h1]
    exact fun x hx => cell_mem hj hx

end OracleCount.ScanCount
