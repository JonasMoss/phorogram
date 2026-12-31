module
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # Physical histogram fits in the normalized trial coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 1. With physical
location x₀+h*z, multiply cumulative mass by k, histogram heights by
k*h, and the price per bin by k²*h. Each path cost then gets the
same positive factor, including for competitors of a different length.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a δ x₀ h k : ℝ} {M q : ℝ → ℝ} {price : ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem mem_lattice_normalize {z : ℝ} (hh : 0 < h) :
    z ∈ latticeSites ((a-x₀)/h) (δ/h) ↔ x₀+h*z ∈ latticeSites a δ := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    field_simp
    ring
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    field_simp
    linarith

/-- Affine change of variables, also for arbitrary targets in the
interval-integral convention. -/
theorem histogramFee_normalize (M q : ℝ → ℝ) (price x₀ k : ℝ) (hh : 0 < h) (v w : ℝ) :
    histogramFee (fun z => k*M (x₀+h*z)) (fun z => k*h*q (x₀+h*z)) (k^2*h*price) v w =
    k^2*h*histogramFee M q price (x₀+h*v) (x₀+h*w) := by
  let d := (M (x₀+h*w)-M (x₀+h*v))/((x₀+h*w)-(x₀+h*v))
  have hd : (k*M (x₀+h*w)-k*M (x₀+h*v))/(w-v) = k*h*d := by
    unfold d
    rw [add_sub_add_left_eq_sub, ← mul_sub h, ← mul_sub k, mul_assoc k, div_mul_eq_div_div,
      div_right_comm, mul_div_cancel₀ _ hh.ne', mul_div_assoc]
  unfold histogramFee
  rw [hd]
  simp_rw [← mul_sub, mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun z => (d-q z)^2) hh.ne' x₀,smul_eq_mul]
  unfold d
  field_simp

theorem BestPath.normalize_histogram (hx : BestPath (latticeSites a δ) (histogramFee M q price) x n)
    (x₀ : ℝ) (hh : 0 < h) (hk : 0 < k) :
    BestPath (latticeSites ((a-x₀)/h) (δ/h))
      (histogramFee (fun z => k*M (x₀+h*z)) (fun z => k*h*q (x₀+h*z)) (k^2*h*price))
      (fun i => (x i-x₀)/h) n := by
  have cancel (y : ℝ) : x₀+h*((y-x₀)/h) = y := by rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel]
  refine ⟨?_,fun i hi => (div_lt_div_iff_of_pos_right hh).mpr (sub_lt_sub_right (hx.inc i hi) _),?_⟩
  · intro i hi
    exact (mem_lattice_normalize hh).mpr (by rw [cancel]; exact hx.mem i hi)
  intro y m h0 hm hmem hinc
  have hy := hx.best (fun i => x₀+h*y i) m (by rw [h0,cancel]) (by rw [hm,cancel])
    (fun i hi => (mem_lattice_normalize hh).mp (hmem i hi))
    (fun i hi => add_lt_add_right (mul_lt_mul_of_pos_left (hinc i hi) hh) _)
  simp only [pathCost,histogramFee_normalize M q price x₀ k hh,cancel,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

end OracleCount.GridCone
