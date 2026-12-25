module

public import TameBins.SparseInterface
public import TameBins.NearBasic
import Mathlib.Tactic

/-!
# The ends in logarithmic coordinates

An end is a side of a point or an end of the line. `e.pt u` is the point at the distance
`exp (± u)`, so `u → ∞` runs into the end, for all four kinds of ends. The mass of a set near the
end is the integral of `e.psi f`, which is the distance times `f`, over `u`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends
open TameBins.Exhaust (seg Nice)

/-- An end: `z` is the point, `σ` the direction. `ρ = -1` for a side of `z`, and `ρ = 1` for an end
of the line, with `z = 0`. -/
@[ext]
structure End where
  z : ℝ
  σ : ℝ
  ρ : ℝ
  dir : σ = 1 ∨ σ = -1
  kind : (ρ = 1 ∧ z = 0) ∨ ρ = -1

variable {f : ℝ → ℝ} {e : End} {u v w a : ℝ} {S T : Set ℝ}

namespace End

/-- The point with `|log t| = u`, where `t` is the distance to the end. -/
def pt (e : End) (u : ℝ) : ℝ := e.z + e.σ * Real.exp (e.ρ * u)

/-- `t f(t)` as a function of `u`. -/
def psi (e : End) (f : ℝ → ℝ) (u : ℝ) : ℝ := Real.exp (e.ρ * u) * f (e.pt u)

/-- The neighbourhood `u > a` of the end. -/
def arm (e : End) (a : ℝ) : Set ℝ := e.pt '' Ioi a

theorem sq_dir (e : End) : e.σ * e.σ = 1 := by rcases e.dir with h | h <;> simp [h]

theorem abs_dir (e : End) : |e.σ| = 1 := by rcases e.dir with h | h <;> simp [h]

theorem rho (e : End) : e.ρ = 1 ∨ e.ρ = -1 := e.kind.imp And.left id

theorem sq_rho (e : End) : e.ρ * e.ρ = 1 := by rcases e.rho with h | h <;> simp [h]

theorem abs_rho (e : End) : |e.ρ| = 1 := by rcases e.rho with h | h <;> simp [h]

theorem dir_ne (e : End) : e.σ ≠ 0 := by rcases e.dir with h | h <;> simp [h]

theorem rho_ne (e : End) : e.ρ ≠ 0 := by rcases e.rho with h | h <;> simp [h]

theorem dist_pt (e : End) (u : ℝ) : |e.pt u - e.z| = Real.exp (e.ρ * u) := by
  simp [pt, abs_mul, abs_dir]

theorem mul_pt (e : End) (u : ℝ) : e.σ * (e.pt u - e.z) = Real.exp (e.ρ * u) := by
  rw [pt, add_sub_cancel_left, ← mul_assoc, sq_dir, one_mul]

theorem hasDerivAt_pt (e : End) (u : ℝ) :
    HasDerivAt e.pt (e.σ * e.ρ * Real.exp (e.ρ * u)) u := by
  have h1 : HasDerivAt (fun u => e.ρ * u) e.ρ u := by simpa using (hasDerivAt_id u).const_mul e.ρ
  exact ((h1.exp.const_mul e.σ).const_add e.z).congr_deriv (by ring)

theorem continuous_pt (e : End) : Continuous e.pt := by unfold pt; fun_prop

theorem injective_pt (e : End) : Function.Injective e.pt := by
  intro x y h
  have h1 := congrArg (fun x => e.σ * (x - e.z)) h
  simp only [mul_pt] at h1
  exact mul_left_cancel₀ e.rho_ne (Real.exp_injective h1)

theorem mem_slice (e : End) {x : ℝ} :
    x ∈ e.pt '' S ↔ 0 < e.σ * (x - e.z) ∧ e.ρ * Real.log (e.σ * (x - e.z)) ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mul_pt, Real.log_exp, ← mul_assoc, sq_rho, one_mul]
    exact ⟨Real.exp_pos _, hu⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    rw [pt, ← mul_assoc, sq_rho, one_mul, Real.exp_log h1, ← mul_assoc, sq_dir]
    ring

theorem measurableSet_slice (e : End) (hS : MeasurableSet S) : MeasurableSet (e.pt '' S) :=
  hS.image_of_continuousOn_injOn e.continuous_pt.continuousOn e.injective_pt.injOn

theorem abs_deriv_pt (e : End) (u : ℝ) : |e.σ * e.ρ * Real.exp (e.ρ * u)| = Real.exp (e.ρ * u) := by
  rw [abs_mul, abs_mul, abs_dir, abs_rho, one_mul, one_mul, Real.abs_exp]

theorem setIntegral_slice (e : End) (hS : MeasurableSet S) (g : ℝ → ℝ) :
    ∫ x in e.pt '' S, g x = ∫ u in S, e.psi g u := by
  rw [integral_image_eq_integral_abs_deriv_smul hS
    (fun u _ => (e.hasDerivAt_pt u).hasDerivWithinAt) e.injective_pt.injOn]
  simp only [abs_deriv_pt, smul_eq_mul, psi]

theorem integrableOn_slice (e : End) (hS : MeasurableSet S) {g : ℝ → ℝ} :
    IntegrableOn g (e.pt '' S) ↔ IntegrableOn (e.psi g) S := by
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hS
    (fun u _ => (e.hasDerivAt_pt u).hasDerivWithinAt) e.injective_pt.injOn]
  simp only [abs_deriv_pt, smul_eq_mul]
  rfl

theorem f_pt (e : End) (f : ℝ → ℝ) (u : ℝ) : f (e.pt u) = Real.exp (-(e.ρ * u)) * e.psi f u := by
  rw [psi, ← mul_assoc, ← Real.exp_add]; simp

/-- The image of an open interval is an open interval. -/
theorem slice_Ioo (e : End) (h : v ≤ w) : ∃ b c, b ≤ c ∧ e.pt '' Ioo v w = Ioo b c ∧
    c - b = |Real.exp (e.ρ * w) - Real.exp (e.ρ * v)| ∧ Icc b c = e.pt '' Icc v w := by
  have hm : StrictMono e.pt ∨ StrictAnti e.pt := by
    rcases e.dir with h1 | h1 <;> rcases e.rho with h2 | h2
    · exact .inl fun x y hxy => by simpa [pt, h1, h2] using hxy
    · exact .inr fun x y hxy => by simpa [pt, h1, h2] using hxy
    · exact .inr fun x y hxy => by
        have := Real.exp_lt_exp.2 hxy
        simp only [pt, h1, h2, one_mul, neg_one_mul]; linarith
    · exact .inl fun x y hxy => by
        have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
        simp only [pt, h1, h2, neg_one_mul]; linarith
  have hd : |e.pt w - e.pt v| = |Real.exp (e.ρ * w) - Real.exp (e.ρ * v)| := by
    rw [pt, pt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_dir, one_mul]
  rcases hm with hm | hm
  · have h1 := hm.monotone h
    refine ⟨e.pt v, e.pt w, h1, ?_, by rw [← hd, abs_of_nonneg (sub_nonneg.2 h1)], ?_⟩
    · refine Subset.antisymm ?_ (intermediate_value_Ioo h e.continuous_pt.continuousOn)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm hx.1, hm hx.2⟩
    · refine Subset.antisymm (intermediate_value_Icc h e.continuous_pt.continuousOn) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm.monotone hx.1, hm.monotone hx.2⟩
  · have h1 := hm.antitone h
    refine ⟨e.pt w, e.pt v, h1, ?_, by rw [← hd, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)], ?_⟩
    · refine Subset.antisymm ?_ (intermediate_value_Ioo' h e.continuous_pt.continuousOn)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm hx.2, hm hx.1⟩
    · refine Subset.antisymm (intermediate_value_Icc' h e.continuous_pt.continuousOn) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm.antitone hx.2, hm.antitone hx.1⟩

/-- The arm as an interval with the distance as coordinate. -/
theorem mem_arm (e : End) {x : ℝ} : x ∈ e.arm a ↔ 0 < e.σ * (x - e.z) ∧
    a < e.ρ * Real.log (e.σ * (x - e.z)) := e.mem_slice

theorem mem_arm_top (e : End) (h : e.ρ = 1) {x : ℝ} : x ∈ e.arm a ↔ Real.exp a < e.σ * x := by
  have hz : e.z = 0 := by
    rcases e.kind with h1 | h1
    · exact h1.2
    · rw [h] at h1; norm_num at h1
  rw [mem_arm, h, hz, sub_zero, one_mul]
  constructor
  · rintro ⟨h1, h2⟩; exact (Real.lt_log_iff_exp_lt h1).1 h2
  · intro h1
    have h2 := (Real.exp_pos a).trans h1
    exact ⟨h2, (Real.lt_log_iff_exp_lt h2).2 h1⟩

theorem mem_arm_zero (e : End) (h : e.ρ = -1) {x : ℝ} :
    x ∈ e.arm a ↔ 0 < e.σ * (x - e.z) ∧ e.σ * (x - e.z) < Real.exp (-a) := by
  rw [mem_arm, h, neg_one_mul]
  refine and_congr_right fun h1 => ?_
  rw [lt_neg, Real.log_lt_iff_lt_exp h1]

theorem isOpen_arm (e : End) (a : ℝ) : IsOpen (e.arm a) := by
  rcases e.rho with h | h
  · have : e.arm a = {x | Real.exp a < e.σ * x} := by ext x; exact e.mem_arm_top h
    rw [this]; exact isOpen_lt (by fun_prop) (by fun_prop)
  · have : e.arm a = {x | 0 < e.σ * (x - e.z)} ∩ {x | e.σ * (x - e.z) < Real.exp (-a)} := by
      ext x; exact e.mem_arm_zero h
    rw [this]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem ordConnected_arm (e : End) (a : ℝ) : (e.arm a).OrdConnected :=
  (isPreconnected_Ioi.image _ e.continuous_pt.continuousOn).ordConnected

theorem arm_mono (e : End) (h : v ≤ w) : e.arm w ⊆ e.arm v := image_mono (Ioi_subset_Ioi h)

end End

/-! ## The mass -/

theorem law_real (hf : Density f) (hS : MeasurableSet S) : (law f).real S = ∫ x in S, f x :=
  hf.real_eq hS

theorem isProb (hf : Density f) : IsProbabilityMeasure (law f) := hf.tail

theorem law_slice (hf : Density f) (e : End) (hS : MeasurableSet S) :
    (law f).real (e.pt '' S) = ∫ u in S, e.psi f u := by
  rw [law_real hf (e.measurableSet_slice hS), e.setIntegral_slice hS]

theorem integrableOn_psi (hf : Integrable f) (e : End) (hS : MeasurableSet S) :
    IntegrableOn (e.psi f) S := (e.integrableOn_slice hS).1 hf.integrableOn

theorem psi_nonneg (hf : Density f) (e : End) (u : ℝ) : 0 ≤ e.psi f u :=
  mul_nonneg (Real.exp_pos _).le (hf.nonneg _)

end TameBins.Sparse.Ends
