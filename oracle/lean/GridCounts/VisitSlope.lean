module
public import GridCounts.VisitScale
public import GridCounts.ConeDensityGuard
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Uniform slope and mass bounds on window cells

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The slope
bound depends only on the density and applies to every admissible
comparison function. Cells of physical length at most one window unit
eventually have probability at most one half.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Filter

theorem visit_slope_bound {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (δ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {A B σ : ℝ}, 0 ≤ A → A < B → B ≤ 1 → δ ≤ |σ| →
      PhysicalSlope A B σ f → ∀ q, PhysicalSlope A B σ q →
      ∀ u v, A ≤ u → u < v → v ≤ B → BoundedSlope u v D q := by
  obtain ⟨Δ,_,hΔ⟩ := physical_slope_bound hf δ
  refine ⟨2*|Δ|,by positivity,?_⟩
  intro A B σ ha hab hb _ hs q hq u v hu _ hv
  have hi := Ioo_subset_Ioo hu hv
  refine ⟨by positivity,hq.cont.mono (Icc_subset_Icc hu hv),hq.diff.mono hi,?_⟩
  intro x hx
  linarith only [hΔ ha hab hb hs,le_abs_self Δ,abs_nonneg σ,
    hq.close x (hi hx),abs_sub_abs_le_abs_sub (deriv q x) σ]

theorem SampleRegime.visit_mass {T G : ℕ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (h : SampleRegime T G) (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    ∀ᶠ n in atTop, ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → T n*(u-l) ≤ 1 →
      (densLaw f).real (Ioc l u) ≤ 1/2 := by
  have hM : 0 ≤ M :=
    (hl 0 (left_mem_Icc.mpr zero_le_one)).trans (hu 0 (left_mem_Icc.mpr zero_le_one))
  filter_upwards [h.root,h.visit_thresholds zero_lt_one zero_lt_one M 1] with n ht htop
  intro l u h0 hlu h1 hw
  refine (densLaw_upper hf hl hu h0 hlu h1).trans (le_trans ?_ htop.1)
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀' ht).mpr hw) hM).trans_eq (by ring)

end OracleCount.GridCone
