module
public import Penalised.FastScanPassage
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! On any fixed finite mesh, the candidate minimum density integrates
back to the unconditioned product of Gaussian increment densities. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMesh
open MeasureTheory Filter Topology Real Set ScanPassage

theorem killed_nonneg {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ killed t a b := by
  unfold killed phi
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity))) (by positivity))

theorem shift_limit {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    Tendsto (fun u => killed t (a+u) (b+u)) atTop (𝓝 (phi t (b-a))) := by
  have ha := tendsto_atTop_add_const_left atTop a (tendsto_id (α := ℝ))
  have hb := tendsto_atTop_add_const_left atTop b (tendsto_id (α := ℝ))
  have hp := hb.atTop_add_atTop ha
  have hq := (hp.atTop_mul_atTop₀ hp).atTop_div_const (show 0 < 2*t by positivity)
  have h₁ : Tendsto (fun u => phi t (b+u+(a+u))) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hq)).const_mul (√(2*π)*√t)⁻¹
    simpa only [phi,Function.comp_def,id_eq,mul_zero,neg_div,pow_two] using h
  simpa only [killed,add_sub_add_right_eq_sub,sub_zero] using h₁.const_sub (phi t (b-a))

structure Edge where
  t : ℝ
  a : ℝ
  b : ℝ
  length : 0 < t
  left : 0 ≤ a
  right : 0 ≤ b

def survive (e : Edge) (u : ℝ) := killed e.t (e.a+u) (e.b+u)
def insert (e : Edge) (u s : ℝ) := 2 * first s (e.a+u) * first (e.t-s) (e.b+u)

theorem survive_deriv (e : Edge) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (survive e) (∫ s in (0:ℝ)..e.t, insert e u s) u := by
  have h := (barrier_convolution e.length (show -u < e.a by linarith [e.left])
    (show -u < e.b by linarith [e.right])).comp u (hasDerivAt_id' u).neg
  simp only [Function.comp_def,sub_neg_eq_add] at h
  unfold survive insert
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  convert h using 1
  ring

theorem insert_nonneg (e : Edge) {u : ℝ} (hu : 0 < u) :
    0 ≤ ∫ s in (0:ℝ)..e.t, insert e u s := by
  refine intervalIntegral.integral_nonneg e.length.le fun s hs => ?_
  have ha := add_pos_of_nonneg_of_pos e.left hu
  have hb := add_pos_of_nonneg_of_pos e.right hu
  have hp := hs.1
  have hq := sub_nonneg.mpr hs.2
  unfold insert first phi
  positivity

variable {ι : Type*} [DecidableEq ι] (F : Finset ι) (e : ι → Edge)

/-- The i-th summand places the minimum in edge i, u below the chosen
baseline, s time units after the beginning of that edge. -/
def mixture (u : ℝ) :=
  ∑ i ∈ F, (∏ j ∈ F.erase i, survive (e j) u) *
    ∫ s in (0:ℝ)..(e i).t, insert (e i) u s

theorem mesh_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => ∏ i ∈ F, survive (e i) y) (mixture F e u) u :=
  HasDerivAt.fun_finsetProd (f := fun i => survive (e i)) (fun i _ => survive_deriv (e i) hu)

theorem mixture_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ mixture F e u := by
  refine Finset.sum_nonneg fun i hi => mul_nonneg (Finset.prod_nonneg fun j _ => ?_)
    (insert_nonneg _ hu)
  exact killed_nonneg (e j).length (add_nonneg (e j).left hu.le)
    (add_nonneg (e j).right hu.le)

omit [DecidableEq ι] in
theorem mesh_limit : Tendsto (fun y => ∏ i ∈ F, survive (e i) y) atTop
    (𝓝 (∏ i ∈ F, phi (e i).t ((e i).b-(e i).a))) :=
  tendsto_finsetProd _ fun i _ => shift_limit (e i).length _ _

omit [DecidableEq ι] in
theorem mesh_cont : Continuous (fun y => ∏ i ∈ F, survive (e i) y) := by
  unfold survive killed phi
  fun_prop

theorem mixture_integrable : IntegrableOn (mixture F e) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (mesh_cont F e).continuousWithinAt
    (fun _ hu => mesh_deriv F e hu) (fun _ hu => mixture_nonneg F e hu) (mesh_limit F e)

theorem mixture_mass (h : ∃ i ∈ F, (e i).a = 0 ∨ (e i).b = 0) :
    (∫ u in Ioi 0, mixture F e u) = ∏ i ∈ F, phi (e i).t ((e i).b-(e i).a) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (mesh_cont F e).continuousWithinAt
    (fun _ hu => mesh_deriv F e hu) (fun _ hu => mixture_nonneg F e hu) (mesh_limit F e)]
  obtain ⟨i,hi,h⟩ := h
  have he : survive (e i) 0 = 0 := by
    rcases h with ha|hb
    · simp [survive,killed,ha]
    simp [survive,killed,hb,phi]
  rw [Finset.prod_eq_zero (f := fun j => survive (e j) 0) hi he,sub_zero]

end OracleCount.Penalised.Extreme.Fast.ScanMesh
