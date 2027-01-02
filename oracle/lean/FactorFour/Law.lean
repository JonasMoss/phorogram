module
public import FactorFour.Limit
public import HaarRisk.CountComparison
public import HaarRisk.WhiteLocalization
import Mathlib.Tactic

/-! The Gaussian part of the coupled experiment has, on the window, the law of independent
Brownian motions at any scale. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear HaarRisk Information
variable {k n : ℕ} {w η a m : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- A cut together with a rational displacement of it. -/
def Spot (s : Fin (k+1) → ℝ) (η : ℝ) :=
  {a : Fin (k+1) × ℚ // |(a.2:ℝ)| ≤ η ∧ s a.1 + a.2 ∈ Icc (0:ℝ) 1}

def sampleField (s : Fin (k+1) → ℝ) (η m : ℝ) (y : ℝ → ℝ) (a : Spot s η) : ℝ :=
  m * (y (s a.val.1 + a.val.2) - y (s a.val.1))

def pathField (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (η m σ : ℝ) (p : Paths k) (a : Spot s η) : ℝ :=
  σ * B (p a.val.1) (m/σ^2 * (F f (s a.val.1 + a.val.2) - F f (s a.val.1)))

theorem sampleField_meas (m : ℝ) : Measurable (sampleField s η m) :=
  Measurable.of_eval fun a => by unfold sampleField; fun_prop

theorem pathField_meas (m σ : ℝ) : Measurable (pathField f s η m σ) :=
  Measurable.of_eval fun a => ((B_meas _).comp (measurable_pi_apply a.val.1)).const_mul σ

theorem F_mono (hf : Density f) : Monotone (F f) := fun a b hab => by
  have := prim_sub hf.h1.dens.cont a b
  have h2 : 0 ≤ ∫ t in a..b, ext f t :=
    intervalIntegral.integral_nonneg hab fun u _ => hf.h1.dens.nonneg u
  unfold F; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℝ → Ω → ℝ} {A : ℝ → ℝ} {σ : ℝ}

theorem field_law (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    (h : GaussianClock μ Y A) (hm : 0 < m) (hσ : 0 < σ)
    (hA : ∀ t ∈ Icc (0:ℝ) 1, A t = F f t / m) :
    μ.map (fun ω => sampleField s η m (fun t => Y t ω)) =
      (paths k).map (pathField f s η m σ) := by
  refine sameGP ((sampleField_meas m).comp (Measurable.of_eval h.measurable))
    (pathField_meas m σ) ?_ ?_ ?_ ?_
  · apply h.gaussian.of_isGaussianProcess
    intro a
    exact ⟨{s a.val.1 + a.val.2,s a.val.1},
      { toFun y := m * (y ⟨s a.val.1 + a.val.2,by simp⟩ - y ⟨s a.val.1,by simp⟩)
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, by simp [sampleField]⟩
  · apply paths_gaussian.of_isGaussianProcess
    intro a
    let v := (a.val.1,m/σ^2 * (F f (s a.val.1 + a.val.2) - F f (s a.val.1)))
    exact ⟨{v},
      { toFun y := σ * y ⟨v,by simp⟩
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, by simp [pathField,v]⟩
  · intro a
    unfold sampleField pathField
    rw [integral_const_mul,integral_const_mul,paths_mean]
    change m * (∫ ω, (Y (s a.val.1 + a.val.2) - Y (s a.val.1)) ω ∂μ) = _
    rw [h.increment_mean,mul_zero,mul_zero]
  intro a b
  obtain ⟨⟨i,q⟩,hq,hx⟩ := a
  obtain ⟨⟨j,r⟩,hr,hy⟩ := b
  have hu := mem01 hw.le hs i
  have hv := mem01 hw.le hs j
  dsimp only at hq hx hr hy
  have hA' (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      A (min u v) = min (F f u) (F f v)/m := by
    rw [hA _ (by rcases min_choice u v with e | e <;> rw [e] <;> assumption),(F_mono hf).map_min]
  unfold sampleField pathField
  dsimp only
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_const_mul_left,covariance_const_mul_right,paths_cov]
  change m * (m * cov[Y (s i + q) - Y (s i),Y (s j + r) - Y (s j);μ]) = _
  rw [h.increment_cov,hA' _ _ hx hy,hA' _ _ hx hv,hA' _ _ hu hy,hA' _ _ hu hv]
  have hq' := abs_le.mp hq
  have hr' := abs_le.mp hr
  rcases lt_trichotomy i j with hij | hij | hij
  · have hap := hη.apart i j hij
    have e1 := F_mono hf (show s i + q ≤ s j + r by linarith)
    have e2 := F_mono hf (show s i + q ≤ s j by linarith [hη.pos])
    have e3 := F_mono hf (show s i ≤ s j + r by linarith [hη.pos])
    have e4 := F_mono hf (show s i ≤ s j by linarith [hη.pos])
    rw [ite_eq_right hij.ne,min_eq_left e1,min_eq_left e2,min_eq_left e3,min_eq_left e4]
    ring
  · subst hij
    rw [ite_eq_left rfl,min_self]
    have hm' : Monotone (fun u : ℝ => m/σ^2 * (u - F f (s i))) :=
      fun u v huv => mul_le_mul_of_nonneg_left (sub_le_sub_right huv _) (by positivity)
    have e (u v : ℝ) : min (m/σ^2 * (u - F f (s i))) (m/σ^2 * (v - F f (s i))) =
        m/σ^2 * (min u v - F f (s i)) := (hm'.map_min).symm
    have e0 : (0:ℝ) = m/σ^2 * (F f (s i) - F f (s i)) := by simp
    rw [e]
    nth_rewrite 1 [e0]
    rw [e]
    nth_rewrite 1 [e0]
    rw [e]
    field_simp
    ring
  · have hap := hη.apart j i hij
    have e1 := F_mono hf (show s j + r ≤ s i + q by linarith)
    have e2 := F_mono hf (show s j ≤ s i + q by linarith [hη.pos])
    have e3 := F_mono hf (show s j + r ≤ s i by linarith [hη.pos])
    have e4 := F_mono hf (show s j ≤ s i by linarith [hη.pos])
    rw [ite_eq_right hij.ne',min_eq_right e1,min_eq_right e2,min_eq_right e3,min_eq_right e4]
    ring

end OracleCount.FactorFour
