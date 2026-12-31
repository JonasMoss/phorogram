module
public import NearZero.Cells
public import WidthPower.Crude
import Mathlib.Tactic

/-! The density (m+1)x^m, and the loss of a height that is constant on half of [0,r). -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real

variable {n m : ℕ} {X : Fin n → ℝ} {B : Bins} {u r h : ℝ}

def powDens (m : ℕ) (x : ℝ) : ℝ := (m+1)*x^m

theorem powDens_h1 (m : ℕ) : H1Density (powDens m) := by
  have hc : ContDiff ℝ 1 (powDens m) := by unfold powDens; fun_prop
  refine ⟨?_,?_,fun x hx => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (hc.contDiffOn (s := uIcc 0 1)).exists_lipschitzOnWith one_ne_zero
      (convex_uIcc 0 1) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  · exact ((hc.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
  · unfold powDens; have := hx.1; positivity
  · unfold powDens
    rw [intervalIntegral.integral_const_mul,integral_pow]
    have : (m:ℝ)+1 ≠ 0 := by positivity
    simp [this]

theorem powDens_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : powDens m x ≤ powDens m y := by
  unfold powDens; gcongr

/-- The mass of a bin is at most its length times the largest value. -/
theorem pow_mass {l s b : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) (hs : s ≤ 1) (hb : s ≤ b) :
    prim (ext (powDens m)) s-prim (ext (powDens m)) l ≤ (s-l)*powDens m b := by
  have hc := (powDens_h1 m).dens.cont
  rw [prim_sub hc]
  have := intervalIntegral.integral_mono_on hls (hc.intervalIntegrable (μ := volume) l s)
    (intervalIntegrable_const (c := powDens m b)) fun x hx => by
      rw [ext_eq ⟨hl.trans hx.1,hx.2.trans hs⟩]
      exact powDens_mono (hl.trans hx.1) (hx.2.trans hb)
  simpa using this

theorem pow_gap (hm : m ≠ 0) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (r/4)^m ≤ powDens m (u+3*r/8)-powDens m (u+r/8) := by
  have h1 : (u+r/8)^m+(r/4)^m ≤ (u+3*r/8)^m := by
    have := pow_add_pow_le (show 0 ≤ u+r/8 by positivity) (show 0 ≤ r/4 by positivity) hm
    rwa [show u+r/8+r/4 = u+3*r/8 by ring] at this
  have h2 : 0 ≤ (r/4)^m := by positivity
  have h3 : (0:ℝ) ≤ m := by positivity
  unfold powDens
  nlinarith

/-- No constant fits the density well on an interval of length r/2. -/
theorem const_loss (hm : m ≠ 0) (hu : 0 ≤ u) (hr : 0 < r) (h : ℝ) :
    r/8*((r/4)^m/2)^2 ≤ ∫ x in u..u+r/2, (h-powDens m x)^2 := by
  have hc : Continuous fun x => (h-powDens m x)^2 := by unfold powDens; fun_prop
  have hg := pow_gap hm hu hr.le
  have h0 : 0 ≤ (r/4)^m := by positivity
  have key {a b : ℝ} (hua : u ≤ a) (hab : b = a+r/8) (hb : b ≤ u+r/2)
      (hx : ∀ x ∈ Icc a b, ((r/4)^m/2)^2 ≤ (h-powDens m x)^2) :
      r/8*((r/4)^m/2)^2 ≤ ∫ x in u..u+r/2, (h-powDens m x)^2 := by
    have hab' : a ≤ b := by linarith
    have h1 := intervalIntegral.integral_mono_on hab'
      (intervalIntegrable_const (μ := volume) (c := ((r/4)^m/2)^2)) (hc.intervalIntegrable a b) hx
    rw [intervalIntegral.integral_const,smul_eq_mul,hab,add_sub_cancel_left,← hab] at h1
    exact h1.trans (intervalIntegral.integral_mono_interval hua hab' hb
      (ae_of_all _ fun x => sq_nonneg _) (hc.intervalIntegrable _ _))
  rcases le_total h ((powDens m (u+3*r/8)+powDens m (u+r/8))/2) with h1|h1
  · refine key (a := u+3*r/8) (b := u+r/2) (by linarith) (by ring) le_rfl fun x hx => ?_
    have := powDens_mono (m := m) (by positivity) hx.1
    rw [← neg_sq (h-_)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine key (a := u) (b := u+r/8) le_rfl rfl (by linarith) fun x hx => ?_
    have := powDens_mono (m := m) (hu.trans hx.1) hx.2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem fit_loss (hm : m ≠ 0) (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) (hr : 0 < r) (hu : 0 ≤ u)
    (h1 : e.1 ≤ u) (h2 : u+r/2 ≤ e.2) : r/8*((r/4)^m/2)^2 ≤ histLoss (powDens m) X B := by
  have hf := powDens_h1 m
  have h3 := (hB.proper e he).2.2
  refine (const_loss hm hu hr (sampleHeight X e.1 e.2)).trans ?_
  rw [WidthPower.loss_Ico hf,intervalIntegral.integral_of_le (by linarith),← integral_Ico_eq_integral_Ioc]
  have hs : Ico u (u+r/2) ⊆ Ico (0:ℝ) 1 := Ico_subset_Ico hu (h2.trans h3)
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (WidthPower.loss_int hf hB X)
    (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun _ hx => hs hx))
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have hx' := hs hx
  beta_reduce
  rw [hB.histogram_eq X he ⟨h1.trans hx.1,hx.2.trans_le h2⟩,ext_eq ⟨hx'.1,hx'.2.le⟩]

end OracleCount.NearZero
