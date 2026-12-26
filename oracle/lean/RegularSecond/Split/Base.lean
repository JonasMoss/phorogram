module

public import RegularSecond.Split.Packet

/-! # Smooth densities flat near the three perturbation sites -/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues

def Flat (g : ℝ → ℝ) (ρ : ℝ) := ∀ c ∈ ({1,2,3} : Set ℝ), ∀ x ∈ Icc (c-ρ) (c+ρ),
  g x = g c ∧ 0 < g c

structure Base where
  g : ℝ → ℝ
  v : ℝ → ℝ
  smooth : Smooth g v
  supp : ∀ x ∉ Icc (0:ℝ) 4, g x = 0
  pos : ∀ x, 0 ≤ g x
  mass : (∫ x, g x) = 1
  flat : ∃ ρ > (0:ℝ), ρ ≤ 1/8 ∧ Flat g ρ

/-- The normalized smooth bump about 2 has a plateau containing all three sites. -/
theorem base : Nonempty Base := by
  let b : ContDiffBump (2:ℝ) := ⟨3/2,2,by norm_num,by norm_num⟩
  let g := b.normed volume
  have hg : ContDiff ℝ ∞ g := b.contDiff_normed
  have hd (x : ℝ) : HasDerivAt g (deriv g x) x :=
    (hg.differentiable (by simp) x).hasDerivAt
  have hz (x : ℝ) (hx : x ∉ Icc (0:ℝ) 4) : g x = 0 := by
    have : b x = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_eq]
      change 2 ≤ |x-2|
      by_contra! hc
      exact hx ⟨by linarith [(abs_lt.mp hc).1],by linarith [(abs_lt.mp hc).2]⟩
    rw [show g x = b x / ∫ y, b y from rfl,this,zero_div]
  have hz' := LineValues.deriv_zero hd hz
  have hk : HasCompactSupport (deriv g) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0:ℝ)) (b := 4)) fun x hx => by
      by_contra h
      exact hx (hz' x h)
  obtain ⟨L,hL⟩ := (contDiff_infty_iff_deriv.mp hg).2.lipschitzWith_of_hasCompactSupport hk
    (by simp)
  refine ⟨g,deriv g,⟨hd,⟨L,L.2,fun x y => ?_⟩,4,by norm_num,fun x hx => hz' x ?_⟩,
    hz,b.nonneg_normed,b.integral_normed,1/8,by norm_num,le_rfl,fun c hc x hx => ?_⟩
  · simpa [Real.dist_eq] using hL.dist_le_mul x y
  · exact fun h => hx.not_ge ((abs_of_nonneg h.1).trans_le h.2)
  · have ho (y : ℝ) (hy : y ∈ Icc (c-1/8) (c+1/8)) : b y = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -(3/2) ≤ y-2 ∧ y-2 ≤ 3/2
      rcases hc with rfl|rfl|rfl <;> constructor <;> linarith [hy.1,hy.2]
    simp only [g,b.normed_def,ho x hx,ho c (by constructor <;> linarith),true_and]
    exact div_pos one_pos b.integral_pos

theorem Base.energy (u : Base) : 0 < ∫ x, u.v x ^ 2 := by
  obtain ⟨R,_,hz⟩ := u.smooth.supp
  have hi := (memLp_of_supp u.smooth.cont' hz).integrable_sq
  refine (integral_nonneg fun x => sq_nonneg (u.v x)).lt_of_ne fun h => ?_
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h.symm
  have hc := (Continuous.ae_eq_iff_eq volume (u.smooth.cont'.pow 2) continuous_zero).mp ha
  have hv (x : ℝ) : u.v x = 0 := by simpa using congrFun hc x
  have h0 : u.g = 0 := funext fun x => (const_on u.smooth.deriv convex_univ
    (fun y _ => hv y) (mem_univ 5) (mem_univ x)).trans (u.supp 5 (by norm_num))
  have := u.mass
  simp [h0] at this

end OracleCount.RegularSecond.Split
