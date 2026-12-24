module
public import HaarRisk.Potential
public import HaarRisk.Tree
public import Information.Floor
import Mathlib.Tactic

/-! Local deterministic Haar energies, uniformly for off-centre critical cells. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
public section
namespace OracleCount.HaarRisk
open Information SharpRisk

variable {f : ℝ → ℝ} {x c b : ℝ} {N : ℕ → ℕ}

theorem scaled_bias (hf : Continuous f) (hd : HasDerivAt f c x) (hb : 0 < b)
    (hN : StrictMono N) {l r : ℕ → ℝ} {u : ℝ}
    (hl : ∀ k, |l k-x| ≤ b/widthScale (N k))
    (hr : ∀ k, |r k-x| ≤ b/widthScale (N k))
    (hw : ∀ k, l k < r k)
    (hu : Tendsto (fun k => widthScale (N k)*(r k-l k)) atTop (𝓝 u)) :
    Tendsto (fun k => (N k : ℝ) * bias f (l k) (r k)) atTop (𝓝 (c^2*u^3/12)) := by
  have hp := ((hu.pow 3).const_mul (c^2)).div_const 12
  refine (tendsto_iff_dist_tendsto_zero.mpr ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : Continuous (fun z : ℝ => 2*b*(2*|c| *(2*b)*(2*z*b)+(2*z*b)^2)) := by fun_prop
  obtain ⟨θ,hθ,h⟩ := (Eventually.and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin)
    (((hc.tendsto 0).eventually (gt_mem_nhds (show 2*b*(2*|c| *(2*b)*(2*0*b)+(2*0*b)^2) < ε/2 by
      simpa using half_pos hε))).filter_mono nhdsWithin_le_nhds)).exists
  change 2*b*(2*|c| *(2*b)*(2*θ*b)+(2*θ*b)^2) < ε/2 at h
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff.mp (hasDerivAt_iff_isLittleO.mp hd |>.def hθ)
  have ht := scale_top.comp hN.tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (tendsto_const_nhds.div_atTop ht : Tendsto (fun k => b/widthScale (N k)) atTop (𝓝 0)).eventually
      (gt_mem_nhds hρ), Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)] with k hm hρk hk
  let m := widthScale (N k)
  change 0 < m at hm
  have hl' := abs_le.mp (hl k)
  have hr' := abs_le.mp (hr k)
  have w := hw k
  have H : ∀ y ∈ Icc (l k) (r k), |f y - ((f x - c*x) + c*y)| ≤ θ*(b/m) := by
    intro y hy
    have hd' : |y-x| ≤ b/m := abs_le.mpr ⟨by linarith [hy.1,hl'.1], by linarith [hy.2,hr'.2]⟩
    have hy' := he (y := y) (hd'.trans_lt hρk)
    simp only [Real.norm_eq_abs, smul_eq_mul] at hy'
    rw [show f y - ((f x - c*x) + c*y) = f y - f x - (y-x)*c by ring]
    exact hy'.trans (mul_le_mul_of_nonneg_left hd' hθ.le)
  have wh : r k - l k ≤ 2*(b/m) := by linarith [hl'.1,hr'.2]
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le ?_ hk.le |>.trans_eq (add_halves ε))
  rw [Real.dist_eq]
  change |(N k : ℝ)*bias f (l k) (r k) - c^2*(m*(r k-l k))^3/12| < _
  rw [show (N k : ℝ) = m^3 from (scale_cube _).symm,
    show m^3*bias f (l k) (r k) - c^2*(m*(r k-l k))^3/12 =
    m^3*(bias f (l k) (r k) - c^2*(r k-l k)^3/12) by ring, abs_mul, abs_of_pos (pow_pos hm 3)]
  apply lt_of_le_of_lt _ h
  apply (mul_le_mul_of_nonneg_left (bias_near hf w H) (pow_pos hm 3).le).trans
  calc
    _ ≤ m^3 * (2*(b/m)*(2*|c| *(2*(b/m))*(2*(θ*(b/m)))+(2*(θ*(b/m)))^2)) := by
      have := sub_pos.mpr w
      gcongr
    _ = _ := by field_simp

theorem signal_limit (hf : Continuous f) (hd : HasDerivAt f c x) (hb : 0 < b)
    (hN : StrictMono N) {l t r : ℕ → ℝ} {u v : ℝ}
    (hl : ∀ k, |l k-x| ≤ b/widthScale (N k))
    (hr : ∀ k, |r k-x| ≤ b/widthScale (N k))
    (hw : ∀ k, l k < t k ∧ t k < r k)
    (hu : Tendsto (fun k => widthScale (N k)*(t k-l k)) atTop (𝓝 u))
    (hv : Tendsto (fun k => widthScale (N k)*(r k-t k)) atTop (𝓝 v)) :
    Tendsto (fun k => trueEnergy f (N k) (l k) (t k) (r k)) atTop
      (𝓝 (c^2*(u+v)*u*v/4)) := by
  have ht : ∀ k, |t k-x| ≤ b/widthScale (N k) := fun k => abs_le.mpr
    ⟨by linarith [(hw k).1,(abs_le.mp (hl k)).1],by linarith [(hw k).2,(abs_le.mp (hr k)).2]⟩
  have h := scaled_bias hf hd hb hN hl hr (fun k => (hw k).1.trans (hw k).2)
    (show Tendsto (fun k => widthScale (N k)*(r k-l k)) atTop (𝓝 (u+v)) from
      (hu.add hv).congr fun k => by ring)
  rw [show c^2*(u+v)*u*v/4 = c^2*(u+v)^3/12-c^2*u^3/12-c^2*v^3/12 by ring]
  exact ((h.sub (scaled_bias hf hd hb hN hl ht (fun k => (hw k).1) hu)).sub
    (scaled_bias hf hd hb hN ht hr (fun k => (hw k).2) hv)).congr fun k => by
      simp only [trueEnergy, mul_sub]

theorem gauss_limit {d : ℝ} (hd : 0 ≤ d) {w : ℕ → ℝ} {C M : ℝ}
    (hw : Tendsto w atTop (𝓝 C)) (h : ∀ k, w k ∈ Icc 0 M) :
    Tendsto (fun k => ∫ z, min (w k) (d*z^2) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ z, min C (d*z^2) ∂gaussianReal 0 1)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => by fun_prop)
    (integrable_const M) ?_ ?_
  · intro k
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_min (h k).1 (by positivity))]
    exact (min_le_left _ _).trans (h k).2
  · filter_upwards with z
    exact hw.min tendsto_const_nhds
end OracleCount.HaarRisk
