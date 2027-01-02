import StringBins.LocalCount
import Mathlib.Tactic

/-! # No line touches the path at three points, and a robust form of the rate

Let (a,b) be the bin of 0 in the local model. A change of scale by the factors 1-s and 1+s shows that
the line through a and b touches the path w(t) - t² at no other point right of 0 (`third_free`). So a
vertex in (-r,r) is the only highest point of the path minus some line, against all points
outside (-r,r). This is the event `Peaked`, and it has the rate of `vertex_rate` (`peaked_rate`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString
open OracleCount.Penalised.Local (Path)

variable {w : Path} {a b c q r s x z η : ℝ}

/-- `scale_le` for any two points of one line. -/
theorem scale_pair (hq : 0 < q) (h1 : StringShare.Tame w) (h2 : ¬ Touch w 0)
    (h3 : StringShare.Tame (stretch (q^2) w)) (hb : 0 < b)
    (hb' : IsTop w (StringShare.slope w 0) b) :
    hull w 0 ≤ q*hull (stretch (q^2) w) 0 + (1/q^3 - 1)*(-lft w 0*b) := by
  obtain ⟨c, hc⟩ := exists_line h3 0
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
  have key (u : ℝ) : V w u ≤ q*hull (stretch (q^2) w) 0 + c/q*u + (1/q^3-1)*u^2 := by
    have h4 := hc (u/q^2)
    have h5 : V (stretch (q^2) w) (u/q^2) = (√(q^2))⁻¹ * w (q^2*(u/q^2)) - (u/q^2)^2 := rfl
    rw [h5, Real.sqrt_sq hq.le, mul_div_cancel₀ _ (by positivity), sub_zero] at h4
    have h6 := mul_le_mul_of_nonneg_left h4 hq.le
    have e1 : q*(q⁻¹*w u - (u/q^2)^2) = w u - 1/q^3*u^2 := by field_simp
    have e2 : q*(hull (stretch (q^2) w) 0 + c*(u/q^2)) = q*hull (stretch (q^2) w) 0 + c/q*u := by
      field_simp
    rw [e1, e2] at h6
    unfold V; linarith
  have ka := key (lft w 0)
  have kb := key b
  have hd : 0 < b - lft w 0 := by linarith
  have e : (b - lft w 0)*hull w 0 = b*V w (lft w 0) + (-lft w 0)*V w b := by
    have h5 := a3 b
    have h6 := hb' (lft w 0)
    have h7 : V w b = V w (lft w 0) + StringShare.slope w 0*(b - lft w 0) := by linarith
    rw [h7]; unfold hull; ring
  refine le_of_mul_le_mul_left ?_ hd
  rw [e]
  have h8 := mul_le_mul_of_nonneg_left ka hb.le
  have h9 := mul_le_mul_of_nonneg_left kb (neg_nonneg.2 a1.le)
  linarith

theorem hull_scale (hq : 0 < q) : Integrable (fun w => hull (stretch (q^2) w) 0) motion ∧
    ∫ w, hull (stretch (q^2) w) 0 ∂motion = ∫ w, hull w 0 ∂motion := by
  have hs := stretch_law (show 0 < q^2 by positivity)
  refine ⟨hs.integrable_comp_of_integrable height_int, ?_⟩
  have h3 : AEStronglyMeasurable (hull · 0) (motion.map (stretch (q^2))) :=
    hs.map_eq.symm ▸ hull_meas.aestronglyMeasurable
  rw [← integral_map (stretch_meas _).aemeasurable h3, hs.map_eq]

/-- **No third point.** The line of the bin of 0 touches the path at no other point right of 0. -/
theorem third_free : ∀ᵐ w ∂motion, ∀ b, 0 < b → IsTop w (StringShare.slope w 0) b → b = rgt w 0 := by
  let p (w : Path) : ℝ := -lft w 0*rgt w 0
  have hp : Integrable p motion := ab_int.2.2.2
  let k₁ (s : ℝ) : ℝ := 1 - 1/(1+s)^3
  let k₂ (s : ℝ) : ℝ := 1/(1-s)^3 - 1
  let Y (s : ℝ) (w : Path) : ℝ := (1+s)*hull (stretch ((1+s)^2) w) 0 +
    (1-s)*hull (stretch ((1-s)^2) w) 0 - 2*hull w 0 + (k₂ s - k₁ s)*p w
  have hY {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : Integrable (Y s) motion ∧
      ∫ w, Y s w ∂motion = (k₂ s - k₁ s)*∫ w, p w ∂motion ∧ ∀ᵐ w ∂motion,
        ∀ b, 0 < b → IsTop w (StringShare.slope w 0) b → k₁ s*(-lft w 0*b - p w) ≤ Y s w := by
    have q1 : 0 < 1+s := by linarith
    have q2 : 0 < 1-s := by linarith
    obtain ⟨i1, e1⟩ := hull_scale q1
    obtain ⟨i2, e2⟩ := hull_scale q2
    have j1 := i1.const_mul (1+s)
    have j2 := i2.const_mul (1-s)
    have j3 : Integrable (fun w => (1+s)*hull (stretch ((1+s)^2) w) 0 +
      (1-s)*hull (stretch ((1-s)^2) w) 0) motion := j1.add j2
    have j4 : Integrable (fun w => (1+s)*hull (stretch ((1+s)^2) w) 0 +
      (1-s)*hull (stretch ((1-s)^2) w) 0 - 2*hull w 0) motion := j3.sub (height_int.const_mul 2)
    refine ⟨j4.add (hp.const_mul _), ?_, ?_⟩
    · simp only [Y]
      rw [integral_add j4 (hp.const_mul _), integral_sub j3 (height_int.const_mul 2),
        integral_add j1 j2]
      simp only [integral_const_mul]
      rw [e1, e2]; ring
    · filter_upwards [motion_tame, zero_free,
        (stretch_law (show 0 < (1+s)^2 by positivity)).quasiMeasurePreserving.ae motion_tame,
        (stretch_law (show 0 < (1-s)^2 by positivity)).quasiMeasurePreserving.ae motion_tame]
        with w h1 h2 h3 h4 b hb hb'
      have g1 := scale_pair q1 h1 h2 h3 hb hb'
      obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
      have g2 := scale_pair q2 h1 h2 h4 a2 a4
      simp only [Y, k₁, k₂, p]
      linarith
  have hk {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < k₁ s := by
    have : 1/(1+s)^3 < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by linarith) (by norm_num)
    simp only [k₁]; linarith
  have hr {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : (k₂ s - k₁ s)/k₁ s =
      (1+s)^3*(3-3*s+s^2)/((1-s)^3*(3+3*s+s^2)) - 1 := by
    have q2 : 0 < 1-s := by linarith
    have := (hk h0 h1).ne'
    have e1 : k₁ s = s*(3+3*s+s^2)/(1+s)^3 := by simp only [k₁]; field_simp; ring
    have e2 : k₂ s = s*(3-3*s+s^2)/(1-s)^3 := by simp only [k₂]; field_simp; ring
    rw [sub_div, div_self this, e1, e2]; field_simp
  have hlim : Tendsto (fun s : ℝ => (1+s)^3*(3-3*s+s^2)/((1-s)^3*(3+3*s+s^2)) - 1) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => (1+s)^3*(3-3*s+s^2) := by fun_prop
    have h2 : Continuous fun s : ℝ => (1-s)^3*(3+3*s+s^2) := by fun_prop
    have : ContinuousAt (fun s : ℝ => (1+s)^3*(3-3*s+s^2)/((1-s)^3*(3+3*s+s^2)) - 1) 0 :=
      (h1.continuousAt.div h2.continuousAt (by norm_num)).sub continuousAt_const
    convert this.tendsto using 2; norm_num
  have h0 : ∀ m : ℕ, ∀ᵐ w ∂motion, ∀ b, 0 < b → IsTop w (StringShare.slope w 0) b →
      -lft w 0*b - p w < 1/((m:ℝ)+1) := by
    intro m
    have hm : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal ((((1+s)^3*(3-3*s+s^2)/((1-s)^3*(3+3*s+s^2)) - 1)*
        ∫ w, p w ∂motion)/(1/((m:ℝ)+1)))) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp ((hlim.mul_const (∫ w, p w ∂motion)).div_const
        (1/((m:ℝ)+1)))
      simp only [zero_mul, zero_div, ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    obtain ⟨y1, y2, y3⟩ := hY hs.1 hs.2
    have hk1 := hk hs.1 hs.2
    have hn : ∀ᵐ w ∂motion, 0 ≤ Y s w := by
      filter_upwards [y3, motion_tame, zero_free] with w h1 h2 h3
      obtain ⟨a1, a2, a3, a4, -⟩ := line_above h2 h3
      have := h1 _ a2 a4
      simpa [p] using this
    have hsub : motion {w | ¬ ∀ b, 0 < b → IsTop w (StringShare.slope w 0) b →
        -lft w 0*b - p w < 1/((m:ℝ)+1)} ≤ motion {w | k₁ s*(1/((m:ℝ)+1)) ≤ Y s w} := by
      refine measure_mono_ae ?_
      filter_upwards [y3] with w h2 h3
      change k₁ s*(1/((m:ℝ)+1)) ≤ Y s w
      have h3 : ¬ ∀ b, 0 < b → IsTop w (StringShare.slope w 0) b → -lft w 0*b - p w < 1/((m:ℝ)+1) := h3
      push Not at h3
      obtain ⟨b, hb, hb', h4⟩ := h3
      exact (mul_le_mul_of_nonneg_left h4 hk1.le).trans (h2 b hb hb')
    refine hsub.trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := mul_meas_ge_le_integral_of_nonneg hn y1 (k₁ s*(1/((m:ℝ)+1)))
    rw [y2] at h5
    rw [← hr hs.1 hs.2, le_div_iff₀ hm, div_mul_eq_mul_div, le_div_iff₀ hk1]
    linarith
  filter_upwards [motion_tame, zero_free, ae_all_iff.2 h0] with w h1 h2 h3 b hb hb'
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
  refine le_antisymm ?_ (rgt_le ⟨_, hb'⟩ hb.le)
  have h4 : -lft w 0*b - p w ≤ 0 := by
    refine le_of_forall_pos_lt_add fun e he => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    linarith [h3 m b hb hb']
  simp only [p] at h4
  nlinarith

theorem see_top (x c s : ℝ) : IsTop (see x w) c s ↔ IsTop w (c-2*x) (x+s) := by
  constructor
  · intro h u
    have := h (u-x)
    simp only [V_see, add_sub_cancel] at this
    linarith
  · intro h u
    have := h (x+u)
    simp only [V_see]
    linarith

/-- For some line, a point of (-r,r) is higher over it than all points outside (-r,r). -/
def Peaked (r : ℝ) (w : Path) : Prop :=
  ∃ c z, |z| < r ∧ ∀ y, r ≤ |y| → V w y - c*y < V w z - c*z

/-- A vertex in (-r,r) gives such a line. -/
theorem peaked_of (hw : StringShare.Tame w) (h0 : ¬ Touch w (-r)) (h1 : rgt w (-r) < r)
    (h2 : ∀ b, -r < b → IsTop w (StringShare.slope w (-r)) b → b = rgt w (-r)) : Peaked r w := by
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above hw h0
  set s := StringShare.slope w (-r)
  choose Z hZ using fun n : ℕ => top_exists hw (s - 1/((n:ℝ)+1))
  have hle (n : ℕ) (z : ℝ) (hz : IsTop w (s - 1/((n:ℝ)+1)) z) : rgt w (-r) ≤ z :=
    top_mono hz a4 (by have : 0 < 1/((n:ℝ)+1) := by positivity
                       linarith)
  have hC : Tendsto (fun n : ℕ => s - 1/((n:ℝ)+1)) atTop (𝓝 s) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub s
  by_contra hn
  have key (n : ℕ) : ∃ z, IsTop w (s - 1/((n:ℝ)+1)) z ∧ z ∈ Ici r := by
    by_cases hb : r ≤ Z n
    · exact ⟨Z n, hZ n, hb⟩
    have hz := hle n _ (hZ n)
    have : ¬ ∀ y, r ≤ |y| → V w y - (s - 1/((n:ℝ)+1))*y < V w (Z n) - (s - 1/((n:ℝ)+1))*Z n :=
      fun h => hn ⟨_, Z n, abs_lt.2 ⟨by linarith, not_le.1 hb⟩, h⟩
    push Not at this
    obtain ⟨y, hy, hy'⟩ := this
    have hy2 : IsTop w (s - 1/((n:ℝ)+1)) y := fun u => (hZ n u).trans hy'
    refine ⟨y, hy2, ?_⟩
    rcases le_abs.1 hy with h | h
    · exact h
    · have := hle n y hy2; linarith
  choose z hz hz' using key
  obtain ⟨b, hb, hb'⟩ := top_sub hw hz hC isClosed_Ici hz'
  have hb : r ≤ b := hb
  have := h2 b (by linarith) hb'
  linarith

/-- **The rate of the event `Peaked`** is at least that of the vertices. -/
theorem peaked_rate (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    (2*(4^(1/3:ℝ)*tautG) - η)*(2*r) ≤ motion.real {w | Peaked r w} := by
  have h1 : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 (2*0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : 0 < r := hr
      exact mem_Ioi.2 (by linarith)
  filter_upwards [h1.eventually (vertex_rate hη)] with r hr
  refine hr.trans ?_
  have hs : NullMeasurableSet {w | rgt w 0 < 2*r} motion :=
    nullMeasurableSet_lt rgt_meas aemeasurable_const
  have e : motion {w | rgt w 0 < 2*r} = motion (see (-r) ⁻¹' {w | rgt w 0 < 2*r}) :=
    ((see_law (-r)).measure_preimage hs).symm
  rw [measureReal_def, measureReal_def, e]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [motion_tame, free_at (-r), (see_law (-r)).quasiMeasurePreserving.ae third_free]
    with w h2 h3 h4 h5
  have h5 : rgt (see (-r) w) 0 < 2*r := h5
  rw [(see_bin h2 _).2] at h5
  refine peaked_of h2 h3 (by linarith) fun b hb hb' => ?_
  have := h4 (b+r) (by linarith) (by
    rw [see_slope h2 h3, see_top]
    convert hb' using 1 <;> ring)
  rw [(see_bin h2 _).2] at this
  linarith

end OracleCount.StringBins
