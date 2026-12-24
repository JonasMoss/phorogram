import Greedy.ExpectedMiss

/-!
# From individual site moments to the comparison hypotheses

The grid has G cells and G+1 sites, including its right endpoint. No
independence across sites, or between the sites and the chain, is used.
-/

open MeasureTheory GreedyRounding GreedyLimits
noncomputable section
namespace GreedyRisk

/-- The two moment hypotheses and a measurable miss event at a single site. -/
structure SiteMoments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Params) (s : Ω → Site) (K M : ℝ) : Prop where
  nearInt : Integrable (fun x => nearErr p (s x)) μ
  envInt : Integrable (fun x => envelope p (s x)) μ
  farMeas : MeasurableSet {x | 2*p.r < (s x).e}
  localMean : (∫ x, nearErr p (s x) ∂μ) ≤ K * p.r
  second : (∫ x, envelope p (s x) ∂μ) ≤ M

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem total_grid (n G : ℕ) (a : Ω → ℕ → Site) (right : Ω → Site)
    (v : Site → ℝ) (x : Ω) :
    total n ((List.range G).map (a x) ++ [right x]) v =
      ((∑ i ∈ Finset.range G, v (a x i)) + v (right x)) / scale n := by
  have eq : ((List.range G).map (v ∘ a x)).sum = ∑ i ∈ Finset.range G, v (a x i) := by
    induction G with
    | zero => simp
    | succ G ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  simp only [total, List.map_append, List.sum_append, List.map_map, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, eq, add_zero]

private theorem grid_integrable {n G : ℕ} (a : Ω → ℕ → Site) (right : Ω → Site)
    (v : Site → ℝ) (ha : ∀ i < G, Integrable (fun x => v (a x i)) μ)
    (hr : Integrable (fun x => v (right x)) μ) :
    Integrable (fun x => total n ((List.range G).map (a x) ++ [right x]) v) μ := by
  simp_rw [total_grid]
  have hs := integrable_finsetSum (Finset.range G) (f := fun i x => v (a x i))
    (fun i hi => ha i (Finset.mem_range.mp hi))
  exact (hs.add hr).div_const _

private theorem grid_mean {n G : ℕ} (hn : 0 < n) (a : Ω → ℕ → Site) (right : Ω → Site)
    (v : Site → ℝ) {B C : ℝ} (hcount : (G : ℝ) + 1 ≤ B * scale n) (hc : 0 ≤ C)
    (ha : ∀ i < G, Integrable (fun x => v (a x i)) μ)
    (hr : Integrable (fun x => v (right x)) μ)
    (ha' : ∀ i < G, (∫ x, v (a x i) ∂μ) ≤ C)
    (hr' : (∫ x, v (right x) ∂μ) ≤ C) :
    (∫ x, total n ((List.range G).map (a x) ++ [right x]) v ∂μ) ≤ B*C := by
  simp_rw [total_grid]
  have hi : ∀ i ∈ Finset.range G, Integrable (fun x => v (a x i)) μ :=
    fun i hi => ha i (Finset.mem_range.mp hi)
  have hs := integrable_finsetSum (Finset.range G) hi
  rw [integral_div, integral_add hs hr, integral_finsetSum _ hi, div_le_iff₀ (scale_pos hn)]
  calc
    _ ≤ (∑ _i ∈ Finset.range G, C) + C :=
      add_le_add (Finset.sum_le_sum fun i h => ha' i (Finset.mem_range.mp h)) hr'
    _ = ((G : ℝ) + 1)*C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ B*scale n*C := mul_le_mul_of_nonneg_right hcount hc
    _ = _ := by ring

/-- A retained endpoint with the original noise value costs nothing. -/
theorem SiteMoments.fixed (p : Params) (s : Ω → Site) {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (he : ∀ x, (s x).e = 0) (hz : ∀ x, (s x).err = 0) :
    SiteMoments μ p s K M := by
  have h : ¬ 2*p.r < 0 := by linarith only [p.hr]
  have hn (x) : nearErr p (s x) = 0 := by simp [nearErr, he x, hz x]
  have hv (x) : envelope p (s x) = 0 := by simp [envelope, charge, bad, he x, hz x, h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp_rw [hn]; exact integrable_zero _ _ _
  · simp_rw [hv]; exact integrable_zero _ _ _
  · simp [he,h]
  · simpa only [hn, integral_zero] using mul_nonneg hK p.hr.le
  · simpa only [hv, integral_zero] using hM

/-- On a displacement of at most 2r the error is bounded by a local
oscillation. Only a second moment on the deterministic window is needed. -/
theorem near_mean_of_window (p : Params) (s : Ω → Site) (W : Ω → ℝ) {K : ℝ}
    (hi : Integrable (fun x => W x ^ 2) μ)
    (hbound : ∀ᵐ x ∂μ, (s x).e ≤ 2*p.r → |(s x).err| ≤ W x)
    (hm : (∫ x, W x ^ 2 ∂μ) ≤ K*p.r) : (∫ x, nearErr p (s x) ∂μ) ≤ K*p.r := by
  refine (integral_mono_of_nonneg ?_ hi ?_).trans hm
  · filter_upwards with x
    change 0 ≤ nearErr p (s x)
    unfold nearErr
    split <;> positivity
  · filter_upwards [hbound] with x hx
    change nearErr p (s x) ≤ W x ^ 2
    unfold nearErr
    split
    · exact sq_nonneg _
    · rename_i h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx (le_of_not_gt h)) 2

variable [IsProbabilityMeasure μ]

theorem SiteMoments.farInt {p : Params} {s : Ω → Site} {K M : ℝ}
    (h : SiteMoments μ p s K M) : Integrable (fun x => far p (s x)) μ := by
  have hfun : (fun x => far p (s x)) =
      {x | 2*p.r < (s x).e}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp [Set.indicator, far]
  rw [hfun]
  exact (integrable_const (1 : ℝ)).indicator h.farMeas

/-- Normalize the sum of individual expectations by the rescaled length.
The length bound includes both support endpoints. -/
theorem moments_of_sites {n G : ℕ} (hn : 0 < n) (p : Params) (a : Ω → ℕ → Site)
    (right : Ω → Site) {B K M : ℝ} (hcount : (G : ℝ) + 1 ≤ B * scale n)
    (hsite : ∀ i < G, SiteMoments μ p (fun x => a x i) K M)
    (hend : SiteMoments μ p right K M) :
    Moments μ n p (fun x => (List.range G).map (a x) ++ [right x]) (B*K) (B*M) := by
  have hk : 0 ≤ K*p.r := le_trans (integral_nonneg (fun _ => by
    unfold nearErr; split <;> positivity)) hend.localMean
  have hm : 0 ≤ M := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hend.second
  refine ⟨grid_integrable a right (nearErr p) (fun i hi => (hsite i hi).nearInt) hend.nearInt,
    grid_integrable a right (envelope p) (fun i hi => (hsite i hi).envInt) hend.envInt,
    grid_integrable a right (far p) (fun i hi => (hsite i hi).farInt) hend.farInt, ?_, ?_⟩
  · rw [mul_assoc B K p.r]
    exact grid_mean hn a right (nearErr p) hcount hk (fun i hi => (hsite i hi).nearInt)
      hend.nearInt (fun i hi => (hsite i hi).localMean) hend.localMean
  · exact grid_mean hn a right (envelope p) hcount hm (fun i hi => (hsite i hi).envInt)
      hend.envInt (fun i hi => (hsite i hi).second) hend.second

/-- Explicit bound in terms of a sixth moment of displacement and fourth
moments of the local oscillation and the change of assigned noise. -/
def primitiveCap (p : Params) (E O W : ℝ) : ℝ :=
  3*(p.c*(2+2/p.η)^3)^2*E + 3*(1/p.r)^2*O + 3*(coeff p)^2*W

theorem envelope_le_primitive (p : Params) (s : Site) :
    envelope p s ≤ primitiveCap p (s.e^6) (s.osc^4) (s.err^4) := by
  have hbad : bad p s ≤ p.c*(radius p s)^3 + s.osc^2/p.r := by
    have hc := p.hc
    have he := p.hη
    have hr := p.hr
    unfold bad
    split
    · exact le_rfl
    · unfold radius Site.e
      positivity
  have hs (x y z : ℝ) :
      (x+(y+z))^2 ≤ 3*y^2 + 3*z^2 + 3*x^2 := by
    linarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  calc
    _ ≤ (coeff p*s.err^2 + (p.c*(radius p s)^3 + s.osc^2/p.r))^2 :=
      pow_le_pow_left₀ (charge_nonneg p s) (add_le_add le_rfl hbad) 2
    _ ≤ _ := (hs _ _ _).trans_eq (by unfold primitiveCap radius; ring)

/-- An alternative to estimating the squared charge directly. Measurability
of the three components suffices for the two piecewise functions. -/
theorem SiteMoments.of_primitive (p : Params) (s : Ω → Site) {K E O W : ℝ}
    (he : Measurable (fun x => (s x).e))
    (ho : Measurable (fun x => (s x).osc))
    (hw : Measurable (fun x => (s x).err))
    (ie : Integrable (fun x => (s x).e^6) μ)
    (io : Integrable (fun x => (s x).osc^4) μ)
    (iw : Integrable (fun x => (s x).err^4) μ)
    (me : (∫ x, (s x).e^6 ∂μ) ≤ E)
    (mo : (∫ x, (s x).osc^4 ∂μ) ≤ O)
    (mw : (∫ x, (s x).err^4 ∂μ) ≤ W)
    (hloc : (∫ x, nearErr p (s x) ∂μ) ≤ K*p.r) :
    SiteMoments μ p s K (primitiveCap p E O W) := by
  have hfar : MeasurableSet {x | 2*p.r < (s x).e} :=
    measurableSet_lt measurable_const he
  have mn : Measurable (fun x => nearErr p (s x)) :=
    Measurable.ite hfar measurable_const (hw.pow_const 2)
  have hnear : Integrable (fun x => nearErr p (s x)) μ := by
    apply ((integrable_const (1 : ℝ)).add iw).mono' mn.aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs, Pi.add_apply, nearErr]
    split
    · rw [abs_zero]; positivity
    · rw [abs_of_nonneg (sq_nonneg _)]
      linarith only [sq_nonneg ((s x).err^2 - 1), sq_nonneg ((s x).err^2)]
  have mrad : Measurable (fun x => radius p (s x)) := measurable_const.mul he
  have mb : Measurable (fun x => bad p (s x)) :=
    Measurable.ite hfar ((measurable_const.mul (mrad.pow_const 3)).add
      ((ho.pow_const 2).div_const p.r)) measurable_const
  have menv : Measurable (fun x => envelope p (s x)) :=
    ((measurable_const.mul (hw.pow_const 2)).add mb).pow_const 2
  have a := ie.const_mul (3*(p.c*(2+2/p.η)^3)^2)
  have b := io.const_mul (3*(1/p.r)^2)
  have c := iw.const_mul (3*(coeff p)^2)
  have hcap : Integrable (fun x => primitiveCap p ((s x).e^6) ((s x).osc^4)
      ((s x).err^4)) μ := (a.add b).add c
  have henv : Integrable (fun x => envelope p (s x)) μ := by
    apply hcap.mono' menv.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ envelope p (s x) from sq_nonneg _)]
    exact envelope_le_primitive p (s x)
  refine ⟨hnear,henv,hfar,hloc,?_⟩
  apply (integral_mono henv hcap (fun x => envelope_le_primitive p (s x))).trans
  unfold primitiveCap
  have ab : Integrable (fun x => 3*(p.c*(2+2/p.η)^3)^2*(s x).e^6 +
      3*(1/p.r)^2*(s x).osc^4) μ := a.add b
  rw [integral_add ab c, integral_add a b, integral_const_mul, integral_const_mul,
    integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left me (by positivity))
    (mul_le_mul_of_nonneg_left mo (by positivity))) (mul_le_mul_of_nonneg_left mw (by positivity))

#print axioms moments_of_sites
#print axioms SiteMoments.of_primitive
#print axioms SiteMoments.fixed

end GreedyRisk
