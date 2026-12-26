module
public import Penalised.FastRawWeight
import Mathlib.Tactic

/-! Integral approximation of a weighted long endpoint. The product
of the endpoint, integration point and normalised width ranges over
a compact set. The comparison is uniform over all eligible bins. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointCharge
open Real Set MeasureTheory

variable {p q a R ε : ℝ} {r v : ℝ → ℝ}

private theorem pointwise (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (ha : 0 < a) (hR : ∀ t ∈ Icc p q, r t ∈ Icc a R) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {u t y m : ℝ}, u ∈ Icc p q → t ∈ Icc p q → y ∈ Icc p q →
      m ∈ Icc 0 (R+1) → |u-y| < δ → |t-y| < δ → |m-r y| < δ →
      |v u - m*(v t/r t)| ≤ ε := by
  let J := Icc p q
  let K := J ×ˢ J ×ˢ Icc (0:ℝ) (R+1)
  let F := fun z : ℝ × ℝ × ℝ => v z.1 - z.2.2 * (v z.2.1 / r z.2.1)
  have hc : ContinuousOn (fun z => v z/r z) J :=
    hv.div hr (fun t ht => (ha.trans_le (hR t ht).1).ne')
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : ContinuousOn F K := by
    refine (hv.comp' (s := K) continuous_fst.continuousOn (fun _ h => h.1)).sub
      (continuous_snd.snd.continuousOn.mul ?_)
    exact hc.comp' (s := K) continuous_snd.fst.continuousOn (fun _ h => h.2.1)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨δ,hδ,?_⟩
  intro u t y m hu ht hy hm hu' ht' hm'
  have hy' := ha.trans_le (hR y hy).1
  have hyR : r y ∈ Icc 0 (R+1) :=
    ⟨hy'.le,(hR y hy).2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hz := hd (u,t,m) ⟨hu,ht,hm⟩ (y,y,r y) ⟨hy,hy,hyR⟩
    (by simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro hu' (And.intro ht' hm'))
  have hzero : F (y,y,r y) = 0 := by
    simp only [F,mul_div_cancel₀ _ hy'.ne',sub_self]
  rw [hzero,Real.dist_eq,sub_zero] at hz
  exact hz.le

private theorem integrate {l u h : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hu : l < u) (hf : ContinuousOn f (Icc l u))
    (hc : ∀ t ∈ Icc l u, |v u - (u-l)/h * f t| ≤ ε) :
    |h*v u - ∫ t in l..u, f t| ≤ ε*h := by
  have hi : IntervalIntegrable f volume l u :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hu.le])
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := u) (C := ε)
    (f := fun t => v u - (u-l)/h * f t) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hc t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hu.le] at ht)))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu)] at hb
  have hm := div_pos (sub_pos.mpr hu) hh
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_sub,← mul_assoc,div_mul_cancel₀ _ hh.ne']
  exact hb.trans_eq (by field_simp)

/-- If the bin meets a tile within distance h of the reference and has
the target normalised length up to η, its integral charge approximates
the weighted endpoint to absolute error εh. Signed weights are allowed. -/
theorem uniform (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (ha : 0 < a) (hR : ∀ t ∈ Icc p q, r t ∈ Icc a R) (hε : 0 < ε) :
    ∃ η₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∀ {h η y : ℝ} {e : ℝ × ℝ}, h ∈ Ioc 0 h₀ →
      η ∈ Ioc 0 η₀ → y ∈ Icc p q → e.1 < e.2 → Icc e.1 e.2 ⊆ Icc p q →
      (∃ x ∈ Icc e.1 e.2, |x-y| ≤ h) → |(e.2-e.1)/h-r y| ≤ η →
      |h*v e.2 - ∫ t in e.1..e.2, (Icc p q).indicator (fun u => v u/r u) t| ≤ ε*h := by
  obtain ⟨δ,hδ,hd⟩ := pointwise hv hr ha hR hε
  have hpos : 0 < |R|+2 := by positivity
  refine ⟨min 1 (δ/2),lt_min zero_lt_one (half_pos hδ),δ/2/(|R|+2),
    div_pos (half_pos hδ) hpos,?_⟩
  intro h η y e hh hη hy he hs hx hlen
  obtain ⟨x,hx,hxy⟩ := hx
  have hη' := le_min_iff.mp hη.2
  have hw : (e.2-e.1)/h ≤ R+1 := by
    linarith only [(abs_le.mp hlen).2,(hR y hy).2,hη'.1]
  have hm : (e.2-e.1)/h ∈ Icc 0 (R+1) :=
    ⟨(div_pos (sub_pos.mpr he) hh.1).le,hw⟩
  have ht (t) (ht : t ∈ Icc e.1 e.2) : |t-y| < δ := by
    have hwd := (div_le_iff₀ hh.1).mp hw
    have hscale := (le_div_iff₀ hpos).mp hh.2
    have hR' := mul_le_mul_of_nonneg_right (le_abs_self R) hh.1.le
    rw [abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hx.1,hx.2,(abs_le.mp hxy).1,
      (abs_le.mp hxy).2,hwd,hscale,hR',hδ]
  have hc : ContinuousOn (fun t => v t/r t) (Icc p q) :=
    hv.div hr (fun t ht => (ha.trans_le (hR t ht).1).ne')
  refine integrate hh.1 he ((hc.mono hs).congr ?_) ?_
  · exact fun t ht => indicator_of_mem (hs ht) _
  intro t ht'
  rw [indicator_of_mem (hs ht')]
  exact hd (hs (right_mem_Icc.mpr he.le)) (hs ht') hy hm
    (ht _ (right_mem_Icc.mpr he.le)) (ht _ ht') ((hlen.trans hη'.2).trans_lt (half_lt_self hδ))

end OracleCount.Penalised.Extreme.Fast.EndpointCharge
