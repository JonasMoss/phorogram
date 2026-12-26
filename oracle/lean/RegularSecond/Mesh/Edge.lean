module

public import RegularSecond.LineFormula.Menus

/-! # Perturbing bin edges for an H¹ density

Compare each new bin with the old bin with the same index. The two bins
overlap on the support and only a short strip can add to the old cost. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Mesh
open LineFormula
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

private theorem osc (hv : MemLp v 2 volume) (hd : CellFtc f v h a)
    {x y : ℝ} (hx : x ∈ cell h a j) (hy : y ∈ cell h a j) :
    (f y - f x)^2 ≤ h * ∫ t in cell h a j, v t ^ 2 := by
  wlog he : x ≤ y generalizing x y
  · rw [← neg_sub, neg_sq]
    exact this hy hx (le_of_not_ge he)
  have hs : Ioc x y ⊆ cell h a j := Ioc_subset_Ioc hx.1.le hy.2
  rw [hd j x hx y hy, intervalIntegral.integral_of_le he]
  have h1 := sq_setIntegral_le (S := Ioc x y) (μ := volume) measure_Ioc_lt_top.ne (hv.restrict _)
  rw [Real.volume_real_Ioc_of_le he] at h1
  have h2 := setIntegral_mono_set (hv.restrict (cell h a j)).integrable_sq
    (.of_forall fun _ => sq_nonneg _) hs.eventuallySubset
  apply h1.trans
  exact mul_le_mul (by linarith [hx.1,hy.2] : y-x ≤ h) h2
    (integral_nonneg fun _ => sq_nonneg _) (by linarith [hx.1,hy.2])

private theorem mean_sq (hh : 0 < h) (hf : MemLp f 2 volume) (hv : MemLp v 2 volume)
    (hd : CellFtc f v h a) {z : ℝ} (hz : z ∈ cell h a j) :
    (f z - mass f h a j / h)^2 ≤ h * ∫ t in cell h a j, v t ^ 2 := by
  have := finite_cell h a j
  have hl := (memLp_const (f z) (p := 2) (μ := volume.restrict (cell h a j))).sub (hf.restrict _)
  have h1 := sq_setIntegral_le (S := cell h a j) (μ := volume) (volume_cell_ne_top _) hl
  simp only [Pi.sub_apply, volume_cell hh] at h1
  rw [integral_sub (integrable_const _) ((hf.restrict _).integrable one_le_two),
    setIntegral_const_cell hh] at h1
  let E := ∫ t in cell h a j, v t ^ 2
  have h2 : (∫ x in cell h a j, (f z - f x)^2) ≤ ∫ _ in cell h a j, h * E :=
    setIntegral_mono_on hl.integrable_sq (integrable_const _) (measurableSet_cell _ _ _)
      fun _ hx => osc hv hd hx hz
  rw [setIntegral_const_cell hh] at h2
  rw [← mul_div_cancel_left₀ (f z) hh.ne', ← sub_div, div_pow, div_le_iff₀ (by positivity)]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hh.le)).trans_eq (by unfold E; ring)

/-- The extra cost of moving both endpoints by at most δ. -/
private theorem cell_cost (hf : MemLp f 2 volume) (hv : MemLp v 2 volume)
    (hd : CellFtc f v h a) (he : CellFtc f v w b)
    (hh : 0 < h) (hw : 0 < w) (hs : 2 * δ < h)
    (hl : |b + j*w - (a + j*h)| ≤ δ)
    (hr : |b + (j+1)*w - (a + (j+1)*h)| ≤ δ) :
    (∫ x in cell w b j, (f x - mass f w b j / w)^2) ≤
      (∫ x in cell h a j, (f x - mass f h a j / h)^2) +
      16 * δ * h * ((∫ x in cell h a j, v x^2) + (∫ x in cell w b j, v x^2)) := by
  have hδ := (abs_nonneg _).trans hl
  obtain ⟨l₁,l₂⟩ := abs_le.mp hl
  obtain ⟨r₁,r₂⟩ := abs_le.mp hr
  let U := Ioc (a + j*h + δ) (a + (j+1)*h - δ)
  let V := cell w b j \ U
  have hU : U ⊆ cell h a j := Ioc_subset_Ioc (by linarith) (by linarith)
  have hU' : U ⊆ cell w b j := Ioc_subset_Ioc (by linarith) (by linarith)
  have hv' : MeasurableSet V := (measurableSet_cell _ _ _).diff measurableSet_Ioc
  have hV : V ⊆ cell w b j := sdiff_subset
  have hμ : volume.real V ≤ 4 * δ := by
    unfold V U
    rw [measureReal_sdiff hU' measurableSet_Ioc (volume_cell_ne_top _),
      volume_cell hw, Real.volume_real_Ioc_of_le (by linarith)]
    linarith
  let A := ∫ x in cell h a j, v x^2
  let B := ∫ x in cell w b j, v x^2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  let c := mass f h a j / h
  let g := fun x => (f x - c)^2
  have hi (s t : ℝ) : IntegrableOn g (cell s t j) := by
    have := finite_cell s t j
    exact ((hf.restrict _).sub (memLp_const _)).integrable_sq
  have hD : IntegrableOn g V := (hi w b).mono_set hV
  have hu : IntegrableOn g U := (hi h a).mono_set hU
  have hcost : ∫ x in V, g x ≤ 16 * δ * h * (A+B) := by
    let z : ℝ := a + (j+1)*h - δ
    have hz : z ∈ U := ⟨by unfold z; linarith, le_rfl⟩
    have hz' : (f z - c)^2 ≤ h * A := mean_sq hh hf hv hd (hU hz)
    have hbo : w * B ≤ 2*h*B := mul_le_mul_of_nonneg_right (by linarith) hB
    have hj : IsFiniteMeasure (volume.restrict V) :=
      ⟨by simpa using (measure_mono hV).trans_lt (volume_cell_ne_top j).lt_top⟩
    have hpt (x) (hx : x ∈ V) : g x ≤ 4*h*(A+B) := by
      have hx' : (f x - f z)^2 ≤ w * B := osc hv he (hU' hz) (hV hx)
      unfold g
      nlinarith [sq_nonneg (f x - 2*f z + c), mul_nonneg hh.le hA]
    refine (setIntegral_mono_on hD (integrable_const _) hv' hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ 4*h*(A+B))).trans_eq (by ring)
  refine (cell_var_le hw (hf.restrict _) c).trans ?_
  change (∫ x in cell w b j, g x) ≤ _
  have e := setIntegral_union (show Disjoint V U from disjoint_sdiff_self_left)
    (show MeasurableSet U from measurableSet_Ioc) hD hu
  rw [show V ∪ U = cell w b j from sdiff_union_of_subset hU'] at e
  rw [e,add_comm]
  exact add_le_add (setIntegral_mono_set (hi h a) (.of_forall fun _ => sq_nonneg _) hU.eventuallySubset) hcost

/-- Only edges of new bins meeting the support need to be controlled.
This formulation also allows a jump at the half-line boundary. -/
theorem move (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (H : Fits Ω h a) (W : Fits Ω w b) (hδ : 0 ≤ δ) (hs : 2*δ < h)
    (hm : ∀ j : ℤ, ∀ x ∈ cell w b j, f x ≠ 0 →
      |b + j*w - (a + j*h)| ≤ δ ∧ |b + (j+1)*w - (a + (j+1)*h)| ≤ δ) :
    bias f w b ≤ bias f h a + 32*δ*h*(∫ t, v t^2) := by
  obtain ⟨g,hg,hc⟩ := hf.exists_cellFtc hΩ
  have hq := (memLp_congr_ae hg).mpr hf.sq
  have hi (r t : ℝ) (hr : 0 < r) : HasSum (fun j : ℤ =>
      ∫ x in cell r t j, (g x - mass g r t j / r)^2) (bias f r t) := by
    have he : bias g r t = bias f r t := by
      rw [bias_eq hr hq,bias_eq hr hf.sq]
      have eq : mass g r t = mass f r t := funext fun _ => integral_congr_ae (ae_restrict_of_ae hg)
      rw [eq,integral_congr_ae (show (fun x => g x ^ 2) =ᵐ[volume] (fun x => f x ^ 2)
        from hg.mono fun x hx => by simp [hx])]
    rw [← he]
    refine (hasSum_cells (a := t) hr (hq.sub (memLp_avg (a := t) hr hq)).integrable_sq).congr_fun
      fun j => ?_
    exact (setIntegral_step (a := t) hr (fun k x => (g x - mass g r t k / r)^2) j).symm
  have hE := ((hasSum_cells (a := a) H.1 hf.slope.integrable_sq).add
    (hasSum_cells (a := b) W.1 hf.slope.integrable_sq)).mul_left (16*δ*h)
  refine (hasSum_le ?_ (hi w b W.1) ((hi h a H.1).add hE)).trans_eq (by ring)
  intro j
  by_cases hj : ∃ x ∈ cell w b j, f x ≠ 0
  · obtain ⟨x,hx,hn⟩ := hj
    exact cell_cost hq hf.slope (hc h a H) (hc w b W) H.1 W.1 hs (hm _ x hx hn).1 (hm _ x hx hn).2
  have hz : ∀ᵐ x ∂volume.restrict (cell w b j), g x = 0 := by
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem (measurableSet_cell w b j)] with x hx hm
    exact hx.trans (not_ne_iff.mp fun h => hj ⟨x,hm,h⟩)
  have hw := H.1
  refine le_trans (cell_var_le W.1 (hq.restrict _) 0) ?_
  rw [integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)))

end OracleCount.RegularSecond.Mesh
