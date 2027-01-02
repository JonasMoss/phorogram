module
public import GridCounts.TieTransfer
public import GridCounts.TieDiscrepancy
public import GridCounts.TieLongWindow
public import GridCounts.TieControl
public import GridCounts.TieLimit
public import GridCounts.CostVisitMoment
public import GridCounts.GMomentBound
public import GridCounts.VisitGaps
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # Uniform bound for the largest count discrepancy in a window

For oracle/notes/ratio-one-general.md, §5, Step 3a.
The path kernel can be fixed before the pilot, the tolerance in
the mean bound and the two optimizers are chosen.
-/

open MeasureTheory Real Set ProbabilityTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

def windowGap (f : ℝ → ℝ) (n : ℕ) (G l r x : ℝ) (g : (Fin n → ℝ) → ℝ → ℝ)
    (S : (Fin n → ℝ) → ℝ) (z : (Fin n → ℝ) × WindowPath l r) : ℝ :=
  (G/cubeTime n)^(-(1:ℝ)/5) * countGap (latticeSites l (1/G)) l r
    (histogramFee (leftCDF z.1) (g z.1) 0)
    (histogramFee (stepGaussian f (cubeTime n) z.2) (stepLine f x (S z.1)) 0)

def WindowGapBound (f : ℝ → ℝ) (n : ℕ) (G l r x ε : ℝ) (g : (Fin n → ℝ) → ℝ → ℝ)
    (S : (Fin n → ℝ) → ℝ) (J : Measure (LocalPoints × WindowPath l r))
    [IsProbabilityMeasure J] : Prop :=
  Integrable (windowGap f n G l r x g S) (stepData f n J) ∧
    (∫ z, windowGap f n G l r x g S z ∂stepData f n J) ≤ ε

theorem WindowGrid.endpoints {k : ℕ} {l r T G x R : ℝ} {t : Fin (k+1) → Icc l r}
    (ht : WindowGrid T (G/T) x R t) :
    (latticeSites l (1/G) ∩ Icc l r).Finite ∧
      l ∈ latticeSites l (1/G) ∧ r ∈ latticeSites l (1/G) := by
  have hG : 0 < G := by simpa using (lt_div_iff₀ ht.time).mp ht.mesh
  refine ⟨by simpa using latticeSites_finite l l (r-l) (one_div_pos.mpr hG),
    ⟨0,by simp⟩,⟨(k:ℤ),?_⟩⟩
  have hw := ht.width
  have := ht.time
  push_cast
  field_simp at hw ⊢
  linarith

private theorem scaled_counts {Λ W : ℝ} {j k : ℕ} (hΛ : 0 < Λ)
    (hj : stepCount Λ j ≤ 3*W) (hk : stepCount Λ k ≤ 3*W) :
    Λ^(-(1:ℝ)/5)*|(j:ℝ)-k| ≤ 6*W := by
  unfold stepCount at hj hk
  rw [neg_div,rpow_neg hΛ.le,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),add_div]
  linarith only [hj,hk]

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G ω : ℕ → ℝ}
  {D R C L ε : ℝ}

theorem tie_window (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hC : 0 < C) (hL : 0 < L) (hR : 0 < R) (hD : 0 ≤ D)
    (hg : SampleRegime cubeTime G) (hω : ∀ᶠ n in atTop, 0 ≤ ω n)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * ω n) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      ∀ {k : ℕ} {x l r : ℝ} {t : Fin (k+1) → Icc l r}
        {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
        {g : (Fin n → ℝ) → ℝ → ℝ} {S : (Fin n → ℝ) → ℝ},
        WindowGrid T (G n/T) x R t → 0 < k → StrongWindow f n l r C (L/T) (L/T) J →
        TieSlopes f n l r x D (ω n) δ g S → WindowAgreement f n l r δ J S →
        Measurable (windowGap f n (G n) l r x g S) →
        WindowGapBound f n (G n) l r x ε g S J := by
  have hf' := smooth_h1_density hf fun _ h => (hp _ h).le
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  have hm := hp _ ha
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨H,hH,hctrl⟩ := tie_control hf' hC hR hD hg hω hu ho
  obtain ⟨B,hB,hbud⟩ := step_budget_moment hf.continuousOn hp hg (tie_grid_small hg hu)
    hD hF.nonneg (le_refl (0:ℝ)) hR.le
  obtain ⟨J₀,hJ₀,hlong⟩ := tie_long_window (D := D) (E := F) hm (hmax ha)
    (show 1 ≤ 1+2*R by linarith)
  obtain ⟨A,hA,K,hK,δ,hδ,hlim⟩ := tie_limit hR hm hL hH hB hJ₀ hε hg.fine hω hu ho
  have hT : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hctrl,hbud,hlim,hg.size,hg.fine.eventually_ge_atTop 1,hω,
    (hT.const_div_atTop (f b*(1+2*R))).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hc hbudget hn hG hΛ hω' hsize
  intro T k x l r t J _ g S ht hk hj hsl hag hd
  let Λ := G n/T
  let w := A*Λ^(-(2:ℝ)/5)
  let e := H*K*stepRate Λ 0 (log (n:ℝ)/T) (ω n)
  obtain ⟨hw,hwR,hw',he,he',hfin⟩ := hn
  obtain ⟨hs,hl,hr⟩ := ht.endpoints
  obtain ⟨hlr,hrw⟩ := ht.length_bound hk
  have hdens : VisitData f n T (G n) l r (f a) (f b) F (1+2*R) :=
    ⟨hf.continuousOn,hm,fun _ h => hmin h,fun _ h => hmax h,
      hF.restrict ht.left ht.right,ht.left,ht.right,hlr.le,ht.time,hG,cubeTime_cube n,hΛ,
      hrw.trans (by linarith)⟩
  obtain ⟨V,hmV,hv₀,hiV,hV,hvisit⟩ := hlong (a := l) hdens hsize.le hw
    (hwR.trans (by linarith)) hw'
  obtain ⟨hiW,hW⟩ := hbudget (a := l) ht.left hlr.le ht.right hdens.slope hrw
  obtain ⟨E,E',hE,hE',hη,hρ,hgood⟩ := hc ht.left hlr ht.right hrw hj hsl
  have ha₀ := zero_lt_one.trans_le hA
  have hscale := (rpow_pos_of_pos ht.mesh (-(1:ℝ)/5)).le
  have hpos (z) : 0 ≤ windowGap f n (G n) l r x g S z :=
    mul_nonneg hscale (countGap_nonneg hs hl hr hlr _ _)
  suffices h : Integrable (windowGap f n (G n) l r x g S) (stepData f n J) ∧
      (∫ z, windowGap f n (G n) l r x g S z ∂stepData f n J) ≤
        (2*R*Λ+1)*(L/T+8/(n:ℝ)) + 6*B/K + Λ^(-(1:ℝ)/5)*tieMeanBound Λ R (f a) w e +
          6*K*δ + 4*√(J₀/A) + 6*K*δ from ⟨h.1,h.2.trans hfin⟩
  refine tie_transfer ht hs hR hf' hm (fun _ h => hmin h) hj.gaussian hag hsl.1 hK he
    ha₀ rfl (measurable_stepBudget hG) (fun X => zero_le_one.trans (step_budget_one hG ht.time X))
    hiW hW hmV hv₀ hiV hV hE hη hE' hρ hd hpos ?_
  filter_upwards [(stepData_sample f n J).quasiMeasurePreserving.ae hvisit] with z hz
  let N := stepGaussian f T z.2
  let q := stepLine f x (S z.1)
  obtain ⟨u,v,i,j,hu',hv',hul,hur,hvl,hvr,eq⟩ := countGap_attained hs hl hr hlr
    (histogramFee (leftCDF z.1) (g z.1) 0) (histogramFee N q 0)
  constructor
  · have hcard : (hs.toFinset.card:ℝ) ≤ 2*R*Λ+1 :=
      (Nat.cast_le.mpr (ht.sites_card hs)).trans (by push_cast; gcongr; exact ht.size)
    exact (mul_le_of_le_one_left (countGap_nonneg hs hl hr hlr _ _)
      (Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num : -(1:ℝ)/5 ≤ 0))).trans
        ((countGap_le_card hs hl hr hlr _ _).trans hcard)
  intro hz'
  obtain ⟨hg',hcount,hstep⟩ := hgood z hz'
  change (G n/T)^(-(1:ℝ)/5)*countGap _ _ _ _ _ ≤ _ ∧ _
  refine ⟨?_,?_⟩
  · rw [eq]
    exact scaled_counts ht.mesh (hcount hul hur (.inl hu')) (hcount hvl hvr (.inr hv'))
  intro h' hk'
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hH.le)
    (stepRate_nonneg (β := 0) hΛ (div_nonneg (log_natCast_nonneg n) ht.time.le) hω')
  unfold windowGap
  rw [eq]
  exact mul_le_mul_of_nonneg_left
    (hz hs (hstep h') le_rfl herr he' hg' hu' hv' hul hur hvl hvr) hscale

end OracleCount.GridCone
