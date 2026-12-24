module
public import HaarRisk.PhaseShift
public import HaarRisk.HomogeneousBlock
public import HaarRisk.LayoutError
import Mathlib.Tactic

/-! Mean absolute error on reachable blocks with constant coefficients.
The split field and the original primitive may live on different spaces. -/
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} {S : Finset ℝ}
    {X : ℝ → ℝ → Ω → ℝ} {f P : ℝ → ℝ} {e : ℝ × ℝ}
    {R A : ℝ → ℝ → ℝ} {w d a c : ℝ}

/-- A realization of all child restrictions of the normalized field. Only
the law at the original block and the restriction identities are needed. -/
def BlockMatch (μ : Measure Ω) (F : SplitField ν S) (Y : ℝ → Ω → ℝ)
    (e : ℝ × ℝ) (K x : ℝ) : Prop :=
  ∃ W : Ω → ℝ → ℝ → Γ, MeasurePreserving (fun ω => W ω e.1 e.2) μ ν ∧
    ∀ᵐ ω ∂μ, (∀ u v, e.1 ≤ u → u < v → v ≤ e.2 →
      (Y v ω-Y u ω)^2/(v-u) = K*exp (-x)*(F.Z (W ω u v))^2) ∧
      (∀ u v, e.1 ≤ u → u < v → v ≤ e.2 → ∀ p : S,
        F.left p (W ω u v) = W ω u (u+p.val*(v-u)) ∧
        F.right p (W ω u v) = W ω (u+p.val*(v-u)) v)

theorem local_profile [IsProbabilityMeasure ν] (F : SplitField ν S)
    (hperiod : ∀ s ∈ AddSubgroup.closure (logSteps S), ∀ x, P (x+s) = P x)
    (hL1 : Tendsto (fun x => ∫ ω, |F.best x ω-P x| ∂ν) atTop (𝓝 0))
    (he : reachable (fractionCuts S) e) (hf : Continuous f)
    (ha : ∀ u ∈ Icc e.1 e.2, f u = c+a*u) (hw : 0 < w)
    (hR : ∀ᶠ m in atTop, R m e.2-R m e.1 = (e.2-e.1)*w*P (log m+d))
    (hb : ∀ᶠ m in atTop, m^2*a^2*(e.2-e.1)^3 =
      (e.2-e.1)*w*exp (2*(log m+log (e.2-e.1)+d)))
    (hmatch : ∀ᶠ m in atTop, BlockMatch μ F (X m) e ((e.2-e.1)*w) (log m+log (e.2-e.1)+d)) :
    Tendsto (fun m => ∫ ω, |cellOpt (fractionCuts S) f X m e ω -
      (R m e.2-R m e.1)| ∂μ) atTop (𝓝 0) := by
  obtain ⟨T,hv,ht,he⟩ := he
  have hlr := (hv.bins_free.proper _ he).2.1
  let K := (e.2-e.1)*w
  have hK : 0 < K := mul_pos (sub_pos.mpr hlr) hw
  have htop : Tendsto (fun m => log m+log (e.2-e.1)+d) atTop atTop :=
    tendsto_atTop_add_const_right _ d (tendsto_atTop_add_const_right _ _ tendsto_log_atTop)
  have hlim := (hL1.comp htop).const_mul K
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hR,hb,hmatch] with m hm hb' hmatch'
  obtain ⟨W,hW,heq⟩ := hmatch'
  let x := log m+log (e.2-e.1)+d
  have hp : P x = P (log m+d) := by
    rw [show x = log m+d+log (e.2-e.1) by unfold x; ring]
    exact hperiod _ (legal_log hv ht e he) _
  have hmap : (∫ y, |F.best x y-P x| ∂ν) =
      ∫ ω, |F.best x (W ω e.1 e.2)-P x| ∂μ := by
    have hi := ((F.best_int x).sub (integrable_const (P x))).abs
    exact (congrArg (fun M => ∫ y, |F.best x y-P x| ∂M) hW.map_eq.symm).trans
      (integral_map hW.measurable.aemeasurable
        (by rw [hW.map_eq]; exact hi.aestronglyMeasurable))
  change K * (∫ y, |F.best x y-P x| ∂ν) = _
  rw [hmap,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [heq] with ω he'
  have hv' : cellOpt (fractionCuts S) f X m e ω = K * F.best x (W ω e.1 e.2) :=
    homogeneous_block F (W ω) hf hlr ha hK hb' he'.1 he'.2
  rw [hv',hm,← hp,← abs_of_pos hK,← abs_mul,mul_sub,abs_of_pos hK]

variable {D : ℝ → ℝ → Finset ℝ}

private theorem leaf_mean (D : ℝ → ℝ → Finset ℝ) {Y : ℝ → Ω → ℝ} {V : ℝ → ℝ}
    {m l r : ℝ} (hlr : l < r) (hf : Continuous f) (ha : ∀ u ∈ Icc l r, f u = c+a*u)
    (hX : GaussianClock μ Y V) :
    (∫ ω, blockValue D f (fun u => Y u ω) m l r ∂μ) ≤
      m^2*(a^2*(r-l)^3/12) + (V r-V l)/(r-l) := by
  have := hX.gaussian.isProbabilityMeasure
  have hi := integrable_const (μ := μ) (m^2*bias f l r)
  have hj := (hX.integrable_sq l r).div_const (r-l)
  refine (integral_mono (blockValue_integrable D f m hlr hX) (hi.add hj)
    (fun ω => blockValue_le f (fun u => Y u ω) m (η := 0) (T := .leaf) hlr trivial)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const,probReal_univ,one_smul,affine_bias hf hlr ha,
    integral_div,hX.second hlr.le]

theorem local_constant (he : reachable D e) (hf : Continuous f)
    (ha : ∀ u ∈ Icc e.1 e.2, f u = c)
    (hR : ∀ᶠ m in atTop, R m e.2-R m e.1 = 0)
    (hX : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hA : Tendsto (fun m => A m e.2-A m e.1) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ ω, |cellOpt D f X m e ω - (R m e.2-R m e.1)| ∂μ) atTop (𝓝 0) := by
  obtain ⟨T,hv,_,he⟩ := he
  have hlr := (hv.bins_free.proper _ he).2.1
  have hlim := hA.div_const (e.2-e.1)
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hR,eventually_ge_atTop (1:ℝ)] with m hm hm'
  have h0 (ω) : 0 ≤ cellOpt D f X m e ω := blockValue_nonneg _ _ _ _ hlr
  simp_rw [hm,sub_zero,abs_of_nonneg (h0 _)]
  simpa only [cellOpt,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,mul_zero,zero_add] using
    leaf_mean D (m := m) (a := 0) (c := c) hlr hf (fun u hu => by simp [ha u hu]) (hX m hm')

private theorem silent_bound {p : ℝ} (hp : p ∈ S) (hp' : p ∈ Ioo (0:ℝ) 1)
    {Y : ℝ → Ω → ℝ} {V : ℝ → ℝ} {l r m : ℝ} (hlr : l < r)
    (hf : Continuous f) (ha : ∀ u ∈ Icc l r, f u = c+a*u)
    (hX : GaussianClock μ Y V) (hV : ∀ u ∈ Icc l r, V u = V l) (j : ℕ) :
    (∫ ω, blockValue (fractionCuts S) f (fun u => Y u ω) m l r ∂μ) ≤
      (p^3+(1-p)^3)^j * (m^2*(a^2*(r-l)^3/12)) := by
  induction j generalizing l r with
  | zero =>
    simpa [hV r ⟨hlr.le,le_rfl⟩] using leaf_mean (fractionCuts S) (m := m) hlr hf ha hX
  | succ j ih =>
    let t := l+p*(r-l)
    have hl : l < t := lt_add_of_pos_right _ (mul_pos hp'.1 (sub_pos.mpr hlr))
    have hr : t < r := by
      unfold t
      linarith [mul_pos (sub_pos.mpr hp'.2) (sub_pos.mpr hlr)]
    have ht : t ∈ fractionCuts S l r := Finset.mem_image_of_mem _ hp
    have h1 := ih hl (fun u hu => ha u ⟨hu.1,hu.2.trans hr.le⟩)
      (fun u hu => hV u ⟨hu.1,hu.2.trans hr.le⟩)
    have h2 := ih hr (fun u hu => ha u ⟨hl.le.trans hu.1,hu.2⟩)
      (fun u hu => (hV u ⟨hl.le.trans hu.1,hu.2⟩).trans (hV t ⟨hl.le,hr.le⟩).symm)
    have hi := blockValue_integrable (fractionCuts S) f m hl hX
    have hj := blockValue_integrable (fractionCuts S) f m hr hX
    refine (integral_mono (blockValue_integrable _ f m hlr hX) (hi.add hj)
      (fun ω => blockValue_split f (fun u => Y u ω) m hl hr ht)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi hj,pow_succ]
    refine (add_le_add h1 h2).trans_eq ?_
    unfold t
    ring

theorem local_silent (hp : ∃ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (he : reachable (fractionCuts S) e) (hf : Continuous f)
    (ha : ∀ u ∈ Icc e.1 e.2, f u = c+a*u)
    (hR : ∀ᶠ m in atTop, R m e.2-R m e.1 = 0)
    (hX : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hA : ∀ᶠ m in atTop, ∀ u ∈ Icc e.1 e.2, A m u = A m e.1) :
    Tendsto (fun m => ∫ ω, |cellOpt (fractionCuts S) f X m e ω -
      (R m e.2-R m e.1)| ∂μ) atTop (𝓝 0) := by
  obtain ⟨T,hv,_,he⟩ := he
  have hlr := (hv.bins_free.proper _ he).2.1
  obtain ⟨p,hp,hp'⟩ := hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hR,hA,eventually_ge_atTop (1:ℝ)] with m hm hV hm'
  have h0 (ω) : 0 ≤ cellOpt (fractionCuts S) f X m e ω := blockValue_nonneg _ _ _ _ hlr
  simp_rw [hm,sub_zero,abs_of_nonneg (h0 _)]
  refine le_antisymm (integral_nonneg h0) ?_
  have h1 := hp'.1
  have h2 := sub_pos.mpr hp'.2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ p^3+(1-p)^3) (by nlinarith [mul_pos h1 h2])).mul_const
    (m^2*(a^2*(e.2-e.1)^3/12))
  rw [zero_mul] at ht
  exact ge_of_tendsto ht (Eventually.of_forall (silent_bound hp hp' hlr hf ha (hX m hm') hV))

end OracleCount.HaarRisk
