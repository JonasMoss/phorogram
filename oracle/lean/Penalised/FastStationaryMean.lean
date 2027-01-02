module
public import Penalised.FastStationaryEnvelope
import Mathlib.Tactic

/-! Regret-scale expectation for the bins meeting a deterministic interval. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryMean
open Real Set MeasureTheory Filter Topology ScanSampleRate StationaryGeometry StationaryWindow StationaryRisk
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {d : ℝ × ℝ} {μ : Measure (Fin n → ℝ)}
    {F : (Fin n → ℝ) → Bins} {Q : Polynomial ℝ}

/-- The full loss over all bins meeting d, in units h²/L. -/
def mean (f : ℝ → ℝ) (γ h : ℝ) (F : (Fin n → ℝ) → Bins) (d : ℝ × ℝ) :=
  ∫ Y, risk f γ h Y (F Y) d ∂ScanPooled.data f n

theorem measurable [SFinite μ] (hf : H1Density f) (hg : 0 ≤ γ)
    (ho : EventMeas.Observable F μ) (hb : ∀ᵐ Y ∂μ, Valid w (F Y)) (h : ℝ) (d : ℝ × ℝ) :
    AEStronglyMeasurable (fun Y => risk f γ h Y (F Y) d) μ := by
  let G := fun (Y : Fin n → ℝ) (e : ℝ × ℝ) =>
    if ∃ x ∈ Ico e.1 e.2, x ∈ Ico d.1 d.2 then (n:ℝ)*MarkedBase.cell γ (ext f) Y e else 0
  have hset : MeasurableSet {q : (Fin n → ℝ) × ℝ × ℝ |
      ∃ x ∈ Ico q.2.1 q.2.2, x ∈ Ico d.1 d.2} := by
    have eq (a b : ℝ) : (∃ x ∈ Ico a b, x ∈ Ico d.1 d.2) ↔ max a d.1 < min b d.2 := by
      constructor
      · rintro ⟨x,hx,hy⟩
        exact (max_le hx.1 hy.1).trans_lt (lt_min hx.2 hy.2)
      intro hx
      exact ⟨_,⟨le_max_left ..,hx.trans_le (min_le_left ..)⟩,
        le_max_right ..,hx.trans_le (min_le_right ..)⟩
    simp only [eq]
    exact measurableSet_lt (measurable_snd.fst.max measurable_const)
      (measurable_snd.snd.min measurable_const)
  have hm : Measurable (Function.uncurry G) :=
    Measurable.ite hset ((MarkedMeas.cell_meas hf.dens.cont hg).const_mul _) measurable_const
  simpa only [risk,meets,Finset.sum_filter,G] using
    ((RawMeas.aemeasurable (g := G) (RawMeas.single ho) hb hm).const_mul h).aestronglyMeasurable

theorem model (hf : H1Density f) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, f x = Q.eval x) (B₀ : ℝ) :
    ∃ l U T D, B₀ ≤ T ∧ 0 < D ∧ Detect (ext f) D ∧
      MarkedCell.Model (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) l U T := by
  have hq (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x = Q.eval x := (ext_eq hx).trans (hQ _ hx)
  obtain ⟨D,hD,hl,hd⟩ := StationaryGeometry.polynomial hq
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    hf.dens.cont.continuousOn
  obtain ⟨y,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    hf.dens.cont.continuousOn
  refine ⟨ext f x,ext f y,max B₀ D,D,le_max_left ..,hD,hd,hf.dens,
    by rw [ext_eq hx]; exact hp _ hx,fun _ hz => hmin hz,fun _ hz => hmax hz,
    hD.le.trans (le_max_right ..),?_⟩
  intro x hx y hy
  exact (hl x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))



theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, f x = Q.eval x)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (T : ℝ) :
    ∃ K > (0:ℝ), ∃ C₀ > (0:ℝ), ∀ᶠ i in atTop,
    ∀ v ∈ Icc (98/100*V i) (2*V i), ∀ F : (Fin (N i) → ℝ) → Bins,
      EventMeas.Observable F (ScanPooled.data f (N i)) →
      (∀ᵐ Y ∂ScanPooled.data f (N i), NearMax (A i) 1 (criterion α v Y) (F Y)) →
      ∀ d a s, Window f d T (V i) a s →
      Integrable (fun Y => risk f γ (W i) Y (F Y) d) (ScanPooled.data f (N i)) ∧
      mean f γ (W i) F d ∈ Icc 0 (K*size d (W i) (V i) a+C₀/(V i)^2) := by
  obtain ⟨l,U,T',D,hT,hD,hd,P⟩ := model hf hp hQ |T|
  obtain ⟨K,hK,C,hC,hu⟩ := StationaryEnvelope.uniform reg hf P ha hg hd hD
  have := hf.prob
  refine ⟨K,hK,C,hC,?_⟩
  filter_upwards [hu] with i hi v hv F ho hn d a s hs
  have hs' : Window (ext f) d T' (V i) a s := by
    refine ⟨hs.inside,hs.scale,hs.nn,?_,hs.small.trans (sq_le_sq.mpr (hT.trans (le_abs_self _)))⟩
    intro x hx y hy
    have hsub := Icc_subset_Icc hs.inside.1 hs.inside.2.2
    rw [ext_eq (hsub hx),ext_eq (hsub hy)]
    exact hs.localLip _ hx _ hy
  obtain ⟨J,hJ,hE,hall⟩ := hi
  let b := K*size d (W i) (V i) a
  have hI : Integrable (fun Y => b+J Y) (ScanPooled.data f (N i)) :=
    (integrable_const b).add hJ
  have ha' := (hall.and hn).mono fun Y h => h.1 v hv _ h.2 _ _ _ hs'
  have hmean : Integrable (fun Y => risk f γ (W i) Y (F Y) d) (ScanPooled.data f (N i)) := by
    refine hI.mono' (StationaryMean.measurable hf hg ho (hn.mono fun _ h => h.valid) _ _) ?_
    filter_upwards [ha'] with Y hY
    rw [Real.norm_eq_abs,abs_of_nonneg hY.1]
    exact hY.2
  refine ⟨hmean,integral_nonneg_of_ae (ha'.mono fun _ h => h.1),?_⟩
  refine (integral_mono_ae hmean hI (ha'.mono fun _ h => h.2)).trans ?_
  rw [integral_add (integrable_const b) hJ,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hE

variable {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {Z R₀ S₀ : ℕ → ℝ}
    {J : ℕ → ℝ × ℝ}

theorem vanish (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, f x = Q.eval x) (hg : 0 ≤ γ)
    (hs : ∀ᶠ i in atTop, Window f (J i) T (V i) (R₀ i) (S₀ i))
    (hw : Tendsto (fun i => V i * ((J i).2-(J i).1) / R₀ i) atTop (𝓝 0)) :
    Tendsto (fun i => mean f γ (W i) (fit i) (J i)) atTop (𝓝 0) := by
  obtain ⟨K,_,C,_,hu⟩ := uniform r.reg hf hp hQ r.power hg T
  have hl : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp r.reg.level
  have h₀ : Tendsto (fun i => W i*V i) atTop (𝓝 0) := by
    simpa only [rpow_one] using r.reg.h_pow zero_lt_one 1
  have ht : Tendsto (fun i => K*size (J i) (W i) (V i) (R₀ i)+C/(V i)^2) atTop (𝓝 0) := by
    have hn : Tendsto (fun i => C/(V i)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
    have h := ((h₀.add (hw.const_mul 4)).const_mul K).add hn
    simp only [mul_zero,add_zero] at h
    refine h.congr fun i => ?_
    unfold size
    ring
  have hh : ∀ᶠ i in atTop, mean f γ (W i) (fit i) (J i) ∈
      Icc 0 (K*size (J i) (W i) (V i) (R₀ i)+C/(V i)^2) := by
    filter_upwards [hu,hs,r.obs,r.near,r.reg.level.eventually (eventually_gt_atTop 0),
      r.price.eventually (Ioo_mem_nhds (by norm_num : (98:ℝ)/100 < 1) (by norm_num : (1:ℝ)<2))]
      with i hi hd ho hn hL hz
    exact (hi (Z i) ⟨((lt_div_iff₀ hL).mp hz.1).le,((div_lt_iff₀ hL).mp hz.2).le⟩
      _ ho hn _ _ _ hd).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end OracleCount.Penalised.Extreme.Fast.StationaryMean
