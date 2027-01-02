module
public import Penalised.FastSlopeSumOmit
import Mathlib.Tactic

/-! Only the long charge outside the slope union remains in the fitted tail estimate. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumExterior
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumSelected SlopeSumTiling SlopeSumBounds SlopeSumGrid SlopeSumMask SlopeSumGaps SlopeSumMissed SlopeSumOmit LocateBudget AttainedPrice AttainedInfimum AttainedFamily
open SlopeSumUnion
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def outsideMean (S : Bins) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (fit : (Fin n → ℝ) → Bins) :=
  ∫ Y, outsideCharge S γ f h L Y (fit Y) ∂ScanPooled.data f n

theorem integrable [SFinite ν] (H : Safe n k f α γ w h L)
    (ho : EventMeas.Observable fit ν) (hv : ∀ᵐ Y ∂ν, Valid w (fit Y))
    (hi : Integrable (fun Y => PressureValue.charge γ f h L Y (fit Y)) ν) (S : Bins) :
    Integrable (fun Y => outsideCharge S γ f h L Y (fit Y)) ν := by
  let F := fun (Y : Fin n → ℝ) e =>
    if onSlope S e then 0 else PressureValue.charge γ f h L Y {e}
  have hu := SlopeSumUnion.measurable n S
  have hc : Measurable fun q : (Fin n → ℝ) × ℝ × ℝ =>
      PressureValue.charge γ f h L q.1 {q.2} := by
    simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
    exact (Measurable.ite (measurableSet_le
      (measurable_snd.snd.sub measurable_snd.fst) measurable_const).compl
      (MarkedMeas.cell_meas H.cont H.loss) measurable_const).const_mul _
  have hm : Measurable (Function.uncurry F) := Measurable.ite hu measurable_const hc
  refine hi.mono' (RawMeas.aemeasurable (g := F)
    (RawMeas.single ho) hv hm).aestronglyMeasurable ?_
  filter_upwards [hv] with Y hy
  have hq (e) (he : e ∈ fit Y) : F Y e ∈ Icc 0 (PressureValue.charge γ f h L Y {e}) := by
    have hx := SlopeSumClip.cell_nonneg H (hy.1.proper _ he) Y
    unfold F
    split
    · exact ⟨le_rfl,hx⟩
    exact ⟨hx,le_rfl⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ outsideCharge S γ f h L Y (fit Y) from
    Finset.sum_nonneg fun e he => (hq e he).1)]
  refine (Finset.sum_le_sum fun e he => (hq e he).2).trans_eq ?_
  simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton,Finset.mul_sum]

theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
      Integrable J (ScanPooled.data f (N i)) ∧
      (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ ε ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), ∀ p ∈ Icc (0:ℝ) (2*V i), ∀ B,
        NearMax (A i) 1 (criterion α p Y) B → ∀ G, Tiling G S (tileWidth (W i) (V i)) →
          V i * missed G γ f (W i) (V i) Y B ≤
            V i * outsideCharge S γ f (W i) (V i) Y B + J Y := by
  have := hf.prob
  obtain ⟨K,hK,C,_,h₁⟩ := SlopeSumSelected.expected reg hf P ha hg
  obtain ⟨_,h₂⟩ := SlopeSumSample.safe reg hf P ha hg
  have hl : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp reg.level
  have hsmall : Tendsto (fun i => K*(fee S (W i) (V i)+C/(V i)^2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using
      ((SlopeSumGaps.vanish reg S).add (hl.inv_tendsto_atTop.const_mul C)).const_mul K
  filter_upwards [h₁,h₂,reg.cube,reg.level.eventually (eventually_ge_atTop K),
    hsmall.eventually (gt_mem_nhds he)] with i hi hH hc hk hx
  obtain ⟨Z,hZ,_,hm,hz⟩ := hi
  let a := fee S (W i) (V i)
  refine ⟨fun Y => K*(a + W i*Z Y),
    ((integrable_const _).add (hZ.const_mul _)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add (integrable_const _) (hZ.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm)
      (zero_lt_one.trans_le hK).le).trans hx.le
  filter_upwards [hz] with Y hy p hp B hb G hG
  exact SlopeSumOmit.compare hH.1 P hc hK hk hy hp hb hG


theorem tail (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hg : 0 ≤ γ) (hz : ∀ᶠ i in atTop, 0 ≤ Z i)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (fun i => V i * outsideMean S γ f (W i) (V i) (E i (Z i)))
      atTop (𝓝 0)) : SlopeSumReduction.Tail f S γ W V E Z := by
  intro ε he
  have := hf.prob
  have rr := (trial r hz).row hp
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe r.reg hf P r.power hg
  filter_upwards [expected r.reg hf P r.power hg (half_pos he),h₀,hz,
    SlopeSumCriterion.near r.reg.level hp,LocateExpected.integrable rr hf P hg,
    rr.obs,rr.near,rr.valid,ho.eventually (gt_mem_nhds (half_pos he))]
    with i hj hH hn hv hi hob hfit hval hsmall G hG
  obtain ⟨J,hJ,hm,hall⟩ := hj
  have hq : Integrable (fun Y => PressureValue.charge γ f (W i) (V i) Y (E i (Z i) Y))
      (ScanPooled.data f (N i)) := (hi _).const_mul _
  have h₁ := (SlopeSumMissed.integrable hH.1 hob hval hq G).const_mul (V i)
  have h₂ := (SlopeSumExterior.integrable hH.1 hob hval hq S).const_mul (V i)
  have hu := integral_mono_ae h₁ (h₂.add hJ)
    ((hall.and hfit).mono fun Y hy => hy.1 (Z i) ⟨hn,hv.2⟩ _ hy.2 G hG)
  rw [integral_add' h₂ hJ,integral_const_mul,integral_const_mul] at hu
  unfold residue
  unfold outsideMean at hsmall
  unfold usePrice at hu
  linarith only [hu,hm,hsmall]

theorem optimal (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f S α γ N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      Tendsto (fun i => V i * outsideMean S γ f (W i) (V i) (E i (y i))) atTop (𝓝 0) ∧
        ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f S α γ N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V E Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumReduction.optimal r hf P hs hg hpos ?_ hz
  intro y hn hc
  obtain ⟨ho,hsmall⟩ := hneg y hn hc
  exact ⟨tail r hf P hg hn (AttainedPrice.shift r.reg.level hc).1 ho,hsmall⟩


theorem meets_flat (P : Conditions f D S l U) (he : Bias.Inside e) :
    ¬onSlope S e ↔ ∃ d ∈ D, d ∉ S ∧ ∃ x ∈ Ico e.1 e.2, x ∈ Ico d.1 d.2 := by
  constructor
  · intro h
    obtain ⟨x,hx,hxy⟩ := Set.not_subset.mp h
    obtain ⟨d,hd,h⟩ := P.partition.covers x (Ico_subset_Ico he.1 he.2.2 hx)
    exact ⟨d,hd,fun hm => hxy (mem_iUnion₂.mpr ⟨d,hm,h⟩),x,hx,h⟩
  rintro ⟨d,hd,hn,x,hx,h⟩ hy
  obtain ⟨a,ha,hl,hr⟩ := mem_iUnion₂.mp (hy hx)
  rcases P.partition.sep d hd a (P.subset ha) with h'|h'|h'
  · exact hn (h' ▸ ha)
  · exact h.2.not_ge (h'.trans hl)
  exact hr.not_ge (h'.trans h.1)

theorem zero (P : Conditions f D D l U)
    (hv : ∀ᵐ Y ∂ScanPooled.data f n, Valid w (fit Y)) (γ h L : ℝ) :
    outsideMean D γ f h L fit = 0 := by
  unfold outsideMean
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hv] with Y hy
  refine Finset.sum_eq_zero fun e he => ?_
  have hx : onSlope D e := by
    by_contra hh
    obtain ⟨d,hd,hn,_⟩ := (meets_flat P (hy.1.proper e he)).mp hh
    exact hn hd
  exact ite_eq_left hx

/-- When every piece is sloping, only the two local gain estimates remain. -/
theorem slopes (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D D l U)
    (hs : D.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f D α γ N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f D)) →
      ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f D α γ N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V E Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f D)) := by
  refine optimal r hf P hs hg hpos ?_ hz
  intro y hn hc
  refine ⟨tendsto_const_nhds.congr' ?_,hneg y hn hc⟩
  filter_upwards [((trial r hn).row (AttainedPrice.shift r.reg.level hc).1).valid] with i hi
  unfold usePrice at hi
  rw [zero P hi,mul_zero]

end OracleCount.Penalised.Extreme.Fast.SlopeSumExterior
