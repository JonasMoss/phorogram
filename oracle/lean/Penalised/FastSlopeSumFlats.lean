module
public import Penalised.FastSlopeSumMeeting
import Mathlib.Tactic

/-! Negligible expected long charge of all fitted bins touching a flat, including bins crossing any number of junctions. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFlats
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumSelected SlopeSumTiling SlopeSumBounds SlopeSumGrid SlopeSumMask SlopeSumGaps SlopeSumMissed SlopeSumOmit LocateBudget AttainedPrice AttainedInfimum AttainedFamily SlopeSumUnion SlopeSumExterior ShapeSparse ShapePacking SlopeSumMeeting
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

variable {d₀ d₁ : ℝ × ℝ}

theorem charge_eq (S : Bins) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (Y : Fin n → ℝ) (B : Bins) :
    outsideCharge S γ f h L Y B =
      ∑ e ∈ away B S, PressureValue.charge γ f h L Y {e} := by
  simp only [outsideCharge,away,Finset.sum_filter,ite_not]

theorem bound (H : Safe n k f α γ w h L) (hc : (n:ℝ)*h^3 = L)
    (hr : SlopeSumSelected.Limit f α γ w L K Y R) (hv : v ∈ Icc (98/100*L) (2*L))
    (hb : NearMax w 1 (criterion α v Y) B) (S : Bins) :
    L * outsideCharge S γ f h L Y B ∈ Icc 0 (K*(h*((away B S).card*L)+h*R)) := by
  have hL : 0 ≤ L := by linarith [H.level]
  have hd : away B S ⊆ B := Finset.filter_subset _ _
  rw [charge_eq]
  constructor
  · exact mul_nonneg hL (Finset.sum_nonneg fun e he =>
      SlopeSumClip.cell_nonneg H (hb.valid.1.proper _ (hd he)) Y)
  have hu := Finset.sum_le_sum (s := away B S) fun e he =>
    SlopeSumOmit.scale H (hb.valid.1.proper _ (hd he)) hc Y
  have hh := hr v ⟨by linarith [hv.1],hv.2⟩ B hb (away B S) hd
  rw [← Finset.mul_sum,← Finset.mul_sum] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hh H.small.1.le]

theorem direct (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ, Integrable J (ScanPooled.data f (N i)) ∧
      (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ ε ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), ∀ v ∈ Icc (98/100*V i) (2*V i), ∀ B,
        NearMax (A i) 1 (criterion α v Y) B →
          V i * outsideCharge S γ f (W i) (V i) Y B ∈ Icc 0 (J Y) := by
  obtain ⟨K,hK,C,_,hR⟩ := SlopeSumSelected.expected reg hf P ha hg
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  have hk := zero_lt_one.trans_le hK
  have hl : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp reg.level
  have hp : Tendsto (fun i => C/(V i)^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using hl.inv_tendsto_atTop.const_mul C
  have hε : 0 < ε/2/K := by positivity
  filter_upwards [hR,h₀,reg.cube,SlopeSumMeeting.expected reg hf P ha hε,
    hp.eventually (gt_mem_nhds hε)] with i hi hH hc hj hs
  obtain ⟨R,hR,_,hR',hlim⟩ := hi
  obtain ⟨J,hJ,hJ',hall⟩ := hj
  refine ⟨fun Y => K*(J Y + W i*R Y),(hJ.add (hR.const_mul _)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add hJ (hR.const_mul _),integral_const_mul]
    linarith only [(le_div_iff₀ hk).mp hJ',(le_div_iff₀ hk).mp (hR'.trans hs.le)]
  filter_upwards [hall,hlim] with Y h₁ h₂ v hv B hb
  have hx := SlopeSumFlats.bound hH.1 hc h₂ hv hb S
  exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (h₁ _ hv _ hb) le_rfl) hk.le)⟩


theorem limit {M : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (r : Row N V W A Z f α M) (hf : H1Density f) (P : Conditions f D S l U)
    (hg : 0 ≤ γ) :
    Tendsto (fun i => V i * outsideMean S γ f (W i) (V i) (M i)) atTop (𝓝 0) := by
  have := hf.prob
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe r.reg hf P r.power hg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [direct r.reg hf P r.power hg (half_pos he),h₀,LocateExpected.integrable r hf P hg,
    r.obs,r.valid,r.near,r.reg.level.eventually (eventually_gt_atTop 0),r.price.eventually
      (Ioo_mem_nhds (by norm_num : (98:ℝ)/100 < 1) (by norm_num : (1:ℝ)<2))]
    with i hi hH hv ho hb hn hl hp
  have hz : Z i ∈ Icc (98/100*V i) (2*V i) :=
    ⟨((lt_div_iff₀ hl).mp hp.1).le,((div_lt_iff₀ hl).mp hp.2).le⟩
  obtain ⟨J,hJ,hu,hall⟩ := hi
  have hq : Integrable (fun Y => PressureValue.charge γ f (W i) (V i) Y (M i Y))
      (ScanPooled.data f (N i)) := (hv _).const_mul _
  have hm := (SlopeSumExterior.integrable hH.1 ho hb hq S).const_mul (V i)
  have hh := (hall.and hn).mono fun Y hy => hy.1 (Z i) hz (M i Y) hy.2
  have hlo := integral_nonneg_of_ae (μ := ScanPooled.data f (N i)) (hh.mono fun Y hy => hy.1)
  have hhi := integral_mono_ae hm hJ (hh.mono fun Y hy => hy.2)
  rw [integral_const_mul] at hlo hhi
  rw [Real.dist_eq,sub_zero,outsideMean,abs_of_nonneg hlo]
  exact (hhi.trans hu).trans_lt (half_lt_self he)

theorem tail (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hg : 0 ≤ γ) (hz : ∀ᶠ i in atTop, 0 ≤ Z i)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) :
    SlopeSumReduction.Tail f S γ W V E Z :=
  SlopeSumExterior.tail r hf P hg hz hp (limit ((trial r hz).row hp) hf P hg)

theorem optimal (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f S α γ N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, SlopeSumGain.Small f S α γ N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V E Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumReduction.optimal r hf P hs hg hpos ?_ hz
  intro y hn hc
  exact ⟨tail r hf P hg hn (AttainedPrice.shift r.reg.level hc).1,hneg y hn hc⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumFlats
