module
public import Penalised.FastSlopeSumLongRegular
public import Penalised.FastSlopeSumLongBound
public import Penalised.FastSlopeSumLongTail
import Mathlib.Tactic

/-! Expected all-long comparison at every sufficiently large fixed cap. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongMean
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt SlopeSumActive SlopeSumResponse SlopeSumTerminalValue SlopeSumPatch SlopeSumLongScan SlopeSumTerminal
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}
theorem estimate (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) :
    ∀ᶠ K : ℝ in atTop, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      ∀ v, |v| ≤ 1 →
      V i * (extra f (N i) α γ (A i) (W i) (V i) K (Z i) v x -
             extra f (N i) α γ (A i) (W i) (V i) K (Z i) 0 x) ≤
        tileWidth (W i) (V i) * (C/V i) := by
  have := hf.prob
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨k,hsafe⟩ := SlopeSumSample.safe reg hf P ha hg
  have hu := P.pos.trans_le hm.ordered
  obtain ⟨R,hR,hheight⟩ := ShapeHeight.eventual_dens reg P.pos hu (k+10)
  obtain ⟨C,hC,hnoise⟩ := SlopeSumNoise.uniform reg hf P
  obtain ⟨B,hB,hbound⟩ := SlopeSumLongBound.uniform hf P ha hg (k+10)
  filter_upwards [eventually_ge_atTop (0:ℝ),SlopeSumLongRegular.uniform reg hf P hs ha hg hp ho
    (ShapeHeight.coeff_pos P.pos hu (k+10)).le] with K hk hu'
  obtain ⟨T,hT,hevent⟩ := hu'
  refine ⟨B*(C+2*T)+20*R,by positivity,?_⟩
  filter_upwards [hsafe,hheight,hnoise,hevent,reg.cube,SlopeSumBounds.bounded reg P ha hg,
    SlopeSumCriterion.near reg.level hp,reg.level.eventually (eventually_ge_atTop K)]
    with i hsafe hi hj he hc hb hz hK x hx v hv
  obtain ⟨E,hE,he',hgood⟩ := he x hx
  obtain ⟨e,hem,hx',hy⟩ := hx
  obtain ⟨H,hw,hw'⟩ := hsafe
  have J := site_at H hw hw' P hb hem hx' hy hz hv
  have J₀ := site_at H hw hw' P hb hem hx' hy hz (by norm_num : |(0:ℝ)| ≤ 1)
  have hL : 1 ≤ V i := by linarith only [H.level]
  have hh := H.small.1
  have hn : V i ≤ (N i:ℝ) := by
    rw [← hc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le H.small.2)
  have ht : 0 < tileWidth (W i) (V i) := by unfold tileWidth;positivity
  obtain ⟨M,hM,hM₀,hM₂,hmean,hall⟩ := hj x J.left J.right
  obtain ⟨hprob,hheights⟩ := hi hm.dens hm.slopes
  let F := ShapeHeight.exceptional (ext f) (N i) (A i) l U (k+10)
  have hF : MeasurableSet F := ShapeHeight.exceptional_meas ..
  have hprob' : (ScanPooled.data f (N i)).real F ≤ R/(N i:ℝ)^(k+10) := by
    rw [ScanPooled.data,← hf.law_ext]
    exact hprob
  have hk' : K ∈ Icc (0:ℝ) (V i) := ⟨hk,hK⟩
  have int := (SlopeSumTerminalValue.integrable (ν := ScanPooled.data f (N i)) J hk).sub
    (SlopeSumValue.integrable J)
  have int₀ := (SlopeSumTerminalValue.integrable (ν := ScanPooled.data f (N i)) J₀ hk).sub
    (SlopeSumValue.integrable J₀)
  unfold extra cleanMean
  rw [← integral_sub (SlopeSumTerminalValue.integrable J hk) (SlopeSumValue.integrable J),
    ← integral_sub (SlopeSumTerminalValue.integrable J₀ hk) (SlopeSumValue.integrable J₀)]
  have hxsub := integral_sub int int₀
  simp only [Pi.sub_apply] at hxsub
  rw [← hxsub]
  apply SlopeSumLongTail.integrate hL hn ht hC hT hR hB hM hM₀ hM₂ hmean
    (int.sub int₀) hE he' hF hprob'
  · exact Eventually.of_forall fun Y hY => SlopeSumLongGap.gap J J₀ hk'
      (hgood Y (not_or.mp hY).1 (hheights Y (not_or.mp hY).2))
  · filter_upwards [hall] with Y hY hnot
    exact hbound J J₀ hk' hc (hheights Y hnot) hY (hM₀ Y)
  exact Eventually.of_forall (SlopeSumLongBound.crude J J₀ hk')

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1) :
    ∀ᶠ K : ℝ in atTop, Long f S α γ N A W V Z K v := by
  filter_upwards [estimate reg hf P hs ha hg hp ho] with K h ε he
  obtain ⟨C,_,hc⟩ := h
  filter_upwards [hc,reg.pos,((tendsto_const_nhds (x := C)).div_atTop reg.level).eventually
    (gt_mem_nhds he)] with i hi hh ht x hx
  exact (hi x hx v hv).trans (mul_le_mul_of_nonneg_left
    (ht.le.trans (le_mul_of_one_le_right he.le (SlopeSumTest.width hf P hs γ Z V i)))
    (by unfold tileWidth;positivity))

theorem inputs (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1)
    (hr : ∃ᶠ K in atTop, Rare f S α γ U N A W V Z K v) :
    Inputs f S α γ U N A W V Z v :=
  hr.and_eventually (uniform reg hf P hs ha hg hp ho hv)

theorem high (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1)
    (hz : ∀ c > (0:ℝ), ∀ᶠ i in atTop, V i + c*log (V i) ≤ Z i) :
    SlopeSumGain.Small f S α γ N A W V Z v := by
  apply SlopeSumResponse.small reg hf P hs ha hg hp ho hv
  apply inputs reg hf P hs ha hg hp ho hv
  exact ((eventually_ge_atTop (0:ℝ)).mono fun _ hk =>
    SlopeSumActive.high reg hf P hs ha hg hk v hz).frequently

theorem optimal {F : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
    (r : Family N V W A f α F) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, ∃ᶠ K in atTop, Rare f S α γ U N A W V y K a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, ∃ᶠ K in atTop, Rare f S α γ U N A W V y K (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V F Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumResponse.optimal r hf P hs hg ?_ ?_ hz
  · intro y hn hp ho a ha
    exact inputs r.reg hf P hs r.power hg hp ho (by rw [abs_of_pos ha.1];exact ha.2)
      (hpos y hn hp ho a ha)
  intro y hn hc a ha
  obtain ⟨hp,ho⟩ := AttainedPrice.shift r.reg.level hc
  exact inputs r.reg hf P hs r.power hg hp ho (by rw [abs_neg,abs_of_pos ha.1];exact ha.2)
    (hneg y hn hc a ha)

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongMean
