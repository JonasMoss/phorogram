module
public import Penalised.FastSlopeSumLongLocal
public import Penalised.FastSlopeSumLongRadius
public import Penalised.FastSlopeSumLongGap
import Mathlib.Tactic

/-! Every terminal trial on an interior tile is regular and receives its full charge, apart from controlled exceptions. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongRegular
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
def Good (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L K p x : ℝ) :=
  ∀ t, |t| ≤ 1 → ∀ B,
    Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K t L Y)) B →
    Regular f α γ h L p t x B ∧ ∀ e ∈ B, PressureValue.charge γ f h L Y {e} ≤ h*K

theorem combine (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (hk : 0 ≤ K) (hm : M ≤ K) (hT : 0 ≤ T) (hc : 0 ≤ c) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ d ∈ S, ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ Y : Fin (N i) → ℝ, ShapeHeight.Heights (ext f) Y (A i) l U T →
      Noise f Y x (W i) (V i) c →
      Controlled f Y α γ (A i) (W i) (V i) x (x+tileWidth (W i) (V i)) R M →
      Clear f Y α γ (A i) (W i) (V i) x (x+tileWidth (W i) (V i)) K (Z i) (V i) →
      Good f Y α γ (A i) (W i) (V i) K (Z i) x := by
  apply (eventually_all_finset S).mpr
  intro d hd
  obtain ⟨η,hη,hu⟩ := SlopeSumLongRadius.regular reg P ha hg hp hd
  filter_upwards [hu,reg.pos,reg.level.eventually (eventually_ge_atTop K),
    SlopeSumLongLocal.close reg hf P ha hp ho hd (le_max_left 1 R) hk hT hc hη,
    SlopeSumKeep.prices reg.level hp ho] with i hi hh hK hlocal hz x hx hy Y hY hn hd' hcl t ht B hB
  have hmark := fun (e : ℝ × ℝ) (he : W i / V i^6 < e.2-e.1) =>
    SlopeSumOffer.long hk ht γ f (V i) Y he
  have hw := hd' (Z i) ⟨(hk.trans hK).trans hz.1,hz.2⟩ _
    (fun e _ _ he => (hmark e he).trans hK) B hB
  refine ⟨hi x hx hy t ht B hB.feasible.1
    (hlocal x hx hy Y hY hn _ hmark B hB (hcl t ht B hB) (fun e he =>
      (hw e he).1.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh.le))),?_⟩
  exact fun e he => (hw e he).2.2.trans (mul_le_mul_of_nonneg_left hm hh.le)

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hT : 0 ≤ T) :
    ∀ᶠ K : ℝ in atTop, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (ScanPooled.data f (N i)).real E ≤ C/(V i)^80 ∧
        ∀ Y ∉ E, ShapeHeight.Heights (ext f) Y (A i) l U T →
          Good f Y α γ (A i) (W i) (V i) K (Z i) x := by
  have := hf.prob
  obtain ⟨R,_,M,hM,hb⟩ := SlopeSumTileBound.uniform reg hf P hs ha hg
  obtain ⟨B,hB,h₁⟩ := hb 80
  obtain ⟨c,hc,C,hC,h₂⟩ := SlopeSumLongScan.uniform reg hf P
  filter_upwards [eventually_ge_atTop M] with K hK
  have hk := hM.le.trans hK
  obtain ⟨a,_,D,hD,h₃⟩ := SlopeSumTerminal.uniform reg hf P hs ha hg hk 80
  have hlog : Tendsto (fun i => a*log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,← mul_div_assoc] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp reg.level).const_mul a
  refine ⟨B+C+D,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,combine reg hf P ha hg hp ho hk hK hT hc.le R,
    SlopeSumKeep.prices reg.level hp ho,reg.level.eventually (eventually_gt_atTop 0),
    hlog.eventually (gt_mem_nhds zero_lt_one)] with i hb hc hd hu hz hl hx x h
  obtain ⟨d,hmem,hx',hy⟩ := h
  obtain ⟨hl',_,hr⟩ := P.partition.proper d (P.subset hmem)
  obtain ⟨E,hE,he,h₁'⟩ := hb d hmem x hx'.le hy.le
  obtain ⟨F,hF,hf,h₂'⟩ := hc x (hl'.trans hx'.le) (hy.le.trans hr)
  obtain ⟨G,hG,hg,h₃'⟩ := hd d hmem x hx'.le hy.le
  refine ⟨E ∪ F ∪ G,(hE.union hF).union hG,?_,?_⟩
  · rw [add_div,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add he hf)) hg)
  intro Y hY hheight
  obtain ⟨ht,hu'⟩ := not_or.mp hY
  have hq : a * log (V i) ≤ V i := (div_le_one hl).mp hx.le
  exact hu d hmem x hx' hy Y hheight (h₂' Y (not_or.mp ht).2) (h₁' Y (not_or.mp ht).1)
    (h₃' Y hu' _ hz _ hq)

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongRegular
