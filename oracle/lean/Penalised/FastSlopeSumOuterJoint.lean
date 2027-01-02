module
public import Penalised.FastSlopeSumOuterReady
public import Penalised.FastOuterJoint
import Mathlib.Tactic

/-! Couple the marked tile optimisation to both motions on one conditional experiment. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterJoint
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumOuterReady SlopeSumCapMean
  GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled ScanWinShift
open scoped Classical

variable {n k : ℕ} {f F : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J η ε H b r τ σ κ c₀ y x p h w L q z β m : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)} {E G : Set (Fin n → ℝ)}

def Joined (s : ScanPooled.Setup f F y h τ σ κ c₀ L n)
    (α γ w K p z x v q r b H η ε : ℝ) (E G : Set (Fin n → ℝ)) :=
  ∀ (A : Finset (Fin n)) (P : Measure (Input A.card)), Coupled s A P →
    ∃ T : Outside A → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
    ∀ᵐ ω ∂joint f y h τ A P,
      let X := readout f y h τ A ω
      let W := (ScanTransfer.pair s.mesh τ ω.2).1
      let a := ext f y
      let d := |F y|/√a
      let u := ScanDensityClock.mass (ext f) y h τ
      let ξ := ScanTransfer.fluct A.card σ (n*h*a) (n*u)
      let tab := T ω.1
      SlopeSumOuterLaw.full X (reward γ f h L K v q X) w x (x+tileWidth h L)
        y h τ (PressureIntegral.radius f y) α p a σ d L ξ = tab ∧
      tab.τ = τ ∧ tab.g = d*√L ∧ ScanTransfer.slope s.mesh τ σ (n*h*a) (n*u) ω.2 =
        (tab.ξ-W tab.τ)/tab.τ ∧
      (X ∈ E → X ∉ G → ω ∉ miss s A →
        ScanActual.Tests s A ω α r b z ε ∧
        ∀ B, Trial w x (x+tileWidth h L) 1 (marked α p X (reward γ f h L K v q X)) B →
          SlopeSumOuterApply.Detailed X B y h τ (PressureIntegral.radius f y) η α p a σ d L
            tab W (H*log L))

theorem join {s : ScanPooled.Setup f F y h τ σ κ c₀ L n}
    (hs : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (hq : q ∈ Icc 0 (c*log L))
    (hp : p = ScanBlocks.threshold L z 0) (hl : 0 < l) (hfy : l ≤ ext f y)
    (ht : 0 ≤ τ) (hR : 0 < R) (hy : x ≤ y-3*(R*h)) (hy' : y+h*τ+3*(R*h) ≤ x+tileWidth h L)
    (hη : 0 < η) (hρ : 10*η ≤ PressureIntegral.radius f y)
    (hτ : 10*τ ≤ PressureIntegral.radius f y)
    (hr : r ≤ PressureIntegral.radius f y/2) (hb : 3*PressureIntegral.radius f y ≤ b)
    (he : |ε| ≤ 1) (hready : ∀ X ∈ E, SlopeSumOuterReady.Ready f X α γ w h L K p x l R c η H)
    (htest : ∀ {A : Finset (Fin n)} {P : Measure (Input A.card)}, Coupled s A P →
      ∀ᵐ ω ∂joint f y h τ A P, readout f y h τ A ω ∉ G → ω ∉ miss s A →
        ScanActual.Tests s A ω α r b z ε ∧ OuterEmpty.Tests s A ω α r b z ε) :
    Joined s α γ w K p z x v q r b H η |ε| E G := by
  subst p
  intro A P k
  have hh := hs.safe.small.1
  obtain ⟨T,hT,heq⟩ := SlopeSumOuterLaw.params (ρ := PressureIntegral.radius f y) k hs hk
    (by linarith only [hy,mul_pos hR hh]) (by linarith only [hy',mul_pos hR hh])
    (hl.trans_le hfy) (by linarith only [hη,hρ]) q
  refine ⟨T,hT,?_⟩
  filter_upwards [heq,htest k] with ω hω ht'
  intro X W a d u ξ tab
  refine ⟨hω.1,hω.2.1,hω.2.2.1,hω.2.2.2,fun hX hG hmiss => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht' hG hmiss
  constructor
  · intro o t i j ho ht hi hj h₀ h₁' h₂ h₃ cost
    have h := h₁ o t i j ho ht hi hj h₀ h₁' h₂ h₃ cost
    exact ⟨fun s => (h.empty s).trans (le_abs_self _),
      fun s d hd => (h.marked s d hd).trans (le_abs_self _)⟩
  intro B hfit
  unfold tab
  rw [← hω.1]
  refine hready X hX v hs.tilt q hq B hfit y τ ht hy hy' hρ hτ r b d σ a ξ |ε|
    hr hb hfy ⟨abs_nonneg _,he⟩ W ?_
  intro i j hi hj h₀ h₁' h₃ h₄ cost t ht₁ ht₂ ht₃ u hu
  exact (h₂ i j hi hj h₀ h₁' h₃ h₄ cost t ht₁ ht₂ ht₃ u hu).trans (le_abs_self _)


/-- The exception G is for this scan window only. Its probability is
bounded on the original sample space, independently of all prices q,
tilts v and selectors tested on that window. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hk : 0 ≤ K) (hc : 0 < c) (hR : 0 < R)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (H : Retained f S α γ U N A W V K I T c δ R M J)
    (O : Observed f S l U N A W V I) (hβ : 0 < β) (hm : 0 ≤ m)
    (ht : 0 < τ) (hr : 0 < r) (hb : 0 ≤ b) :
    ∃ C > (0:ℝ), ∃ κ c₀ J₀ : ℝ, 0 ≤ κ ∧ 0 < c₀ ∧ 1 ≤ J₀ ∧ ∃ err : ℕ → ℝ,
      Tendsto err atTop (𝓝 0) ∧ (∀ i, 0 ≤ err i) ∧
      ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      ∀ (y σ : ℝ) (F : ℝ → ℝ), ScanActual.Smooth f F y (W i) τ σ l U m b β →
      x ≤ y-3*(R*W i) → y+W i*τ+3*(R*W i) ≤ x+tileWidth (W i) (V i) →
      10*η ≤ PressureIntegral.radius f y → 10*τ ≤ PressureIntegral.radius f y →
      r ≤ PressureIntegral.radius f y/2 → 3*PressureIntegral.radius f y ≤ b →
      ∃ (s : ScanPooled.Setup f F y (W i) τ σ κ c₀ (V i) (N i))
        (G : Set (Fin (N i) → ℝ)), MeasurableSet G ∧
        (ScanPooled.data f (N i)).real G ≤ J₀/(V i)^6 ∧
        ∀ v, |v| ≤ 1 → ∀ q ∈ Icc 0 (c*U^α*log (V i)),
          Joined s α γ (A i) K (Z i) (LocateProbe.offset Z V i) x v q r b C η (err i) (I i x) G := by
  obtain ⟨C,hC,hready⟩ := SlopeSumOuterReady.uniform reg hf P ha hg hk hc hR hp ho H O
  obtain ⟨κ,c₀,J₀,hκ,hc₀,hJ₀,e,he,hscan⟩ := OuterEmpty.uniform reg hβ
    (LocateProbe.shift reg.level hp) ht P.pos hm hb ha hr U
  obtain ⟨k,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  have herr : Tendsto (fun i => |e i|) atTop (𝓝 0) := by simpa using he.abs
  refine ⟨C,hC,κ,c₀,J₀,hκ,hc₀,hJ₀,_,herr,fun i => abs_nonneg _,?_⟩
  intro η hη
  filter_upwards [hready η hη,hscan,herr.eventually (gt_mem_nhds zero_lt_one),
    h₀,SlopeSumBounds.bounded reg P ha hg,SlopeSumCriterion.near reg.level hp]
    with i hready' hscan' he' hsafe hbnd hz x hx y σ F sm hy hy' hρ hτ hr' hb'
  obtain ⟨s,G,hG,hμ,hjoint⟩ := hscan' hf sm
  refine ⟨s,G,hG,hμ,fun v hv q hq => ?_⟩
  have hw := hready' x hx
  obtain ⟨d,hd,hx₁,hx₂⟩ := hx
  have site := site_at hsafe.1 hsafe.2.1 hsafe.2.2 P hbnd hd hx₁ hx₂ hz hv
  have hfy := sm.lower y ⟨le_rfl,le_add_of_nonneg_right (mul_pos site.safe.small.1 ht).le⟩
  refine join site hk hq ?_ P.pos hfy ht.le hR hy hy' hη hρ hτ hr' hb' he'.le hw hjoint
  unfold ScanBlocks.threshold LocateProbe.offset LossProbe.center
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterJoint
