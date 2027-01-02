module
public import Penalised.FastOuterUniform
public import Penalised.FastOuterLaw
import Mathlib.Tactic

/-! Exterior competition on the conditional experiment. One sample
exception is charged per tile. The same two motions, score error and
exterior table serve all the one-unit fits of the observed sample. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterJoint
open Filter Topology Set Real MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open ScanSlice ScanPhysical ScanHungarian ScanPooled ScanWinShift ScanBlocks
open OuterTile OuterTable OuterCompare

variable {n : ℕ} {f F : ℝ → ℝ} {A : Finset (Fin n)} {P : Measure (Input A.card)}
  {w y h τ ρ σ α x L κ c r R ε η δ B p q b U Q H C : ℝ}

abbrev gradient (f : ℝ → ℝ) := (Ioc (0:ℝ) 1).indicator (deriv f)

def LocalFit (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins)
    (w y h τ ρ α x L η δ B p q b U Q H C : ℝ) :=
  Site (ext f) (gradient f) X D w y h τ ρ α (ScanBlocks.threshold L x 0)
    (ext f y) L η δ B p q b U Q H C

/-- For each admissible count and label slice, the table can be
chosen on exterior data. The observable has the original conditional
law. The motion pair has independent coordinates and retains the
mass of the slice. -/
def Joined (s : ScanPooled.Setup f F y h τ σ κ c L n)
    (w ρ α x r R ε η δ B p q b U Q H C : ℝ) (E : Set (Fin n → ℝ)) :=
  ∀ (A : Finset (Fin n)) (P : Measure (Input A.card)), Coupled s A P →
    ∃ T : Outside A → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
    ∀ᵐ ω ∂joint f y h τ A P,
      let X := readout f y h τ A ω
      let W := (ScanTransfer.pair s.mesh τ ω.2).1
      let v := ext f y
      let a := |F y|/√v
      let z := ScanBlocks.threshold L x 0
      let ξ := ScanTransfer.fluct A.card σ (n*h*v)
        (n*ScanDensityClock.mass (ext f) y h τ)
      full X w y h τ ρ α z v σ a L ξ = T ω.1 ∧
      (X ∉ E → ω ∉ miss s A →
        ScanActual.Tests s A ω α r R x ε ∧ Uniform X w y h τ ρ α z v σ a L ξ ε W ∧
        ∀ D, NearMax w 1 (criterion α z X) D →
          LocalFit f X D w y h τ ρ α x L η δ B p q b U Q H C ∧
          loss α v U C L ε ≤ OuterUniform.factor α b U C * log L ∧
          Compared D (h/L^6) y h (T ω.1) W (loss α v U C L ε))

theorem join {s : ScanPooled.Setup f F y h τ σ κ c L n}
    {E : Set (Fin n → ℝ)} (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ α)
    (hb : 0 < b) (hu : b ≤ U) (hfy : b ≤ ext f y) (hρ : 0 ≤ ρ)
    (hr : r ≤ ρ/2) (hR : 3*ρ ≤ R) (he : |ε| ≤ 1)
    (hlocal : ∀ X ∉ E, ∀ D, NearMax w 1 (criterion α (ScanBlocks.threshold L x 0) X) D →
      LocalFit f X D w y h τ ρ α x L η δ B p q b U Q H C)
    (htest : ∀ {A : Finset (Fin n)} {P : Measure (Input A.card)}, Coupled s A P →
      ∀ᵐ ω ∂joint f y h τ A P, readout f y h τ A ω ∉ E → ω ∉ miss s A →
        ScanActual.Tests s A ω α r R x ε ∧ OuterEmpty.Tests s A ω α r R x ε) :
    Joined s w ρ α x r R |ε| η δ B p q b U Q H C E := by
  intro A P k
  obtain ⟨T,hT,heq⟩ := OuterLaw.params k hw hw' ha hρ x
  refine ⟨T,hT,?_⟩
  filter_upwards [heq,htest k] with ω hω ht
  intro X W v a z ξ
  refine ⟨hω.1,fun hX hm => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht hX hm
  have hU : Uniform X w y h τ ρ α z v σ a L ξ |ε| W := fun A B F hf t hmem =>
    (h₂.toUniform hr hR w A B F hf t hmem).trans (le_abs_self _)
  refine ⟨?_,hU,fun D hD => ?_⟩
  · intro o T l u ho ht hl hu h₀ h₁' h₂ h₃ cost
    have h := h₁ o T l u ho ht hl hu h₀ h₁' h₂ h₃ cost
    exact ⟨fun t => (h.empty t).trans (le_abs_self _),
      fun t d hd => (h.marked t d hd).trans (le_abs_self _)⟩
  have hfit := hlocal X hX D hD
  unfold LocalFit at hfit
  refine ⟨hfit,OuterUniform.loss_le ha hb hu hfy (OuterDelete.log_ge hfit.setup) he,?_⟩
  rw [← hω.1]
  exact hfit.comparison (abs_nonneg _) hU

variable {N : ℕ → ℕ} {V Y W Z : ℕ → ℝ} {s T M β : ℝ}

theorem prices (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => Z i / V i) atTop (𝓝 0))
    (hz' : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (fun i => (ScanBlocks.threshold (V i) (Z i) 0 - V i) / V i) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ScanBlocks.threshold (V i) (Z i) 0 ∈ Icc (V i) (2*V i) := by
  have ht := ScanBlocks.threshold_ratio reg.level hz 0
  constructor
  · have h := ht.sub_const 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_div,div_self hi.ne']
  filter_upwards [reg.level.eventually (eventually_ge_atTop 1),hz',
    ShapeSpacing.price reg.level ht] with i hi hx hh
  exact ⟨by unfold ScanBlocks.threshold; linarith only [log_nonneg hi,hx],hh.2⟩

/-- Uniformly over buffered smooth tiles and eventually nonnegative
offsets x=o(L). The scan event and the geometric exception are combined
on the original sample space, before any conditioning. -/
theorem uniform (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => Z i / V i) atTop (𝓝 0)) (hz' : ∀ᶠ i in atTop, 0 ≤ Z i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hr : 0 < r) :
    ∃ κ c J : ℝ, 0 ≤ κ ∧ 0 < c ∧ 1 ≤ J ∧ ∃ err : ℕ → ℝ,
    Tendsto err atTop (𝓝 0) ∧ (∀ i, 0 ≤ err i) ∧
    ∃ B, 1 ≤ B ∧ ∃ H > (0:ℝ), ∀ K : ℝ, 0 ≤ K →
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ Q : ℝ,
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → r ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(H+η)*Y i → y+τ*Y i+(H+η)*Y i ≤ q →
      ∃ (s₀ : ScanPooled.Setup f F y (Y i) τ σ κ c (V i) (N i))
        (E : Set (Fin (N i) → ℝ)), MeasurableSet E ∧
        (data f (N i)).real E ≤ (C+J)/(V i)^6 ∧
        Joined s₀ (W i) ρ α (Z i) r (3*R) (err i) η δ B p q b U Q H C E := by
  obtain ⟨hprice,hwin⟩ := prices reg hz hz'
  obtain ⟨B,hB,H,hH,hgeo⟩ := OuterUniform.uniform reg hprice ha hb hu hs
    hf.dens hfu hT hM hβ hR hη
  obtain ⟨κ,c,J,hκ,hc,hJ,e,he,hscan⟩ := OuterEmpty.uniform reg hβ hz ht hb hM
    (show 0 ≤ 3*R by positivity) ha hr U
  have herr : Tendsto (fun i => |e i|) atTop (𝓝 0) := by simpa using he.abs
  refine ⟨κ,c,J,hκ,hc,hJ,_,herr,fun i => abs_nonneg _,B,hB,H,hH,fun K hK => ?_⟩
  obtain ⟨δ,hδ,C,hC,Q,hsite⟩ := hgeo K hK
  refine ⟨δ,hδ,C,hC,Q,?_⟩
  filter_upwards [hsite,hscan,hwin,reg.pos_w,herr.eventually (gt_mem_nhds zero_lt_one),
    ShapeSpacing.widths reg 0 zero_lt_one,reg.h_zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hsite' hscan' hprice' hw he' hwidth hy p q y σ ρ F hp hq hk hst sm hcoup
      hρ hρ' heq ht' hr' hl₁ hr₁ hl₂ hr₂
  obtain ⟨s₀,E,hE,hμ,happrox⟩ := hscan' hf hcoup
  obtain ⟨G,hG,hν,hgood⟩ := hsite' p q hp (sm.base.1.trans sm.base.2) hq hk hst sm.lip
  rw [hf.law_ext] at hν
  have := hf.prob
  refine ⟨s₀,G ∪ E,hG.union hE,(measureReal_union_le G E).trans ?_,?_⟩
  · rw [add_div]
    exact add_le_add hν hμ
  have hwidth' : W i ≤ Y i := by simpa using hwidth.1
  refine join (R := 3*R) hw (hwidth'.trans hy.le) ha hb hu sm.pos (by linarith only [hρ,hη]) hr'
    (by linarith only [hρ']) he'.le ?_ ?_
  · intro X hX D hfit
    exact hgood X (fun h => hX (.inl h)) hprice' le_rfl hfit sm hρ hρ' heq ht.le ht'
      hl₁ hr₁ hl₂ hr₂
  intro A P k
  filter_upwards [happrox k] with ω hω hX hm
  exact hω (fun h => hX (.inr h)) hm

end OracleCount.Penalised.Extreme.Fast.OuterJoint
