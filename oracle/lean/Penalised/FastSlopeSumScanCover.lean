module
public import Penalised.FastSlopeSumScanBridge
public import Penalised.FastSlopeSumScanWitness
public import Penalised.FastSlopeSumScanPool
import Mathlib.Tactic

/-! Both directions of the coupled marked scan for the original tilted selectors. See oracle/notes/rare-exterior.md, Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCover
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumCapMean SlopeSumSelector
  GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled ScanWinShift
  SlopeSumOuterJoint SlopeSumScanPool PressureIntegral
open scoped Classical

variable {n k : ℕ} {f F : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J η ε H b r τ σ κ c₀ y x p h w L q z β m : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)} {E G : Set (Fin n → ℝ)}
  {fit : (Fin n → ℝ) → Bins} {a₀ hi C B d θ a e tol u Δ ε' x' : ℝ}
  {s : ScanPooled.Setup f F y h τ σ κ c₀ L n}

def Anchors (f : ℝ → ℝ) (X : Fin n → ℝ) (y h σ a L d M H : ℝ) : Prop :=
  ∀ t, d ≤ |t| → |t| ≤ M →
    |ScanObserved.deviation (ScanPower.observed X (ext f y) σ y h) a L t| ≤ H*√(log L)

def Slack (f : ℝ → ℝ) (E : Set (Fin n → ℝ)) (α γ h L K x δ R Δ v tol : ℝ) :=
  (Δ+4*K)/v^α ≤ tol ∨
    ∃ b ε', OuterGain.core L + 1/L^6 ≤ b ∧ (Δ+2*ε')/v^α ≤ tol ∧
      ∀ X ∈ E, SlopeSumOuterTilt.Moves f X γ h L x δ R b ε'

theorem covered (joined : Joined s α γ w K p z x θ q d M B η ε E G)
    (heq : p = ScanBlocks.threshold L z 0)
    (hsite : Site n k f α γ w h L p θ x)
    (hP : Pick (ScanPooled.data f n) f α γ w h L K p θ q x Δ fit) (hΔ : Δ ≤ 1)
    (hk : 0 ≤ K) (hp : p ∈ Icc L (2*L)) (hq : q ∈ Icc 0 (c*log L))
    (hv : l ≤ ext f y) (hl : 0 < l) (hs : Slopes (ext f) l U)
    (ha : a = |F y|/√(ext f y)) (ha₀ : 0 < a₀) (ha' : a₀ ≤ a) (hu : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ PressureIntegral.radius f y/2) (hM : 3*PressureIntegral.radius f y ≤ M)
    (hwidth : w = h*ScanBlocks.width L) (hw : w ≤ d*h) (ht : h/L^6 < d*h)
    (hH : 0 ≤ H) (hH' : OuterNoise.height τ l U 0 M 0 1 ≤ H) (hC : 4*(H+1) ≤ C)
    (hcm : 2*M ≤ C) (hj : J ≤ C)
    (hready : OuterGain.Ready L a₀ d B (2*H) (ScanProxyLimit.bound L hi C d) (ScanMargin.delta L))
    (hvar : ScanProxyLimit.bound L hi C d ∈ Icc 0 e)
    (hε : ε + |z+q/(ext f y)^α-x'| ≤ e)
    (hslack : Slack f E α γ h L K x δ R Δ (ext f y) tol)
    (hgeo : ∀ X ∈ E, SlopeSumRunEvent.Geometry f X α γ w h L K x δ R T c ∧
      Balanced f X α γ w h L K x c J)
    (hanch : ∀ X ∈ E, Anchors f X y h σ a L d M H) :
    Covered s fit (Eᶜ ∪ G) x' B H d e tol (a*(2*PressureIntegral.radius f y-3*η))
      (a*(2*PressureIntegral.radius f y+3*η)) hready.core_pos := by
  subst a
  subst p
  intro I μ k
  obtain ⟨tab,hpar,hdata⟩ := joined I μ k
  refine ⟨tab,hpar,?_⟩
  filter_upwards [hdata,k.sample.quasiMeasurePreserving.ae (ae_restrict_of_ae hP.near)]
    with ω hω hf hX hm he
  have hiX := notMem_compl_iff.mp (fun h => hX (.inl h))
  obtain ⟨test,hsite'⟩ := hω.2.2.2.2 hiX (fun h => hX (.inr h)) hm
  have trial : Trial _ _ _ 1 _ _ := ⟨hf.feasible,fun D hD =>
    (hf.bound D hD).trans (add_le_add le_rfl hΔ)⟩
  have sel := hsite' _ trial
  have src := OuterNoise.coupled k hl hv (OuterNoise.mass_le s hs) hm
    (fun h => he (.inl h)) hH' hC
  have hh := hsite.safe.small.1
  have hL := hready.level.le
  have bal := (hgeo _ hiX).2 _ hp q hq θ hsite.tilt _ trial
  have sep := (hgeo _ hiX).1.2 _ hp q hq θ hsite.tilt _ trial
  refine SlopeSumScanBridge.bridge sel hω.1.symm ⟨src,hanch _ hiX⟩ ha₀ ha' hu hd hh
    hρ hM hcm hH hC ?_ hready hvar.1 ?_ ?_
  · intro l t u r hc
    refine (bal l _ u r hc).trans (mul_le_mul_of_nonneg_right hj ?_)
    have hlog := log_nonneg hL
    have hL₀ := zero_lt_one.trans_le hL
    positivity
  · exact fun t ht hend => EventRamp.increment (fun hx => he (.inr hx))
      hready.margin.le ht.1 hend le_rfl
  intro o ho hend t ht' l u r cut
  have hτ : o+OuterGain.core L ≤ τ := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans hend
  have reg := (sel.selected t ⟨ho.trans ht'.1,ht'.2.trans hτ⟩ l u r cut).1
  have hmid := bal l _ u r cut
  have source : OuterNoise.Source _ _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨src,hanch _ hiX⟩
  have htests := OuterLocal.of_actual test
  rcases hslack with hs'|⟨b,ε',htiny,htol,hmoves⟩
  · exact SlopeSumScanWitness.coarse hf source htests hsite.left hsite.right hh hL
      hsite.safe.width hwidth hw (hl.trans_le hv) hk (ha₀.le.trans ha') hu hd hρ hM hcm
      hH hC hj ho hready.duration_le hend ht' cut reg hmid hε hvar.2 ht hsite.tilt hs'
  exact SlopeSumScanWitness.fine hf source htests hsite.left hsite.right hh hL
    hsite.safe.width hwidth hw (hl.trans_le hv) hk (ha₀.le.trans ha') hu hd hρ hM hcm
    hH hC hj ho hready.duration_le hend ht' cut reg hmid hε hvar.2 sep (hmoves _ hiX)
    htiny hsite.tilt htol

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCover
