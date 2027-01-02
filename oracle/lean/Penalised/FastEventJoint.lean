module
public import Penalised.FastEventPoint
public import Penalised.FastEventBounds
import Mathlib.Tactic

/-! Both selection comparisons on every good label slice. The estimator
can be any one-unit fit almost surely. The original local tolerance
is fixed across the tiles. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventJoint
open Real Set Filter Topology MeasureTheory ScanPooled ScanSlice ScanWinShift
open GeneralPilot HaarRisk EventPoint

variable {n : ℕ} {f F : ℝ → ℝ} {E : Set (Fin n → ℝ)}
  {fit : (Fin n → ℝ) → Bins} {w y h τ ρ σ α x L κ c d R ε η δ B p q b U Q P C : ℝ}
  {Y T M β a₀ hi J H K tol lo up : ℝ} {s : ScanPooled.Setup f F y h τ σ κ c L n}

def Covered (s : ScanPooled.Setup f F y h τ σ κ c L n)
    (fit : (Fin n → ℝ) → Bins) (E : Set (Fin n → ℝ))
    (w α x Z H d e tol localTol lo up : ℝ) (ht : 0 < OuterGain.core L) :=
  ∀ I μ, Coupled s I μ →
    ∃ tab : Outside I → Table, Nonempty (ScanWinMeas.Params tab OuterParams.Param) ∧
    OuterPool.OnSample s I μ E (fun ω =>
      let X := readout f y h τ I ω
      let W := ScanTransfer.pair s.mesh τ ω.2
      Bridge tab ω.1 W.1 W.2 (fit X) y h τ L x Z H d (ScanMargin.delta L)
        (EventRamp.bound L) e tol lo up ht
        (Accurate X (fit X) w y h τ L localTol α (ScanBlocks.threshold L x 0)))

theorem cover
    (joined : OuterJoint.Joined s w ρ α x d (3*R) ε η δ B p q b U Q P C E)
    (rd : EventBounds.Ready n w h L ε α b U C τ Y T M β d R a₀ hi J H K)
    (hfit : ∀ᵐ X ∂data f n, NearMax w 1 (criterion α (ScanBlocks.threshold L x 0) X) (fit X))
    (sm : ShapeSpacing.Smooth (ext f) F p q y b T M β)
    (hor : σ*F y = |F y|) (hspan : q-p ≤ Y*h)
    (hl : p ≤ y-(3*R)*h) (hr : y+(3*R)*h ≤ q)
    (hρ : ρ ≤ R) (hd : d ≤ ρ/2)
    (ha : a₀ ≤ |F y|/√(ext f y)) (ha' : |F y|/√(ext f y) ≤ hi)
    (htol : 0 ≤ tol)
    (hlo : lo ≤ |F y|/√(ext f y)*(2*ρ-3*η))
    (hup : |F y|/√(ext f y)*(2*ρ+3*η) ≤ up) :
    Covered s fit E w α x (OuterUniform.factor α b U C) H d (EventBounds.allowance ε L hi K d)
      tol (tol*b^α) lo up rd.quartic.core_pos := by
  intro I μ k
  obtain ⟨tab,hpar,hdata⟩ := joined I μ k
  refine ⟨tab,hpar,?_⟩
  filter_upwards [hdata,k.sample.quasiMeasurePreserving.ae (ae_restrict_of_ae hfit)]
    with ω hω hf hX hm he
  obtain ⟨test,unif,hsite⟩ := hω.2 hX hm
  obtain ⟨site,hZ,_⟩ := hsite _ hf
  unfold OuterJoint.LocalFit at site
  have bd := rd.at_sample k site sm hor hspan hl hr hρ hd ha ha' hm (fun h => he (.inl h))
  refine bridge site bd.est bd.source (OuterLocal.of_actual test) unif rd.err bd.slope
    bd.lower bd.upper bd.floor bd.spacing bd.min_width bd.short bd.width bd.radius
    bd.left bd.right bd.unit le_rfl bd.balance bd.diameter bd.nonneg bd.noise
    rd.quartic rd.positive.le hZ (le_max_left ..) (le_max_right ..)
    (EventBounds.tolerance site.setup.power site.setup.pos sm.pos htol) hlo hup ?_ hω.1.symm
  exact fun t ht hend => EventRamp.increment (fun hx => he (.inr hx))
    rd.quartic.margin.le ht.1 hend le_rfl

end OracleCount.Penalised.Extreme.Fast.EventJoint
