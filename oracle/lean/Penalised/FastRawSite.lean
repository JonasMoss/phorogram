module
public import Penalised.FastEventSharp
public import Penalised.FastEventRaw
import Mathlib.Tactic

/-! Sharp tile probabilities and a simultaneous geometric guarantee for
all one-unit fits. The geometric exception is measurable on the original
sample space and independent of the choice among those fits. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawSite
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventApply EventMeas ScanPooled ScanBlocks EventTile EventCoeff

/-- Only the existence of a successful site is needed to recover raw
counts from events, independently of the geometry parameters. -/
def Good {n : ℕ} (X : Fin n → ℝ) (D : Bins) (w y h τ L α z : ℝ) : Prop :=
  ∃ f g ρ v η δ B p q b U M P C, OuterTile.Site f g X D w y h τ ρ α z v L η δ B p q b U M P C

section Pointwise
variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ}
  {w y h τ ρ α z v L η δ B p q b U M P C : ℝ}

theorem Good.of_site (hs : OuterTile.Site f g X D w y h τ ρ α z v L η δ B p q b U M P C) :
    Good X D w y h τ L α z :=
  ⟨f,g,ρ,v,η,δ,B,p,q,b,U,M,P,C,hs⟩

theorem Good.count (hg : Good X D w y h τ L α z) {I : Set ℝ} (hi : I ⊆ Icc 0 τ)
    (mark : Bool) :
    (EventRaw.bins D (h/L^6) mark y h I).card ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hg
  exact EventRaw.count hs hi

theorem Good.card_eq {fit : (Fin n → ℝ) → Bins} (hg : Good X (fit X) w y h τ L α z)
    {I : Set ℝ} (hi : I ⊆ Icc 0 τ) (mark : Bool) :
    ((EventRaw.bins (fit X) (h/L^6) mark y h I).card:ℝ) =
      (EventRaw.event fit (h/L^6) mark y h I).indicator (fun _ => (1:ℝ)) X := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hg
  exact EventRaw.card_eq hs hi rfl

/-- Geometry at the specified spacing and reference density. The window,
the spacing and the exception are fixed before choosing the fit. -/
def Geometry (f : ℝ → ℝ) (n : ℕ) (w y h τ ρ α z L η p q b U C : ℝ) : Prop :=
  ∃ δ B Q P : ℝ, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (data f n).real E ≤ C/L^6 ∧
    ∀ X ∉ E, ∀ D, NearMax w 1 (criterion α z X) D →
      OuterTile.Site (ext f) (OuterJoint.gradient f) X D w y h τ ρ α z (ext f y) L η δ B p q b U Q P C

theorem Geometry.good (hg : Geometry f n w y h τ ρ α z L η p q b U C) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (data f n).real E ≤ C/L^6 ∧
      ∀ X ∉ E, ∀ D, NearMax w 1 (criterion α z X) D → Good X D w y h τ L α z := by
  obtain ⟨_,_,_,_,E,hm,hp,hs⟩ := hg
  exact ⟨E,hm,hp,fun X hx D hd => Good.of_site (hs X hx D hd)⟩

theorem Geometry.fit {fit : (Fin n → ℝ) → Bins} (hg : Geometry f n w y h τ ρ α z L η p q b U C)
    (hfit : ∀ᵐ X ∂data f n, NearMax w 1 (criterion α z X) (fit X)) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (data f n).real E ≤ C/L^6 ∧
      ∀ᵐ X ∂data f n, X ∉ E → Good X (fit X) w y h τ L α z := by
  obtain ⟨E,hm,hp,hs⟩ := hg.good
  exact ⟨E,hm,hp,hfit.mono fun X hx he => hs X he (fit X) hx⟩

end Pointwise

variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f : ℝ → ℝ}
  {α b U s T M β R η τ d γ tol : ℝ}

/-- Joint geometric and probabilistic estimates. The larger buffers
cover both applications. The constants C and D are respectively the
geometric exception coefficient and the additive error coefficient. -/
theorem uniform (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hd : 0 < d) (htol : 0 < tol) (hγ : tol < γ) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ D > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → d ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(P+η)*Y i → y+τ*Y i+(P+η)*Y i ≤ q →
      p ≤ y-(3*R)*Y i → y+(3*R)*Y i ≤ q →
      Geometry f (N i) (W i) y (Y i) τ ρ α (ScanBlocks.threshold (V i) (x i) 0)
        (V i) η p q b U C ∧
      ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (tol*b^α) γ
          (kappa ρ - 6*cStar*η) (kappa ρ + 6*cStar*η) D o := by
  obtain ⟨B₁,hB₁,P₁,hP₁,hsharp⟩ :=
    EventSharp.uniform reg hx hz ha hb hu hs hf hfu hT hM hβ hR hη ht hd htol hγ
  obtain ⟨hprice,hwin⟩ := OuterJoint.prices reg hz (hx.eventually (eventually_ge_atTop 0))
  obtain ⟨B₂,_,P₂,_,hgeo⟩ :=
    OuterUniform.uniform reg hprice ha hb hu hs hf.dens hfu hT hM hβ hR hη
  refine ⟨max B₁ B₂,hB₁.trans (le_max_left ..),max P₁ P₂,hP₁.trans_le (le_max_left ..),fun K hK => ?_⟩
  obtain ⟨D,hD,hbound⟩ := hsharp K hK
  obtain ⟨δ,_,C,hC,Q,hsite⟩ := hgeo K hK
  refine ⟨D,hD,C,hC,?_⟩
  filter_upwards [hsite,hbound,hwin,reg.pos] with i hg he hz' hi p q y σ ρ F
    hp hq hk hst sm st hη' hρ heq ht' hdd hl₁ hr₁ hl₂ hr₂ hl₃ hr₃
  have left {A : ℝ} (h : A ≤ max B₁ B₂) : p ≤ y-32*(A*Y i) :=
    hl₁.trans (by gcongr)
  have right {A : ℝ} (h : A ≤ max B₁ B₂) : y+Y i*τ+32*(A*Y i) ≤ q :=
    le_trans (by gcongr) hr₁
  have before {A : ℝ} (h : A ≤ max P₁ P₂) : p ≤ y-(A+η)*Y i :=
    hl₂.trans (by gcongr)
  have after {A : ℝ} (h : A ≤ max P₁ P₂) : y+τ*Y i+(A+η)*Y i ≤ q :=
    le_trans (by gcongr) hr₂
  refine ⟨?_,he hp hq hk hst sm st hη' hρ heq ht' hdd
    (left (le_max_left ..)) (right (le_max_left ..)) (before (le_max_left ..))
    (after (le_max_left ..)) hl₃ hr₃⟩
  obtain ⟨E,hE,hμ,hgood⟩ := hg p q hp (sm.base.1.trans sm.base.2) hq hk hst sm.lip
  rw [hf.law_ext] at hμ
  exact ⟨δ,B₂,Q,P₂,E,hE,hμ,fun X hX _ hfit =>
    hgood X hX hz' le_rfl hfit sm hη' hρ heq ht.le ht'
      (left (le_max_right ..)) (right (le_max_right ..)) (before (le_max_right ..))
      (after (le_max_right ..))⟩

end OracleCount.Penalised.Extreme.Fast.RawSite
