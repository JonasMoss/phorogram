module
public import GridCounts.StableVisitCenters
public import GridCounts.StableVisitTransferSum
import Mathlib.Tactic

/-! # Comparing probabilities under simultaneous strip exchanges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Outside heights determine both centers at each site. Eligibility of
an exchange at the source may depend on the entire sample, through
the selected paths. No optimizer is required at the destination.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


structure VisitScheme (k : ℕ) where
  sites : Set (Fin k)
  left : (Fin k → ℝ) → Fin k → ℝ
  right : (Fin k → ℝ) → Fin k → ℝ
  left_m : Measurable left
  right_m : Measurable right
  fixed : ∀ v w, (∀ i ∉ sites, v i = w i) → left v = left w ∧ right v = right w

variable {k : ℕ} {D u K J H κ : ℝ} {S : VisitScheme k}

def VisitScheme.swap (S : VisitScheme k) (D : ℝ) :=
  visitLift (visitExchange S.sites (2*D^2) S.left S.right)

theorem VisitScheme.preserving (S : VisitScheme k) (D : ℝ) :
    MeasurePreserving (S.swap D) volume volume :=
  visitLift_preserving (visitExchange_preserving _ S.left_m S.right_m S.fixed)

theorem VisitScheme.involutive (S : VisitScheme k) (D : ℝ) :
    Function.Involutive (S.swap D) :=
  visitLift_involutive (visitExchange_involutive _ S.fixed)

def VisitScheme.fits (S : VisitScheme k) (u D K J H κ : ℝ) (v : Fin k → ℝ) : Prop :=
  ∃ (p : Path × Path) (b : ℝ) (P r : ℕ) (x y : ℕ → ℝ) (j m : ℕ) (L : Finset ℕ) (C : ℝ),
    lineSteps k 0 u p = v ∧ (L.card:ℝ)*C ≤ J ∧
    (∀ i ∈ L, visitReady u b P r (linePath p) D K C H κ x j y m i) ∧
    visitAlignedMany u b P r (linePath p) x j y m L S.sites
      (S.left (visitHeights v)) (S.right (visitHeights v))

theorem VisitScheme.density {v : Fin k → ℝ} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (h : S.fits u D K J H κ v) :
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp (4*J*κ*(H+κ)) * normalDensity 0 (fun _ => u.toNNReal) (S.swap D v) := by
  obtain ⟨p,b,P,r,x,y,j,m,L,C,rfl,hL,hr,ha⟩ := h
  exact visit_many_exchange hr hL hu hκ hH ha

theorem visit_exchange_probability {E : Set (Fin k → ℝ)} (hu : 0 < u)
    (hκ : 0 < κ) (hH : 0 < H) (hE : MeasurableSet E)
    (h : ∀ v ∈ E, S.fits u D K J H κ v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real E ≤ exp (4*J*κ*(H+κ)) * μ.real (S.swap D '' E) := by
  have hf := S.preserving D
  have he : S.swap D '' E = S.swap D ⁻¹' E := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [Set.mem_preimage,S.involutive D w] using hw
    exact fun hv => ⟨_,hv,S.involutive D v⟩
  exact visit_transfer hu hf hE (he.symm ▸ hE.preimage hf.measurable) (Set.mapsTo_image _ _)
    (fun v hv => VisitScheme.density hu hκ hH (h v hv))

theorem visit_exchange_selection {ι : Type*} [Fintype ι] {T : ι → VisitScheme k}
    {E : ι → Set (Fin k → ℝ)} {M : ℝ} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : ∀ i, MeasurableSet (E i)) (h : ∀ i, ∀ v ∈ E i, (T i).fits u D K J H κ v)
    (hm : ∀ w, ((univ.filter fun i => (T i).swap D w ∈ E i).card:ℝ) ≤ M) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ i, E i) ≤ exp (4*J*κ*(H+κ)) * M * μ.real (⋃ i, (T i).swap D ⁻¹' E i) := by
  refine visit_transfer_multiplicity hu (fun i => (T i).preserving D) hE
    (fun i => (hE i).preimage ((T i).preserving D).measurable) ?_
    (fun i v hv => VisitScheme.density hu hκ hH (h i v hv)) hm
  intro i v hv
  simpa only [Set.mem_preimage,(T i).involutive D v] using hv

end OracleCount.GridCone
