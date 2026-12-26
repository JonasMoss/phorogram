module
public import Penalised.FastScanWinShift
public import Penalised.FastScanMove
import Mathlib.Tactic

/-! Deterministic exposure for one tile. The selected cut and anchor
may depend on data hidden by the reveal. The exposed event itself only
uses the exterior, minimum, endpoint and time of that minimum. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanExposure
open Real Set MeasureTheory ScanWinShift ScanReveal ScanEnvelope ScanMove
open OracleCount.Penalised.Local hiding value

variable {Ξ Ω ι : Type*} {D : Ξ → Table} {i : Ξ} {d : Table} {W : Path}
  {o T b δ ε r H A R η t k L V : ℝ} {a : Anchor} {C : Set ℝ}

/-- At the minimum, the same anchor remains competitive against all
exterior rivals. No maximisation over anchors is needed. -/
theorem near_at_min (hT : 0 < T) (ht : t ∈ Icc o (o+T))
    (ha : a ∈ d.anchors) (hk : 0 ≤ k)
    (hsel : ∀ y ∈ rivals d W ∅, y ≤ value d W t a + R)
    (hc : ∀ s ∈ Icc o (o+T), |value d W s a - value d W t a + k*(W s-W t)| ≤ η)
    (hε : R+η ≤ ε) :
    near d W C (loc hT o W) ε := by
  have hm := value_at_min (P := fun s => value d W s a) (W := W) hT o ht hk hc
  intro ζ hζ
  refine ⟨a,ha,fun y hy => ?_⟩
  have hy' : y ∈ rivals d W ∅ := by
    rcases hy with hs|⟨s,hs,_,h⟩
    · exact .inl hs
    exact .inr ⟨s,hs,notMem_empty _,h⟩
  linarith [hsel y hy']

/-- A cut in the core exposes the enclosing open cell. Margin
increments and trend are required only at the indicated locations. -/
theorem to_revealed (hT : 0 < T) (ho : 0 ≤ o) (hb : 0 < b)
    (hτ : o+b+T+b ≤ (D i).τ)
    (hg : 2*ε < δ * ((D i).g*(2*r)-4*H/r))
    (hinc : |W (o+b)-W o| ≤ A ∧ |W (o+b+T+b)-W (o+b+T)| ≤ A)
    (htrend : trend (D i) W (loc hT (o+b) W) r H)
    (ht : t ∈ Icc (o+b) (o+b+T)) (ha : a ∈ (D i).anchors) (hk : 0 ≤ k)
    (hsel : ∀ y ∈ rivals (D i) W ∅, y ≤ value (D i) W t a + R)
    (hc : ∀ s ∈ Icc (o+b) (o+b+T),
      |value (D i) W s a - value (D i) W t a + k*(W s-W t)| ≤ η)
    (hε : R+η ≤ ε) :
    (i,seen hT (o+b) W) ∈ revealed D o T b δ ε r H A :=
  (revealed_iff hT ho hb i W).mpr
    ⟨hτ,hg,hinc,htrend,near_at_min hT ht ha hk hsel hc hε⟩

theorem good_of_ends (hT : 0 < T)
    (hl : √L * (W o - W (loc hT o W)) ≤ V)
    (hr : √L * (W (o+T) - W (loc hT o W)) ≤ V) :
    good T L V (seen hT o W).2 := by
  have hm := (minimum hT o W).1
  unfold loc at hm
  refine ⟨⟨by linarith [hm.1],by linarith [hm.2]⟩,?_⟩
  rw [scaled_norm,mul_max_of_nonneg _ _ (sqrt_nonneg _)]
  exact max_le hl hr

/-- Upper exposure event including the endpoint conditions for the
conditional scan. No selection or coupling condition enters this set. -/
def upper (D : Ξ → Table) (o T b δ ε r H A L V : ℝ) : Set (Ξ × View) :=
  revealed D o T b δ ε r H A ∩ {q | good T L V q.2.2}

theorem upper_nullMeas [MeasurableSpace Ξ] {μ : Measure (Ξ × View)}
    (he : NullMeasurableSet (revealed D o T b δ ε r H A) μ) (L V : ℝ) :
    NullMeasurableSet (upper D o T b δ ε r H A L V) μ :=
  he.inter (measurable_snd.snd (good_meas T L V)).nullMeasurableSet

theorem to_upper (hT : 0 < T) (he : (i,seen hT (o+b) W) ∈ revealed D o T b δ ε r H A)
    (hl : √L * (W (o+b) - W (loc hT (o+b) W)) ≤ V)
    (hr : √L * (W (o+b+T) - W (loc hT (o+b) W)) ≤ V) :
    (i,seen hT (o+b) W) ∈ upper D o T b δ ε r H A L V :=
  ⟨he,good_of_ends hT hl hr⟩

theorem moves (hT : 0 < T) (ho : 0 ≤ o) (hb : 0 < b) (hr : 0 < r) (hδ : 0 ≤ δ)
    (D : Ξ → Table) (ε H A L V : ℝ) :
    ScanTile.Moves b (-δ) A (ScanExternal.base hT (o+b) (upper D o T b δ ε r H A L V))
      (strict D (Ioo o (o+b+T+b)) ε) :=
  moves_base hT ho hb hr hδ inter_subset_left

/-- A strict win beats every selection outside the winning set, with
the same conclusion even at the largest permitted slack. -/
theorem strict_cut (hw : (i,W) ∈ strict D C ε)
    (ht : t ∈ Icc 0 (D i).τ) (ha : a ∈ (D i).anchors)
    (hsel : ∀ y ∈ rivals (D i) W ∅, y ≤ value (D i) W t a + R)
    (hR : R ≤ ε) : t ∈ C := by
  obtain ⟨z,_,hz,a',ha',ζ,hζ,hwin⟩ := hw
  by_contra hn
  have h₁ := hwin _ (.inr ⟨t,ht,hn,a,ha,rfl⟩)
  have h₂ := hsel _ (.inr ⟨z,hz,notMem_empty _,a',ha',rfl⟩)
  linarith

/-- The two alternatives in the global approximation. A collapsed
cut is recorded by its location and anchors, whether marked or empty.
The no-cut case only needs an upper bound on the insertion scores. -/
def competitive (d : Table) (W : Path) (R : ℝ) : Option (ℝ × Anchor) → Prop
  | none => ∀ z ∈ Icc 0 d.τ, ∀ a ∈ d.anchors, value d W z a ≤ d.skip + R
  | some (t,a) => t ∈ Icc 0 d.τ ∧ a ∈ d.anchors ∧
      ∀ y ∈ rivals d W ∅, y ≤ value d W t a + R

/-- In particular a win in an open cell forces selection in its
interior, even if the no-cut option was available. -/
theorem strict_forces {p : Option (ℝ × Anchor)} (hw : (i,W) ∈ strict D C ε)
    (hsel : competitive (D i) W R p) (hR : R ≤ ε) :
    ∃ t ∈ C, ∃ a ∈ (D i).anchors, p = some (t,a) := by
  rcases p with _|⟨t,a⟩
  · exact (strict_not_skip hw fun z hz a ha =>
      (hsel z hz a ha).trans (add_le_add_right hR _)).elim
  exact ⟨t,strict_cut hw hsel.1 hsel.2.1 hsel.2.2 hR,a,hsel.2.1,rfl⟩

/-- The target union in the upper probability bound. Selection may
use all of the data. The same exceptional set G covers every cell. -/
theorem upper_force {f : Ω → Ξ × Path × Path} {cells : ι → Set ℝ}
    {p : Ω → Option (ℝ × Anchor)} {N G : Set Ω} (hR : R ≤ ε)
    (hsel : ∀ ω ∉ G, competitive (D (f ω).1) (f ω).2.1 R (p ω))
    (hN : ∀ ω ∉ G, p ω ≠ none → ω ∈ N) :
    (⋃ j, ScanTile.partialData f ⁻¹' strict D (cells j) ε) ⊆ N ∪ G := by
  intro ω hω
  by_cases hg : ω ∈ G
  · exact .inr hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hω
  obtain ⟨t,_,a,_,hp⟩ := strict_forces (D := D) (i := (f ω).1) (W := (f ω).2.1)
    (C := cells j) hj (hsel ω hg) hR
  exact .inl (hN ω hg (by simp [hp]))

end OracleCount.Penalised.Extreme.Fast.ScanExposure
