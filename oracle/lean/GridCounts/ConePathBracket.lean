module
public import GridCounts.ConeWeak
import Mathlib.Tactic

/-! # Transfer a functional limit through a pathwise comparison

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A value of the new
path lies between two nearby values of the old one up to a small error.
On each open set use uniform continuity of each possible limiting path.
This avoids any union bound over the observation grid.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

/-- The two comparison times may depend on the path and the query time. -/
def bracketed (δ : ℝ) (f g : unitInterval → ℝ) : Prop :=
  ∀ t, ∃ s r : unitInterval, dist s t ≤ δ ∧ dist r t ≤ δ ∧
    f s - δ ≤ g t ∧ g t ≤ f r + δ

theorem bracketed.trans {δ ε : ℝ} {f g k : unitInterval → ℝ}
    (h : bracketed δ f g) (h' : bracketed ε g k) : bracketed (δ+ε) f k := by
  intro t
  obtain ⟨v,w,hv,hw,h1,h2⟩ := h' t
  obtain ⟨s,_,hs,_,hl,_⟩ := h v
  obtain ⟨_,r,_,hr,_,hu⟩ := h w
  exact ⟨s,r,(dist_triangle s v t).trans (add_le_add hs hv),
    (dist_triangle r w t).trans (add_le_add hr hw),by linarith,by linarith⟩

private theorem bracketed_open {G : Set Path} (hG : IsOpen G) {f : Path} (hf : f ∈ G) :
    ∃ δ > 0, ∀ g k : Path, dist g f < δ → bracketed δ g k → k ∈ G := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hG f hf
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/4) (by positivity)
  let δ := min (ε/4) (η/2)
  have hd : δ ≤ ε/4 := min_le_left _ _
  have hd' : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨δ,lt_min (by positivity) (by positivity),?_⟩
  intro g k hg hk
  apply hball
  refine Metric.mem_ball.mpr (lt_of_le_of_lt ?_ (by linarith : 3*ε/4 < ε))
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have near (s : unitInterval) (hs : dist s t ≤ δ) : |g s-f t| < ε/2 := by
    rw [← Real.dist_eq]
    linarith only [dist_triangle (g s) (f s) (f t),he (hs.trans_lt hd'),
      (ContinuousMap.dist_apply_le_dist s).trans_lt hg, hd]
  obtain ⟨s,r,hs,hr,hl,hu⟩ := hk t
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [abs_lt.mp (near s hs),abs_lt.mp (near r hr)]

theorem bracketed_limit {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → ProbabilityMeasure Ω}
    {X Y : ℕ → Ω → Path} {μ : ProbabilityMeasure Path}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (h : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 μ))
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ ω, bracketed δ (X n ω) (Y n ω)) :
    Tendsto (fun n => (P n).map (Y n)) atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  let A := fun n : ℕ => interior {g : Path | ∀ m ≥ n, ∀ ω, X m ω = g → Y m ω ∈ G}
  have mono : Monotone A := fun i j hij => interior_mono
    (fun _ hf m hm => hf m (hij.trans hm))
  have sub : G ⊆ ⋃ n, A n := by
    intro f hf
    obtain ⟨δ,hd,ho⟩ := bracketed_open hG hf
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hb δ hd)
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (Metric.ball_mem_nhds f hd) ?_
    rintro _ hg m hm ω rfl
    exact ho _ _ hg (hn m hm ω)
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  refine iSup_le fun n => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (show IsOpen (A n) from isOpen_interior)).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hx m) isOpen_interior.measurableSet,
    Measure.map_apply (hy m) hG.measurableSet]
  exact measure_mono fun ω hω => (interior_subset (show X m ω ∈ A n from hω)) m hm ω rfl

end OracleCount.GridCone
