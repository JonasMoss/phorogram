import Greedy.Bridge
import Greedy.TrueSite
import Greedy.Clipped

/-!
# The many-start implication in the affine model

The representation assumptions describe the output of the tree generator
and the two finite path optimizations. All count process estimates for
a known target follow from the sampling law.
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot GreedyAffine
  GreedyLimits GreedyGeometry GreedyCoverage GreedyRounding GreedyRisk
  GreedySufficiency GreedyEmpirical GreedyBridge
open scoped Topology
noncomputable section
namespace GreedyMany

/-- An auxiliary separated net of the pool and the grid sites rounded to
that net. The two optimal paths need only have the stated properties
almost surely. -/
structure Comparison (b : ℝ) (n k : ℕ) (p : Params) (F : Forest (Sample n))
    (a : Sample n → ℕ → Site) (right : Sample n → Site)
    (N : Sample n → Net p) (r g : Sample n → ℝ) : Prop where
  cover : ∀ X, ∀ t ∈ F.pool X, ∃ s ∈ (N X).points, |s-t| ≤ p.r
  position : ∀ X, ∀ i < cells n k, (a X i).x = (i:ℝ)*scale n/cells n k
  left : ∀ X, 0 ∈ (N X).points
  fixed : ∀ X, (right X).e = 0 ∧ (right X).err = 0
  recorded : ∀ i < cells n k, Recorded b p (fun X => a X i)
  nearest : ∀ X, ∀ i < cells n k, Nearest p (N X) (a X i)
  paths : ∀ᵐ X ∂sampleLaw (line b) n, Paths n p (N X) (sites n k a right X) (r X) (g X)

/-- One forest and one loss, before choosing any comparison parameters.
The proof allows an arbitrary number of extra candidates. -/
def Representation (b : ℝ) (F : Trees) (L : Loss) (g : Grid) : Prop :=
  ∀ k : ℕ, ∃ Δ : ℝ, 0 < Δ ∧
    ∀ p : Params, p.c = b^2/12 → p.Δ = Δ → p.r < 1 →
    ∃ (a : ∀ n, Sample n → ℕ → Site) (right : ∀ n, Sample n → Site)
      (N : ∀ n, Sample n → Net p), ∀ᶠ n in atTop,
        Comparison b n k p (F n) (a n) (right n) (N n)
          (scaled L n) (scaledGrid g n (cells n k))

variable {b : ℝ} {js : ℕ → List ℕ} {F : Trees} {g : Grid} {C : ℝ} {L : Loss}

theorem Representation.observed (h : Representation b F L g) (hb : 0 ≤ b) (hb' : b ≤ 2) :
    Observed (line b) F (scaled L) (scaledGrid g) := by
  intro k
  obtain ⟨Δ,hΔ,hp⟩ := h k
  refine ⟨b^2/12,Δ,12,by positivity,hΔ,?_⟩
  intro p hc hd hr
  obtain ⟨a,right,N,hi⟩ := hp p hc hd hr
  refine ⟨6*(2+2/p.η),a,right,N,?_⟩
  filter_upwards [eventually_gt_atTop 0,hi] with n hn ht
  exact ⟨ht.cover,ht.position,ht.left,ht.fixed,
    fun i hi => (ht.recorded i hi).observed hb hb' hn,ht.nearest,ht.paths⟩

/-- The cuts are generated against the true slope. The null set can
include ties and observations outside the open support. -/
structure Known (b : ℝ) (js : ℕ → List ℕ) (F : Trees) : Prop where
  grows : ∀ᶠ n in atTop, Grows n (js n) (F n)
  graph : ∀ᶠ n in atTop, TrueGraph b n (F n)
  null : ∀ᶠ n in atTop, (sampleLaw (line b) n).real (F n).bad = 0

theorem Known.windows (h : Known b js F) (hb : 0 < b) (hb' : b ≤ 2) :
    TreeWindows (sampleLaw (line b)) js F := by
  refine tree_windows (A := 6) (D := 1/b) (B := 0) (GreedyAffine.density hb.le hb')
    (by positivity) le_rfl h.grows ?_
  filter_upwards [eventually_gt_atTop 0,h.graph,h.null] with n hn hg hz
  exact ⟨true_path hb hb' hn hg,by rw [hz,zero_div]⟩

/-- Sufficient conditions in the known-target model. No bounds on the
moments of the greedy displacements or the charge are assumed. -/
theorem known (hb : 0 < b) (hb' : b ≤ 2) (laws : Laws (line b) g C)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : Known b js F) (hg : Representation b F L g) (ha : Admissible (line b) L) :
    Conclusion (line b) L C :=
  recovery_one (GreedyAffine.density hb.le hb') laws hs hd h1 (ht.windows hb hb')
    (hg.observed hb.le hb') ha

/-- When the cuts themselves are generated using a pilot, we still need
the window estimate for the tilted path used by the splitter. -/
theorem clipped {P H : Estimator} (hb : 0 < b) (hb' : b ≤ 2) (laws : Laws (line b) g C)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : TreeWindows (sampleLaw (line b)) js F)
    (hg : Representation b F (lossAt (line b) P) g) (ha : Admissible (line b) (lossAt (line b) P))
    (hcmp : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      MemLp (P n X) 2 unitVol ∧ MemLp (H n X) 2 unitVol ∧
      sqDist (H n X) (clippedPilot n X) ≤ sqDist (P n X) (clippedPilot n X) ∧
      oracleLoss (line b) X ≤ sqDist (H n X) (line b))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (lossAt (line b) H n) (sampleLaw (line b) n)) :
    Conclusion (line b) (lossAt (line b) H) C := by
  have hf := GreedyAffine.density hb.le hb'
  exact refit hf laws (clippedPilot_risk hb.le hb') ha
    (recovery_one hf laws hs hd h1 ht (hg.observed hb.le hb') ha) hcmp hm

end GreedyMany
