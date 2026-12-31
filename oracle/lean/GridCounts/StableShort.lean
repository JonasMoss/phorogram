module
public import GridCounts.StableTriple
public import GridCounts.StableLocalLimit
import Mathlib.Tactic

/-! # Stability of all disagreements between nearby common ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix any upper bound on the natural length. There is no restriction
on the local geometry of either path and the tolerance is chosen
before the mesh. The number of intervening edges is bounded on the
path through the disputed knot only.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R ε q : ℝ} {M : ℕ}

theorem stable_short (hR : 1 ≤ R) (hM : 0 < M) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ shortControl k M u (δ*L*u) (ε*L*t) E := by
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨a,ha,B,hB,d,hd,ht⟩ := stable_triples hR hε' (half_pos hq)
  obtain ⟨g,hg,hl⟩ := stable_local ha hB hM hε' (half_pos hq)
  refine ⟨min d g,lt_min hd hg,?_⟩
  filter_upwards [ht,hl,self_mem_nhdsWithin] with u ht hl hu k hk hL hr
  change 0 < u at hu
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hh {a b : ℝ} (h : a ≤ b) : a*L*u ≤ b*L*u := by gcongr
  obtain ⟨E,hE,he⟩ := ht k hk hL hr
  obtain ⟨F,hF,hf⟩ := hl k hk hL
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy
  have hpe : p ∉ E := fun h => hp (Or.inl h)
  have hpf : p ∉ F := fun h => hp (Or.inr h)
  have h₁ := he p hpe (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb
    (show 0 ≤ d*L*u by positivity))
  have h₂ := he p hpe (hy.mono (hh (min_le_left _ _)))
  have h₃ := hf p hpf hx hb (hy.mono (hh (min_le_right _ _)))
  have h (x y : ℕ → ℝ) (j m : ℕ) := Nat.cast_le (α:=ℝ) |>.mpr
    (nearKnots_bound (linePath p) (B/t^2) (a/t^4) M x j y m)
  have h₄ := h x y j m
  have h₅ := h y x m j
  rw [Nat.cast_add] at h₄ h₅
  unfold t at h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end OracleCount.GridCone
