module
public import GridCounts.StableVisitCertified
import Mathlib.Tactic

/-! # Simultaneous list membership and the density rate

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
First fix the list exponent. The trace density precedes the skip bound.
The displacement scale can be reduced after the candidate constants.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ} {I : Finset ℕ}
    {f : Fin l → Fin k} {g : Fin r → Fin k}
variable {J H κ n e v T β : ℝ} {p : Path × Path} {a : VisitFlag k l r}
variable {t d ρ C σ N B c : ℝ} {U : Finset (Fin k)}

theorem stable_visit_listed {R ρ q : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ) (hq : 0 < q) :
    ∃ d > (0:ℝ), ∀ P : ℕ, 0 < P → ∃ a > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a → let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, visitListed k u t ρ d β P p := by
  obtain ⟨d,hd,h⟩ := stable_visit_anchor_lists hR hρ hq
  refine ⟨d,hd,?_⟩
  intro P hP
  obtain ⟨a,ha,h⟩ := h P hP
  refine ⟨a,ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr β hβ t
  change 0 < u at hu
  obtain ⟨E,hE,h⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp l hl hl'
  obtain ⟨hc,hm⟩ := h p hp l hl hl' ∅
  refine ⟨hc,?_⟩
  intro γ hγ x j hx D I f hf
  exact hf.listed hu (fun σ h₁ h₂ hs => hm (hγ.trans hβ) hx σ h₁ h₂ hs
    (fun _ _ _ h => (Set.notMem_empty _ h).elim))

theorem visitListed.mono {d' : ℝ} (hs : visitListed k u t ρ d β P p)
    (ht : 0 < t) (hd : d' ≤ d) : visitListed k u t ρ d' β P p :=
  fun l hl hl' => hs l hl (hl'.trans (mul_le_mul_of_nonneg_right hd ht.le))

theorem visit_density_rate {J H n ρ : ℝ} (hJ : 0 < J) (hH : 0 < H)
    (hn : 0 < n) (hρ : 0 < ρ) :
    ∃ κ > (0:ℝ), ∀ t > (0:ℝ), 4*(n*t*J)*κ*(H+κ) ≤ ρ*t := by
  let κ := min 1 (ρ/(4*(n*J)*(H+1)))
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hκ,?_⟩
  intro t ht
  have hd : 4*(n*J)*κ*(H+κ) ≤ ρ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _))
      (by positivity : 0 ≤ 4*(n*J)*κ)).trans ?_
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 4*(n*J)*(H+1))).mp (min_le_right _ _)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hd ht.le)

end OracleCount.GridCone
