module
public import GridCounts.StableVisitEnum
public import GridCounts.StableVisitSpaced
public import GridCounts.StableVisitFlagPair
import Mathlib.Tactic

/-! # Path subsequences with a bounded number of extra anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each chosen block contributes two extreme knots. Fill the gaps and
encode the resulting subsequence. The integer widths are unique.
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

/-- A code chosen using only the path and the prescribed blocks. -/
def visitTrace (u D : ℝ) (P : ℕ) (I : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) (f : Fin l → Fin k) :=
  (∀ i ∈ I, visitFlagPair u D f x j i) ∧
  ∃ σ : ℕ → ℕ, σ 0 = 0 ∧ σ l = j ∧
    (∀ i < l, σ i < σ (i+1) ∧ σ (i+1) ≤ σ i + P) ∧
    ∀ i ≤ l, x (σ i) = decodeWidth u f i

theorem visitTrace.listed {F : Finset (Fin l → Fin k)}
    (h : visitTrace u D P I x j f) (hu : 0 < u)
    (hf : ∀ σ : ℕ → ℕ, σ 0 = 0 → σ l = j →
      (∀ i < l, σ i < σ (i+1) ∧ σ (i+1) ≤ σ i + P) →
      ∃ g ∈ F, ∀ i ≤ l, x (σ i) = decodeWidth u g i) : f ∈ F := by
  obtain ⟨_,σ,hl,hr,hs,he⟩ := h
  obtain ⟨g,hg,hd⟩ := hf σ hl hr hs
  suffices f = g by rwa [this]
  funext i
  have h₁ := (he i i.isLt.le).symm.trans (hd _ i.isLt.le)
  have h₂ := (he (i.val+1) i.isLt).symm.trans (hd _ i.isLt)
  have h₃ := congrArg₂ (· - ·) h₂ h₁
  rw [decodeWidth_step,decodeWidth_step] at h₃
  exact Fin.ext (Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hu.ne' h₃)))

theorem Route.visit_trace (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hu : 0 < u) (hj : 0 < j) (hD : 0 < D) (hP : 0 < P) (hk : K ≤ (P:ℝ))
    (hc : ∀ i ∈ I, (visitCore D 1 0 x j y m i).Nonempty ∧ visitLoad D 1 0 x j i ≤ K)
    (he : ∀ i ∈ I, visitBlock D 1 0 0 ≠ i ∧ visitBlock D 1 0 (u*k) ≠ i) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 2*I.card + j/P + 1 ∧
      ∃ f : Fin l → Fin k, visitTrace u D P I x j f := by
  obtain ⟨U,h₀,hj',hs,hc',he',hn,hg⟩ := visit_spaced hx hD hP hk
    (fun i hi => ⟨(hc i hi).1.mono (filter_subset _ _),(hc i hi).2⟩)
  obtain ⟨l,hl,hcard,σ,hσ,hσ',hstep,hm⟩ := visit_enum hj h₀ hj' hs hg
  have hle (i) (hi : i ≤ l) : σ i ≤ j :=
    Nat.le_of_lt_succ (mem_range.mp (hs ((hm _).mpr ⟨i,hi,rfl⟩)))
  have hy : Route (latticeSites 0 u) 0 (u*k) (x ∘ σ) l :=
    ⟨by simp [hσ,hx.left],by simp [hσ',hx.right],fun i hi => hx.mem _ (hle i hi),
      fun i hi => hx.mono (hle i hi.le) (hle _ hi) (hstep i hi).1⟩
  obtain ⟨f,hf⟩ := encodeWidth hu hy
  refine ⟨l,hl,by omega,f,?_,σ,hσ,hσ',hstep,hf⟩
  intro i hi
  exact hx.visit_flag_pair hu hs hσ hm hf (hc i hi).1 (he i hi).1 (he i hi).2
    (he' i hi) (fun n h h' => hn n h h' i hi)

end OracleCount.GridCone
