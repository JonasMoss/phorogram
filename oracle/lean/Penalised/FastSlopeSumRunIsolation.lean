module
public import Penalised.FastSlopeSumRunScale
public import Penalised.FastSlopeSumRunMerge
public import Penalised.FastSlopeSumRuns
public import Penalised.FastSlopeSumRunCost
import Mathlib.Tactic

/-! Isolation at the endpoints as well as in the interior for perturbed fits. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunIsolation
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumMarked SlopeSumTrial SlopeSumOffer ShapeResidual SlopeSumRunScale SlopeSumRunCost SlopeSumRunMerge SlopeSumRuns
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}

variable {J Z₀ : ℝ} (S₀ : SlopeSumRunCost.Setup f g Y α p l U M w h L x y R J Z₀ T)
  (ht : Trial w x y 1 (marked α p Y H) B) (hp : L ≤ p) (hk : 0 ≤ K)
  (hmark : ∀ e, |H e| ≤ K) (hwidth : ∀ e ∈ B, e.2-e.1 < R*h)
  (hbudget : (9*K+1)*ShapeIsolate.slack α l + 7 ≤ s) (hs : s ≤ L/10)
include S₀ ht hp hk hmark hwidth hbudget hs

theorem forbidden : Excluded B (ShapeResidual.cutoff l (M*(4*R)+1)*h) := by
  have hh := S₀.ready.pos
  have hL := S₀.ready.level
  have hl := half_pos S₀.model.pos
  have hw {a b : ℝ} (he : (a,b) ∈ B) : w ≤ b-a := ht.feasible.2 _ he
  have hr {a b : ℝ} (he : (a,b) ∈ B) : b-a < R*h := hwidth _ he
  have hlo {a b : ℝ} (he : (a,b) ∈ B) : x ≤ a := (ht.feasible.1.proper _ he).1
  have hhi {a b : ℝ} (he : (a,b) ∈ B) : b ≤ y := (ht.feasible.1.proper _ he).2.2
  have wp := S₀.width
  have hrp := mul_pos S₀.radius hh
  constructor
  · intro a b c d e h₁ h₂ h₃ h₄ s₁ s₂ s₃ s₄
    have Q := S₀.block (hlo h₁) (hhi h₄) (by linarith only [hr h₁,hr h₂,hr h₃,hr h₄])
    have h₅ : w ≤ e-a := by linarith only [wp,hw h₁,hw h₂,hw h₃,hw h₄]
    have ref := Q.population le_rfl h₅ le_rfl
    have hcomp := merge_four ht wp (hl.trans_le ref.lower)
      (SlopeSumRunScale.unit S₀.model.pos S₀.power ref.lower) hk hmark h₁ h₂ h₃ h₄
    have hleft := Q.pair ref le_rfl (by linarith only [wp,hw h₃,hw h₄] : c ≤ e)
      (hw h₁) (hw h₂) s₁ s₂
    have hright := Q.pair ref (by linarith only [wp,hw h₁,hw h₂] : a ≤ c) le_rfl
      (hw h₃) (hw h₄) s₃ s₄
    linarith only [hL,hp,hcomp,hleft,hright,Q.lower ref le_rfl le_rfl h₅,hbudget,hs]
  · intro a b c d h₁ h₂ h₃ s₁ s₂ s₃
    have Q := S₀.block (hlo h₁) (hhi h₃) (by linarith only [hrp,hr h₁,hr h₂,hr h₃])
    have h₅ : w ≤ d-a := by linarith only [wp,hw h₁,hw h₂,hw h₃]
    have ref := Q.empirical le_rfl (hw h₁) (by linarith only [wp,hw h₂,hw h₃]) s₁
    have hv := hl.trans_le ref.lower
    have hz := ShapeMerge.anchor_zero (X := Y) hv (sub_pos.mp (wp.trans_le (hw h₁))) rfl α p
    have hcomp := merge_three ht wp hv
      (SlopeSumRunScale.unit S₀.model.pos S₀.power ref.lower) hk hmark h₁ h₂ h₃
    have hpair := Q.pair ref (sub_pos.mp (wp.trans_le (hw h₁))).le le_rfl (hw h₂) (hw h₃) s₂ s₃
    linarith only [hL,hp,hcomp,hpair,hz,Q.lower ref le_rfl le_rfl h₅,hbudget,hs]
  · intro a b c d h₁ h₂ h₃ s₁ s₂ s₃
    have Q := S₀.block (hlo h₁) (hhi h₃) (by linarith only [hrp,hr h₁,hr h₂,hr h₃])
    have h₅ : w ≤ d-a := by linarith only [wp,hw h₁,hw h₂,hw h₃]
    have ref := Q.empirical (by linarith only [wp,hw h₁,hw h₂]) (hw h₃) le_rfl s₃
    have hv := hl.trans_le ref.lower
    have hz := ShapeMerge.anchor_zero (X := Y) hv (sub_pos.mp (wp.trans_le (hw h₃))) rfl α p
    have hcomp := merge_three ht wp hv
      (SlopeSumRunScale.unit S₀.model.pos S₀.power ref.lower) hk hmark h₁ h₂ h₃
    have hpair := Q.pair ref le_rfl (sub_pos.mp (wp.trans_le (hw h₃))).le (hw h₁) (hw h₂) s₁ s₂
    linarith only [hL,hp,hcomp,hpair,hz,Q.lower ref le_rfl le_rfl h₅,hbudget,hs]


theorem separated (hlen : 4*(R*h) ≤ y-x) (heq : s = c*log L) :
    Separated f Y B h L p (ShapeResidual.cutoff l (M*(4*R)+1)) R c := by
  have hf := forbidden S₀ ht hp hk hmark hwidth hbudget hs
  have hh := S₀.ready.pos
  have hL := S₀.ready.level
  have hl := half_pos S₀.model.pos
  have hw {a b : ℝ} (he : (a,b) ∈ B) : w ≤ b-a := ht.feasible.2 _ he
  have hr {a b : ℝ} (he : (a,b) ∈ B) : b-a < R*h := hwidth _ he
  have hlo {a b : ℝ} (he : (a,b) ∈ B) : x ≤ a := (ht.feasible.1.proper _ he).1
  have hhi {a b : ℝ} (he : (a,b) ∈ B) : b ≤ y := (ht.feasible.1.proper _ he).2.2
  have wp := S₀.width
  have hrp := mul_pos S₀.radius hh
  refine ⟨hwidth,fun _ _ _ => isolated ht.feasible.1 S₀.radius hh hlen hwidth hf,?_⟩
  intro a b he hsmall
  rcases anchor ht.feasible.1 S₀.radius hh hlen hwidth hf he hsmall with
    ⟨u,hu,hlarge⟩|⟨u,hu,hlarge⟩
  · have Q := S₀.block (hlo hu) (hhi he) (by linarith only [hrp,hr hu,hr he])
    have h₅ : w ≤ b-u := by linarith only [wp,hw hu,hw he]
    have ref := Q.empirical le_rfl (hw hu) (sub_pos.mp (wp.trans_le (hw he))).le hlarge
    have hv := hl.trans_le ref.lower
    have hz := ShapeMerge.anchor_zero (X := Y) hv (sub_pos.mp (wp.trans_le (hw hu))) rfl α p
    have hcomp := merge_two ht wp hv
      (SlopeSumRunScale.unit S₀.model.pos S₀.power ref.lower) hk hmark hu he
    have h₆ := Q.lower ref le_rfl le_rfl h₅
    obtain ⟨hshort,hu'⟩ := Q.survive ref (sub_pos.mp (wp.trans_le (hw hu))).le le_rfl
      (hw he) hsmall (by linarith only [hL,hp,hcomp,hz,h₆,hbudget,hs])
    exact ⟨hshort,by linarith only [hu',hcomp,hz,h₆,hbudget,heq]⟩
  · have Q := S₀.block (hlo he) (hhi hu) (by linarith only [hrp,hr hu,hr he])
    have h₅ : w ≤ u-a := by linarith only [wp,hw hu,hw he]
    have ref := Q.empirical (sub_pos.mp (wp.trans_le (hw he))).le (hw hu) le_rfl hlarge
    have hv := hl.trans_le ref.lower
    have hz := ShapeMerge.anchor_zero (X := Y) hv (sub_pos.mp (wp.trans_le (hw hu))) rfl α p
    have hcomp := merge_two ht wp hv
      (SlopeSumRunScale.unit S₀.model.pos S₀.power ref.lower) hk hmark he hu
    have h₆ := Q.lower ref le_rfl le_rfl h₅
    obtain ⟨hshort,hu'⟩ := Q.survive ref le_rfl (sub_pos.mp (wp.trans_le (hw hu))).le
      (hw he) hsmall (by linarith only [hL,hp,hcomp,hz,h₆,hbudget,hs])
    exact ⟨hshort,by linarith only [hu',hcomp,hz,h₆,hbudget,heq]⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunIsolation
