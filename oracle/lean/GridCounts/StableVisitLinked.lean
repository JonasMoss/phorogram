module
public import GridCounts.StableVisitMiddle
public import GridCounts.StableVisitPartnerMeet
import Mathlib.Tactic

/-! # All sections avoiding a common set of missed times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test the marks and both strips on the whole sections before
removing missed times. One exceptional set works on all sections.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {S : VisitScheme k} {u D K J H κ δ : ℝ} {P R : Finset (Fin k)}
    {p q : Path × Path}
variable {x y : ℕ → ℝ} {j m : ℕ} {v B w C T : ℝ}

def VisitScheme.covered (S : VisitScheme k) (u D B : ℝ) (p q : Path × Path)
    (M : Finset (Fin k)) (x y : ℕ → ℝ) (j m a b c d : ℕ) : Prop :=
  a ≤ b ∧ b ≤ j ∧ c ≤ d ∧ d ≤ m ∧ x b - x a ≤ B ∧ y d - y c ≤ B ∧
  ∃ e f : ℝ,
    let T := S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) M e f
    (∀ n, a ≤ n → n ≤ b → T (x n)) ∧ (∀ n, c ≤ n → n ≤ d → T (y n))

theorem VisitScheme.partners.linked
    (h : S.partners D δ (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p))
    (hw : |w| ≤ v) (hy : BestPath (latticeSites 0 u) (fee (linePath q) id w) y m) :
    ∃ Z : Finset ℝ, (Z.card:ℝ) < δ ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃B : ℝ⦄ ⦃j a b c d : ℕ⦄,
      S.covered u D B p q (P ∪ R) x y j m a b c d →
      (∀ n, a ≤ n → n ≤ b → x n ∉ Z) → (∀ n, c ≤ n → n ≤ d → y n ∉ Z) →
      visitLinked u B v (linePath p) x j (visitMeetAt (linePath q) x y) a b c d := by
  obtain ⟨Z,hZ,he⟩ := h.sites hp
  let U := Z.image fun i => u*(i.val+1:ℕ)
  refine ⟨U,lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) hZ,?_⟩
  rintro x B j a b c d ⟨ha,hb,hc,hd,hx',hy',e,f,h₁,h₂⟩ hl hr
  have hh (z : ℝ)
      (hz : S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) (P ∪ R) e f z)
      (hn : z ∉ U) : linePath q z = linePath p z - ((e + linePath p 0 - linePath q 0) + f*z) := by
    obtain ⟨n,hm,hs,ht,hf⟩ := hz
    exact he ⟨n,mem_sdiff.mpr ⟨hm,fun h => hn (mem_image.mpr ⟨n,h,ht.symm⟩)⟩,hs,ht,hf⟩
  exact ⟨ha,hb,hc,hx',linePath q,w,y,m,_,f,rfl,hd,hy',hw,hy,
    fun n h h' => hh _ (h₁ n h h') (hl n h h'),fun n h h' => hh _ (h₂ n h h') (hr n h h')⟩

end OracleCount.GridCone
