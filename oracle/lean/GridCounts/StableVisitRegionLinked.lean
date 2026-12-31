module
public import GridCounts.StableVisitResidualSum
public import GridCounts.StableVisitRegionCount
import Mathlib.Tactic

/-! # Comparing sections up to the next missed time

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The affine height identity holds on every remaining component.
All components inherit the width and count bounds of their parent.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D B C v T K J H κ δ σ N : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}
    {a b c d : ℕ} {Z : Finset ℝ} {X : VisitSections ι}

theorem VisitSections.piece_bounds {Q : Set ℝ} {L V : ℝ}
    (hx : Route Q L V X.x X.j) {s : ι × VisitRegion Z}
    (hj : X.b s.1 ≤ X.j) (hB : X.x (X.b s.1) - X.x (X.a s.1) ≤ B)
    (hC : ((X.b s.1-X.a s.1:ℕ):ℝ) ≤ C)
    (ha : a ≤ b) (he : X.piece Z s = Finset.Icc a b) :
    X.a s.1 ≤ a ∧ b ≤ X.b s.1 ∧ b ≤ X.j ∧ X.x b - X.x a ≤ B ∧
      ((b-a:ℕ):ℝ) ≤ C ∧ ∀ n, a ≤ n → n ≤ b → X.x n ∉ Z := by
  have h (n) (h₁ : a ≤ n) (h₂ : n ≤ b) : n ∈ X.piece Z s := by
    rw [he]; exact mem_Icc.mpr ⟨h₁,h₂⟩
  have hl := (mem_Icc.mp (mem_filter.mp (h a le_rfl ha)).1).1
  have hr := (mem_Icc.mp (mem_filter.mp (h b ha le_rfl)).1).2
  have hb := hr.trans hj
  refine ⟨hl,hr,hb,?_,?_,fun n h₁ h₂ => (mem_filter.mp (h n h₁ h₂)).2.1⟩
  · exact (sub_le_sub (hx.mono.monotoneOn hb hj hr)
      (hx.mono.monotoneOn (hl.trans (ha.trans hb)) (ha.trans hb) hl)).trans hB
  exact (Nat.cast_le.mpr (show b-a ≤ X.b s.1-X.a s.1 by omega)).trans hC

/-- The affine shift is fixed per original group and works at all
surviving knots of both paths, including one-sided pieces. -/
def VisitWitness.agree (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) (Z : Finset ℝ) : Prop :=
  ∀ i : ι, ∃ e f : ℝ,
    let h (s : ℝ) := linePath F.p s = linePath A.p s - (e + f*s)
    (∀ n, A.left.a i ≤ n → n ≤ A.left.b i → A.left.x n ∉ Z → h (A.left.x n)) ∧
    (∀ n, F.right.a i ≤ n → n ≤ F.right.b i → F.right.x n ∉ Z → h (F.right.x n))

theorem VisitWitness.agree_exists (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) :
    ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < δ ∧ A.agree F Z₀ := by
  have hm := A.covered F hz hp
  rw [← A.steps,← F.steps] at hz
  rw [← A.steps] at hp
  obtain ⟨E,hE,he⟩ := hz.sites hp
  let Z₀ := E.image fun i => u*(i.val+1:ℕ)
  refine ⟨Z₀,lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) hE,?_⟩
  intro i
  obtain ⟨_,_,_,_,_,_,e,f,h₁,h₂⟩ := hm i
  have hh (s : ℝ) (hs : S.carried u D (lineSteps k 0 u A.p) (lineSteps k 0 u F.p)
      (P ∪ R) e f s) (hn : s ∉ Z₀) :
      linePath F.p s = linePath A.p s - ((e + linePath A.p 0 - linePath F.p 0) + f*s) := by
    obtain ⟨n,hm,hs,ht,hf⟩ := hs
    exact he ⟨n,mem_sdiff.mpr ⟨hm,fun h => hn (mem_image.mpr ⟨n,h,ht.symm⟩)⟩,hs,ht,hf⟩
  exact ⟨_,f,fun n hl hr => hh _ (h₁ n hl hr),fun n hl hr => hh _ (h₂ n hl hr)⟩

theorem VisitWitness.piece_linked (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) :
    ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < δ ∧ A.agree F Z₀ ∧ ∀ Z : Finset ℝ, Z₀ ⊆ Z →
      ∀ (s : ι × VisitRegion Z) (a b c d : ℕ), a ≤ b → c ≤ d →
        A.left.piece Z s = Finset.Icc a b → F.right.piece Z s = Finset.Icc c d →
        visitLinked u B v (linePath A.p) A.left.x A.left.j
          (visitMeetAt (linePath F.p) A.left.x F.right.x) a b c d ∧
          ((b-a:ℕ):ℝ) ≤ C ∧ ((d-c:ℕ):ℝ) ≤ C := by
  obtain ⟨L,hx⟩ := A.source
  obtain ⟨β,hw,hy⟩ := F.rival
  obtain ⟨Z₀,hZ,hl⟩ := A.agree_exists F hz hp
  refine ⟨Z₀,hZ,hl,?_⟩
  intro Z hs s a b c d hab hcd h₁ h₂
  obtain ⟨_,hj,hB,_,_⟩ := A.markLeft.2 s.1
  obtain ⟨_,hk,hB',_,_⟩ := F.markRight.2 s.1
  obtain ⟨e,f,he,hf⟩ := hl s.1
  obtain ⟨ha,hb,hb',hD,hC,hZ₁⟩ := VisitSections.piece_bounds hx hj hB
    (A.markLeft.2 s.1).2.2.2.1 hab h₁
  obtain ⟨hc,hd,hd',hD',hC',hZ₂⟩ := VisitSections.piece_bounds (hy.route rfl rfl) hk hB'
    (F.markRight.2 s.1).2.2.2.1 hcd h₂
  exact ⟨⟨hab,hb',hcd,hD,linePath F.p,β,F.right.x,F.right.j,e,f,rfl,hd',hD',hw,hy,
    fun n hn hn' => he n (ha.trans hn) (hn'.trans hb) (fun h => hZ₁ n hn hn' (hs h)),
    fun n hn hn' => hf n (hc.trans hn) (hn'.trans hd) (fun h => hZ₂ n hn hn' (hs h))⟩,hC,hC'⟩

end OracleCount.GridCone
