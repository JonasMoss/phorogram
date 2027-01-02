module
public import Penalised.FastSlopeSumDensity
import Mathlib.Tactic

/-! Summation across all slopes without junction derivatives. Each tile lies strictly inside its own slope piece. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTiling
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}

def area (S : Bins) := ∑ e ∈ S, (e.2-e.1)

structure Tiling (G : Finset ℝ) (S : Bins) (t : ℝ) : Prop where
  inside : ∀ x ∈ G, ∃ e ∈ S, e.1 < x ∧ x+t < e.2
  sep : Separate G t
  size : G.card*t ≤ 1
  miss : area S ≤ G.card*t + S.card*(4*t)
  margin : ∀ x ∈ cuts G t, ∃ e ∈ S, e.1+t < x ∧ x+t < e.2
  ends : Separate (cuts G t) t

theorem tile (P : Conditions f D S l A) (ht : 0 < t)
    {F : Bin → Finset ℝ} (hg : ∀ e ∈ S, Grid (F e) (e.1+t) (e.2-t) t) :
    Tiling (S.biUnion F) S t ∧ (S : Set Bin).PairwiseDisjoint F := by
  have cross (e) (he : e ∈ S) (d) (hd : d ∈ S) (hne : e ≠ d)
      (x) (hx : x ∈ F e) (y) (hy : y ∈ F d) : x+t ≤ y ∨ y+t ≤ x := by
    obtain ⟨h₁,h₂⟩ := (hg e he).inside _ hx
    obtain ⟨h₃,h₄⟩ := (hg d hd).inside _ hy
    exact ((P.partition.sep e (P.subset he) d (P.subset hd)).resolve_left hne).imp
      (fun h => by linarith) (fun h => by linarith)
  have hdis : (S : Set Bin).PairwiseDisjoint F := by
    intro e he d hd hne
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (lt_add_of_pos_right x ht).not_ge ((cross e he d hd hne x hx x hy).elim id id)
  have hm (x) (hx : x ∈ cuts (S.biUnion F) t) :
      ∃ e ∈ S, x ∈ cuts (F e) t ∧ e.1+t < x ∧ x+t < e.2 := by
    obtain ⟨y,hy,hxy⟩ := mem_cuts.mp hx
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨h₁,h₂⟩ := (hg e he).inside y h
    refine ⟨_,he,mem_cuts.mpr ⟨y,h,hxy⟩,?_⟩
    rcases hxy with rfl|rfl <;> constructor <;> linarith
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hdis⟩
  · intro x hx
    obtain ⟨e,he,hy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hl,hr⟩ := (hg e he).inside x hy
    exact ⟨_,he,by linarith,by linarith⟩
  · intro x hx y hy hne
    obtain ⟨e,he,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨d,hd,hy'⟩ := Finset.mem_biUnion.mp hy
    by_cases h : e = d
    · subst d; exact (hg e he).sep x hx' y hy' hne
    exact cross e he d hd h x hx' y hy'
  · rw [Finset.card_biUnion hdis,Nat.cast_sum,Finset.sum_mul]
    refine (Finset.sum_le_sum fun e he => (hg e he).size.trans
      (by linarith : e.2-t-(e.1+t) ≤ e.2-e.1)).trans ?_
    have hm := Finset.sum_le_sum_of_subset_of_nonneg P.subset
      (f := fun e => e.2-e.1) (fun e he _ => sub_nonneg.mpr (P.partition.proper e he).2.1.le)
    have hD : Piece 0 1 D := ⟨P.partition.proper,P.partition.knots,P.partition.sep,P.partition.covers⟩
    rwa [ShapePatch.sum_length hD zero_lt_one,sub_zero] at hm
  · rw [Finset.card_biUnion hdis,Nat.cast_sum,Finset.sum_mul]
    have hmiss := Finset.sum_le_sum (s := S) fun e he =>
      (show e.2-e.1 ≤ (F e).card*t+4*t by linarith only [(hg e he).miss])
    rwa [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hmiss
  · intro x hx
    obtain ⟨e,he,_,h⟩ := hm _ hx
    exact ⟨e,he,h⟩
  intro x hx y hy hne
  obtain ⟨e,he,hx',h₁,h₂⟩ := hm _ hx
  obtain ⟨d,hd,hy',h₃,h₄⟩ := hm _ hy
  by_cases h : e = d
  · subst d; exact (hg e he).ends x hx' y hy' hne
  exact ((P.partition.sep e (P.subset he) d (P.subset hd)).resolve_left h).imp
    (fun h => by linarith) (fun h => by linarith)

def remainder (S : Bins) (h L : ℝ) := S.card * (tileWidth h L * (1+4*(8*L^4)))

theorem quadrature (P : Conditions f D S l A)
    (hall : ∀ e ∈ S, Bounds f α γ h L e) (hh : 0 < h) (hl : 4 ≤ L)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1) :
    ∃ G : Finset ℝ, Tiling G S (tileWidth h L) ∧
      totalInc poolCurve f α γ L p v S ≤
        (∑ x ∈ G, tileWidth h L * tiltDensity f α γ L p v x) + remainder S h L := by
  have ht : 0 < tileWidth h L := mul_pos hh (pow_pos (by linarith) _)
  have hg (e) (he : e ∈ S) := SlopeSumGrid.buffered ht (hall e he).length
    (SlopeSumDensity.integrable P he (hall e he) hp hv) (by positivity : 0 ≤ 8*L^4)
    (fun _ hx => SlopeSumDensity.bound (hall e he) hp hv hx)
  choose! F hF hq using hg
  obtain ⟨h₁,h₂⟩ := tile P ht hF
  refine ⟨_,h₁,?_⟩
  rw [Finset.sum_biUnion h₂]
  have hi := Finset.sum_le_sum hq
  rwa [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hi

end OracleCount.Penalised.Extreme.Fast.SlopeSumTiling
