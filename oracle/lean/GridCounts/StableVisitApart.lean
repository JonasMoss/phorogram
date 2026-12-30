module
public import GridCounts.StableVisitAbove
public import GridCounts.StableVisitSpan
public import GridCounts.StableVisitTube
import Mathlib.Tactic

/-! # Disjoint candidate regions on a block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A chord and the allowed span fix a strip containing every competing
segment of bounded count that is no dearer than the direct edge.
Large separation of the selected paths makes these strips disjoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitTube (W : ℝ → ℝ) (D l r : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc l r ∧ |z.2 - splitChord W z.1 l r| ≤ 2*D^2}

def visitApart (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∀ ⦃a c f g : ℕ⦄, visitSpan b P r i x j a c → visitSpan b P r i y m f g →
    Disjoint (visitTube W D (x a) (x c)) (visitTube W D (y f) (y g))

variable {S : Set ℝ} {L l D h b K v : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m P r i M : ℕ}

theorem Route.visit_mem_tube (hx : Route S l L x j) (hL : l < L) (hD : L-l ≤ D)
    (hc : pathCost (fee W id v) x 0 j ≤ fee W id v l L) (hj : (j:ℝ) ≤ K)
    (hv : K*|v| ≤ D^3) (hi : i ≤ j) : (x i,W (x i)) ∈ visitTube W D l L := by
  have hpos : 0 < j := Nat.pos_of_ne_zero fun he =>
    hL.ne (hx.left.symm.trans ((congrArg x he).symm.trans hx.right))
  refine ⟨(hx.site hi).2,?_⟩
  change |W (x i) - splitChord W (x i) l L| ≤ _
  rw [← hx.left,← hx.right]
  exact hx.tube_knot hpos le_rfl (Nat.zero_le _) hi (by rwa [hx.left,hx.right])
    (by rw [Nat.sub_zero]; exact (mul_le_mul_of_nonneg_right hj (abs_nonneg v)).trans hv)
    (by rwa [hx.left,hx.right])

theorem Route.visit_apart (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (ox : BestPath S (fee W id 0) x j) (oy : BestPath S (fee W id v) y m)
    (hb : 0 < b) (hP : 0 < P) (hM : 0 < M) (hD : P*b ≤ D)
    (hv : K*|v| ≤ D^3) (hh : 8*D^2 ≤ h)
    (hc : visitClean b P r W h M x j y m i) (hk : visitWeight b P r x j y m i ≤ K) :
    visitApart b P r W D x j y m i := by
  intro a c f g hs ht
  obtain ⟨hdx,_⟩ := hx.visit_span hb hP hs
  obtain ⟨hdy,hcnt⟩ := hy.visit_span hb hP ht
  have hcnt' : (↑(g-f):ℝ) ≤ K := hcnt.trans ((le_add_of_nonneg_left
    (show 0 ≤ visitLoad b P r x j i from Nat.cast_nonneg _)).trans hk)
  refine Set.disjoint_left.mpr ?_
  rintro ⟨p,z⟩ ⟨⟨ha,hc'⟩,h₁⟩ ⟨⟨hf,hg⟩,h₂⟩
  obtain ⟨n,han,hnc,hn,hn',hi⟩ := hx.visit_inside_block hb hs ha hc'
  obtain ⟨l,hfl,hlg,hl,hl',_⟩ := hy.visit_inside_block hb ht hf hg
  have hnj := hnc.trans hs.2.1
  have hlm := hlg.trans ht.2.1
  obtain ⟨k,hk',he⟩ := hc n hnj hi
  obtain ⟨_,_,σ,hσ,ho⟩ := mem_filter.mp hk'
  have hab : OracleCount.GridCone.aboveBin W h σ (x n) (x (n+1)) y m := by
    rw [he]; simpa using ho 0 hM
  have hgap := hy.aboveBin_gap hσ (hx.inc n hnj) hab hlm hn hn' hl hl'
  have hd : 0 < D := (show 0 < P*b by positivity).trans_le hD
  have h₃ := hx.tube_chord hs.1 hs.2.1.le han hnc (hdx.trans hD)
    (v:=0) (by simp; positivity) (ox.visit_direct hs.1 hs.2.1.le) hn hn'
  have h₄ := hy.tube_chord ht.1 ht.2.1.le hfl hlg (hdy.trans hD)
    ((mul_le_mul_of_nonneg_right hcnt' (abs_nonneg v)).trans hv)
    (oy.visit_direct ht.1 ht.2.1.le) hl hl'
  change |z - splitChord W p (x a) (x c)| ≤ _ at h₁
  change |z - splitChord W p (y f) (y g)| ≤ _ at h₂
  apply hgap.not_ge
  rw [abs_le]
  constructor <;> linarith only [hh,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄]

end OracleCount.GridCone
