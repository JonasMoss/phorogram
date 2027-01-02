module
public import GridCounts.StableVisitSectionBudget
public import GridCounts.StableVisitRecordCount
import Mathlib.Tactic

/-! # A count bound between any two shared knots of an affine record

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use any subset of the original sites that contains the whole reference
section. Allow the competing optimum to start and finish elsewhere.
Only the portion between the two shared knots is used.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r D v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
    {a b j m : ℕ}
variable {G : ℕ → ℝ} {p : ℝ}

theorem visitSectionBudget.compare (hg : visitSectionBudget S W D x j v G) (hv : 0 < v)
    (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D)
    {T : Set ℝ} {V : ℝ → ℝ} {c d : ℝ}
    (hs : T ⊆ S) (hm : ∀ i, a ≤ i → i ≤ b → x i ∈ T)
    (he : ∀ z ∈ T, V z = W z - (c + d*z))
    (hp : |p| ≤ v) (hy : BestPath T (fee V id p) y m)
    (hl : y 0 = x a) (hr : y m = x b) :
    |((b-a:ℕ):ℝ)-m| ≤ G b - G a := by
  have hz : Route T (x a) (x b) (fun i => x (a+i)) (b-a) :=
    ⟨rfl,by simp [Nat.add_sub_of_le hab],fun i hi => hm _ (by omega) (by omega),
      fun i hi => hx.inc _ (by omega)⟩
  have h := hy.best (fun i => x (a+i)) (b-a) (hz.left.trans hl.symm) (hz.right.trans hr.symm) hz.mem hz.inc
  rw [visit_record_cost (x:=fun i => x (a+i)) he hz.mem hz.inc,visit_record_cost he hy.mem hy.inc,hl,hr,
    hz.left,hz.right,add_le_add_iff_right] at h
  have hy' : Route S (x a) (x b) y m := ⟨hl,hr,fun i hi => hs (hy.mem i hi),hy.inc⟩
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    ((hg.2.2 hab hb (.inl hD) hy' hp).trans (sub_nonpos.mpr h)) hv)

theorem visitSectionBudget.record (hg : visitSectionBudget S W D x j v G) (hv : 0 < v)
    (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D)
    {T : Set ℝ} {V : ℝ → ℝ} {c d : ℝ}
    (hs : T ⊆ S) (hm : ∀ i, a ≤ i → i ≤ b → x i ∈ T)
    (he : ∀ z ∈ T, V z = W z - (c + d*z))
    (hp : |p| ≤ v) (hy : BestPath T (fee V id p) y m)
    {e f s t : ℕ} (hae : a ≤ e) (hef : e ≤ f) (hfb : f ≤ b)
    (hst : s ≤ t) (ht : t ≤ m) (hl : y s = x e) (hr : y t = x f) :
    |((f-e:ℕ):ℝ)-((t-s:ℕ):ℝ)| ≤ G b - G a := by
  have hf := hfb.trans hb
  have hae' := hx.mono.monotoneOn (hab.trans hb) (hef.trans hf) hae
  have hfb' := hx.mono.monotoneOn hf hb hfb
  refine (hg.compare hv hx hef hf ((sub_le_sub hfb' hae').trans hD) hs
    (fun i hi hi' => hm _ (hae.trans hi) (hi'.trans hfb)) he hp (hy.restrict hst ht)
    hl (by simpa [Nat.add_sub_of_le hst] using hr)).trans ?_
  exact sub_le_sub (hg.2.1 hf hb hfb) (hg.2.1 (hab.trans hb) (hef.trans hf) hae)

end OracleCount.GridCone
