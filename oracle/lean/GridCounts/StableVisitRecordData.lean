module
public import GridCounts.StableVisitRecordCost
public import GridCounts.StableVisitContents
import Mathlib.Tactic

/-! # Recovering an optimal section from one strip record

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each nonempty entry gives one site and the height after removing
the affine reference line. Competitors may use any entries in the
record between the selected endpoints.
-/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {u : ℝ} {r : Fin k → Option ℝ}

def visitRecordSites (u : ℝ) (r : Fin k → Option ℝ) : Set ℝ :=
  {z | ∃ n : Fin k, z = u*(n.val+1:ℕ) ∧ ∃ a, r n = some a}

def visitRecordHeight (u : ℝ) (r : Fin k → Option ℝ) (z : ℝ) : ℝ :=
  if h : ∃ a, ∃ n : Fin k, z = u*(n.val+1:ℕ) ∧ r n = some a then h.choose else 0

theorem visitRecordHeight_at (hu : 0 < u) {n : Fin k} {a : ℝ} (h : r n = some a) :
    visitRecordHeight u r (u*(n.val+1:ℕ)) = a := by
  have he : ∃ b, ∃ i : Fin k, u*(n.val+1:ℕ) = u*(i.val+1:ℕ) ∧ r i = some b :=
    ⟨a,n,rfl,h⟩
  rw [visitRecordHeight,dite_eq_left he]
  obtain ⟨i,hi,hr⟩ := he.choose_spec
  have hn : n = i := Fin.ext (Nat.add_right_cancel
    (Nat.cast_injective (mul_left_cancel₀ hu.ne' hi)))
  exact Option.some.inj (hr.symm.trans (hn ▸ h))

theorem visitRecordSites_sub (u : ℝ) (r : Fin k → Option ℝ) :
    visitRecordSites u r ⊆ latticeSites 0 u := by
  rintro z ⟨n,rfl,_⟩
  exact ⟨((n.val+1:ℕ):ℤ),by simp⟩

theorem BestPath.visit_record {W : ℝ → ℝ} {x : ℕ → ℝ} {c d v : ℝ} {j a b : ℕ}
    (ox : BestPath (latticeSites 0 u) (fee W id v) x j)
    (ha : a ≤ b) (hb : b ≤ j) (hu : 0 < u)
    (hm : ∀ i, a ≤ i → i ≤ b → x i ∈ visitRecordSites u r)
    (hv : ∀ n : Fin k, ∀ e, r n = some e →
      e = W (u*(n.val+1:ℕ)) - (c + d*(u*(n.val+1:ℕ)))) :
    BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id v)
      (fun i => x (a+i)) (b-a) := by
  refine ox.visit_record_section (c:=c) (d:=d) ha hb (visitRecordSites_sub u r) hm ?_
  rintro z ⟨n,rfl,e,he⟩
  exact (visitRecordHeight_at hu he).trans (hv n e he)

end OracleCount.GridCone
