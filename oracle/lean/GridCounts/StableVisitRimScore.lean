module
public import GridCounts.StableVisitSectionSum
import Mathlib.Tactic

/-! # Reading either sign of the count from a contact record

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Minimize a signed, capped count across admissible endpoints. Use the
rival price on both records. The price can have either sign, while
the reference path is always the one at zero.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k C a b j m : ℕ} {u v p D H σ L : ℝ} {x y : ℕ → ℝ}
    {r : Fin k → Option ℝ} {Q : VisitEnds k} {G : ℕ → ℝ}

def visitRimScore (u p σ : ℝ) (C : ℕ) (Q : VisitEnds k) (r : Fin k → Option ℝ) :=
  sInf ((fun m : ℕ => σ*((min m C:ℕ):ℝ)) '' (visitRecordBins u p Q r))

theorem visit_rim_finite (u p σ : ℝ) (C : ℕ) (Q : VisitEnds k) (r : Fin k → Option ℝ) :
    ((fun m : ℕ => σ*((min m C:ℕ):ℝ)) '' (visitRecordBins u p Q r)).Finite := by
  refine ((Set.finite_Iic C).image (fun n : ℕ => σ*(n:ℝ))).subset ?_
  rintro _ ⟨m,_,rfl⟩
  exact ⟨_,Set.mem_Iic.mpr (min_le_right _ _),rfl⟩

theorem visit_rim_le (h : m ∈ visitRecordBins u p Q r) (hm : m ≤ C) (σ : ℝ) :
    visitRimScore u p σ C Q r ≤ σ*(m:ℝ) :=
  csInf_le (visit_rim_finite u p σ C Q r).bddBelow ⟨m,h,by simp [min_eq_left hm]⟩

theorem visit_rim_abs (h : (visitRecordBins u p Q r).Nonempty) (hσ : |σ| ≤ 1) (C : ℕ) :
    |visitRimScore u p σ C Q r| ≤ C := by
  have hf := visit_rim_finite u p σ C Q r
  obtain ⟨n,_,he⟩ := hf.isClosed.csInf_mem (h.image _) hf.bddBelow
  rw [visitRimScore,← he,abs_mul,Nat.abs_cast]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hσ).trans (Nat.cast_le.mpr (min_le_right _ _))

theorem visit_rim_cap (u p : ℝ) (hσ : |σ| ≤ 1) (C : ℕ) (Q : VisitEnds k)
    (r : Fin k → Option ℝ) : |visitRimScore u p σ C Q r| ≤ C := by
  rcases (visitRecordBins u p Q r).eq_empty_or_nonempty with h|h
  · simp [visitRimScore,h,Real.sInf_empty]
  exact visit_rim_abs h hσ C

structure VisitRimControl (u p σ D H : ℝ) (Q : VisitEnds k) (r : Fin k → Option ℝ)
    (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) : Prop where
  width : x b - x a ≤ D
  admits : Q r (x a) (x b)
  sites : ∀ i, a ≤ i → i ≤ b → x i ∈ visitRecordSites u r
  heights : ∃ c d : ℝ, ∀ z ∈ visitRecordSites u r, visitRecordHeight u r z = W z - (c+d*z)
  ends : ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Q r (y 0) (y m) →
    BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id p) y m →
    visitRim σ H x a b y m

variable {V : ℝ → ℝ}

theorem VisitRimControl.nonempty (h : VisitRimControl u p σ D H Q r V x a b)
    (hx : Route (latticeSites 0 u) 0 L x j) (hab : a < b) (hb : b ≤ j) :
    (visitRecordBins u p Q r).Nonempty := by
  obtain ⟨m,hm⟩ := optimalBins_nonempty
    ((visitRecordSites_finite u r).inter_of_left (Icc (x a) (x b)))
    (h.sites a le_rfl hab.le) (h.sites b hab.le le_rfl)
    (hx.mono (hab.le.trans hb) hb hab) (fee (visitRecordHeight u r) id p)
  exact ⟨_,_,_,h.admits,hm⟩

theorem VisitRimControl.score (h : VisitRimControl u p σ D H Q r V x a b)
    (hg : visitSectionBudget (latticeSites 0 u) V D x j v G) (hv : 0 < v)
    (hx : Route (latticeSites 0 u) 0 L x j) (hab : a < b) (hb : b ≤ j)
    (hp : |p| ≤ v) (hσ : |σ| ≤ 1) (hc : b-a ≤ C) (hH : 0 ≤ H) :
    σ*((b-a:ℕ):ℝ) - visitRimScore u p σ C Q r ≤ H + (G b - G a) := by
  have hf := visit_rim_finite u p σ C Q r
  obtain ⟨m,⟨l,s,hq,y,hy,hl,hr⟩,he⟩ :=
    hf.isClosed.csInf_mem ((h.nonempty hx hab hb).image _) hf.bddBelow
  obtain ⟨c,d,hd⟩ := h.heights
  have hbnd := hg.rim hv hx hab.le hb h.width (visitRecordSites_sub u r) h.sites hd hp hy hσ
    (h.ends (by rwa [hl,hr]) hy)
  rw [visitRimScore,← he,← mul_sub]
  rcases le_total m C with h'|h'
  · rwa [min_eq_left h']
  rw [min_eq_right h']
  rcases le_total σ 0 with hn|hn
  · exact (mul_le_mul_of_nonpos_left
      (sub_le_sub_left (Nat.cast_le.mpr h') _) hn).trans hbnd
  exact (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (Nat.cast_le.mpr hc))).trans
    (add_nonneg hH (sub_nonneg.mpr (hg.2.1 (hab.le.trans hb) hb hab.le)))

end OracleCount.GridCone
