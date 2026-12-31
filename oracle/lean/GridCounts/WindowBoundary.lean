module
public import GridCounts.WindowCounts
public import GridCounts.WindowMoment
import Mathlib.Tactic

/-! # Charging the uncovered ends of a window

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The cells may
overlap. A cell escapes the charge only if it lies between two shared
knots. No choice of knots or of minimizing paths needs to be measurable.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [Fintype ι] {E : ι → Set Ω} {K : ι → Ω → ℝ}
  {ω : Ω} {cell : ι → Set ℝ}

theorem ncard_le_windowCharge {Z : Set ℝ} (hz : Z.Finite)
    (hcover : ∀ z ∈ Z, ∃ i, ω ∈ E i ∧ z ∈ cell i)
    (hK : ∀ i, ((Z ∩ cell i).ncard : ℝ) ≤ K i ω) :
    (Z.ncard : ℝ) ≤ windowCharge E K ω := by
  classical
  let s (i : ι) := if ω ∈ E i then (hz.inter_of_left (cell i)).toFinset else ∅
  have hsub : hz.toFinset ⊆ Finset.univ.biUnion s := by
    intro z h
    have hz' := hz.mem_toFinset.mp h
    obtain ⟨i,he,hc⟩ := hcover z hz'
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [s,he,hz',hc]⟩
  rw [ncard_eq_toFinset_card _ hz]
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
    Finset.card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : ω ∈ E i
  · simpa only [s,ite_eq_left he,indicator_of_mem he,← ncard_eq_toFinset_card] using hK i
  · simp [s,he]

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {n m : ℕ} {l r : ℝ}

/-- The same charge suffices on both sides, even if there is no
bracketed cell. The splice uses the first and last shared knots. -/
theorem BestPath.window_charge (hx : BestPath S F x n) (hy : BestPath S F y m)
    (hl : y 0 = l) (hr : y m = r) (hs : (S ∩ Icc l r).Finite)
    (hcov : Icc l r ⊆ ⋃ i, cell i)
    (hgood : ∀ i, ω ∉ E i →
      ∃ c ∈ (x '' Iic n) ∩ (y '' Iic m), ∃ d ∈ (x '' Iic n) ∩ (y '' Iic m),
        c < d ∧ cell i ⊆ Icc c d)
    (hX : ∀ i, (((x '' Iic n ∩ Icc l r) ∩ cell i).ncard : ℝ) ≤ K i ω)
    (hY : ∀ i, ((y '' Iic m ∩ cell i).ncard : ℝ) ≤ K i ω) :
    let X := x '' Iic n ∩ Icc l r
    let D := optimalCounts S F l r
    (↑(sInf D) : ℝ) ≤ X.ncard + windowCharge E K ω ∧
      (X.ncard : ℝ) ≤ ↑(sSup D) + windowCharge E K ω := by
  let X := x '' Iic n ∩ Icc l r
  let Y := y '' Iic m
  let D := optimalCounts S F l r
  have fx : X.Finite := ((finite_Iic _).image _).inter_of_left _
  have fy : Y.Finite := (finite_Iic _).image _
  have hy' : Y ⊆ Icc l r := fun _ h => (hy.knots_subset hl hr h).2
  by_cases h : ∃ i, ω ∉ E i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨a,ha,b,hb,hab,_⟩ := hgood i hi
    have hf : (x '' Iic n ∩ Y).Finite := fy.inter_of_right _
    obtain ⟨c,hc,hmin⟩ := exists_min_image _ id hf ⟨a,ha⟩
    obtain ⟨d,hd,hmax⟩ := exists_max_image _ id hf ⟨b,hb⟩
    have hcd : c < d := (hmin _ ha).trans_lt (hab.trans_le (hmax _ hb))
    have cover : ∀ z ∈ Icc l r, z ∉ Icc c d → ∃ j, ω ∈ E j ∧ z ∈ cell j := by
      intro z hz hout
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hz)
      refine ⟨j,?_,hj⟩
      by_contra hj'
      obtain ⟨u,hu,v,hv,_,hsub⟩ := hgood j hj'
      exact hout (Icc_subset_Icc (hmin u hu) (hmax v hv) (hsub hj))
    have charge {Z : Set ℝ} (fz : Z.Finite) (hz : Z ⊆ Icc l r)
        (hk : ∀ j, ((Z ∩ cell j).ncard : ℝ) ≤ K j ω) :
        ((Z \ Icc c d).ncard : ℝ) ≤ windowCharge E K ω :=
      ncard_le_windowCharge fz.sdiff (fun z h => cover z (hz h.1) h.2) fun j =>
        le_trans (Nat.cast_le.mpr (ncard_le_ncard (inter_subset_inter sdiff_subset Subset.rfl)
          (fz.inter_of_left _))) (hk j)
    obtain ⟨h₁,h₂⟩ := hx.window_sandwich hy hl hr hs hcd hc hd
    exact ⟨le_trans (by exact_mod_cast h₁ : (↑(sInf D) : ℝ) ≤
      X.ncard + ((Y \ Icc c d).ncard : ℝ)) (add_le_add le_rfl (charge fy hy' hY)),
      le_trans (by exact_mod_cast h₂ : (X.ncard : ℝ) ≤
      ↑(sSup D) + ((X \ Icc c d).ncard : ℝ)) (add_le_add le_rfl (charge fx inter_subset_right hX))⟩
  · have cover : ∀ z ∈ Icc l r, ∃ i, ω ∈ E i ∧ z ∈ cell i := by
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hz)
      exact ⟨i,Classical.byContradiction fun he => h ⟨i,he⟩,hi⟩
    have hmin : sInf D ≤ Y.ncard :=
      csInf_le (OrderBot.bddBelow _) (show Y.ncard ∈ D from ⟨y,m,hl,hr,hy,rfl⟩)
    exact ⟨(Nat.cast_le.mpr hmin).trans ((ncard_le_windowCharge fy
      (fun z hz => cover z (hy' hz)) hY).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))),
      (ncard_le_windowCharge fx (fun z hz => cover z hz.2) hX).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

end OracleCount.GridCone
