module
public import GridCounts.StableVisitPack
public import GridCounts.StableLongBridgeMass
import Mathlib.Tactic

/-! # Covering the clipped duration by signed optimal starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A rival interval lies in the expanded intervals of the signed optimum
unless its start is far from every optimal knot. In that case one interval
of length at most D+d covers all rival intervals from the same cell.
-/

open Real MeasureTheory Finset
open scoped ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u L D d v : ℝ} {W f : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem Route.visit_mass_cover (hx : Route (latticeSites 0 u) 0 L x j)
    (ho : BestPath (latticeSites 0 u) (fee W id v) x j)
    (hy : Route (latticeSites 0 u) 0 L y m) (hD : 0 < D) (hd : 0 < d)
    (hf : Monotone f) (hl : ∀ a c : ℝ, |f a-f c| ≤ |a-c|) :
    volume.real (⋃ i ∈ range (m+1), Set.Ico (f (y i)) (f (y i+d))) ≤
      volume.real (⋃ i ∈ range (j+1), Set.Ico (f (x i-3*D)) (f (x i+d+3*D))) +
        (((occupiedCells D y m).filter (deepVisitAt u L D v W)).card:ℝ)*(D+d) := by
  let C := (occupiedCells D y m).filter (deepVisitAt u L D v W)
  let I (s : ℕ) := Set.Ico (f (x s-3*D)) (f (x s+d+3*D))
  let J (a : ℕ) := Set.Ico (f (a*D)) (f (a*D+D+d))
  have hsub : (⋃ i ∈ range (m+1), Set.Ico (f (y i)) (f (y i+d))) ⊆
      (⋃ s ∈ range (j+1), I s) ∪ (⋃ a ∈ C, J a) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := Set.mem_iUnion₂.mp hz
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h : ∃ s ≤ j, |y i-x s| ≤ 3*D
    · obtain ⟨s,hs,hc⟩ := h
      obtain ⟨h₁,h₂⟩ := abs_le.mp hc
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨s,mem_range.mpr (Nat.lt_succ_of_le hs),
        (hf (show x s-3*D ≤ y i by linarith)).trans hz.1,
        hz.2.trans_le (hf (by linarith))⟩)
    push Not at h
    have him : i < m := hi'.lt_of_ne (by
      rintro rfl
      have he := h j le_rfl
      rw [hx.right,hy.right,sub_self,abs_zero] at he
      linarith)
    have hfar : i ∈ farVisitAt u L D v W y m :=
      mem_filter.mpr ⟨mem_range.mpr him,x,j,hx,ho,h⟩
    have h₁ := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (hy.site hi').2.1 hD.le))
    have h₂ := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (y i/D))
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,hy.farVisitAt_cell hD hfar,
      (hf h₁).trans hz.1,hz.2.trans_le (hf (by linarith))⟩)
  have hI : volume (⋃ s ∈ range (j+1), I s) < ⊤ :=
    measure_biUnion_lt_top (f:=I) (range (j+1)).finite_toSet (fun _ _ => measure_Ico_lt_top)
  have hJ : volume (⋃ a ∈ C, J a) < ⊤ :=
    measure_biUnion_lt_top (f:=J) C.finite_toSet (fun _ _ => measure_Ico_lt_top)
  refine (measureReal_mono hsub (measure_union_lt_top hI hJ).ne).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measureReal_biUnion_finset_le C J).trans ?_
  change _ ≤ (C.card:ℝ)*(D+d)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  unfold J
  rw [Real.volume_real_Ico]
  refine max_le ((le_abs_self _).trans ((hl _ _).trans ?_)) (by positivity)
  rw [abs_of_nonneg (by linarith)]
  linarith

end OracleCount.GridCone
