module
public import GridCounts.VisitCountMax
public import GridCounts.WindowMaximum
import Mathlib.Tactic

/-! # Restricting a window cell to its lattice sites

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i) and Corollary 3.
The first and last sites in a cell are deterministic. When distinct,
they delimit a nonempty grid of full spacings on which the visit
maximum dominates every window fit.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ D : ℝ}

private theorem cellMax_le_of_bound {z : Fin n → ℝ} {i : Fin r} {R : ℝ}
    (hr : 0 ≤ R) (h : ∀ q β x j, WindowFit z T G β₀ a A B L U σ q β x j →
      ((x '' Iic j ∩ windowCell T L U i).ncard : ℝ) ≤ R) :
    cellMax T G β₀ a A B L U σ i z ≤ R := by
  refine le_trans ?_ (Nat.floor_le hr)
  refine Nat.cast_le.mpr (csSup_le ⟨0,Or.inl rfl⟩ ?_)
  rintro k (rfl|⟨q,β,x,j,hx,rfl⟩)
  · exact Nat.zero_le _
  · exact Nat.le_floor (h q β x j hx)

private theorem lattice_rebase {l u : ℝ} (hl : l ∈ latticeSites a u) :
    latticeSites l u = latticeSites a u := by
  obtain ⟨k,rfl⟩ := hl
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨k+j,by push_cast; ring⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-k,by push_cast; ring⟩

theorem windowCell_grid (ht : 0 < T) (hg : 0 < G) (a L U : ℝ) (i : Fin r) :
    (latticeSites a (1/G) ∩ windowCell T L U i).ncard ≤ 1 ∨
    ∃ (l : ℝ) (N : ℕ), 1 ≤ N ∧ L ≤ l ∧ l+N/G ≤ U ∧ T*((l+N/G)-l) ≤ 1 ∧
      latticeSites l (1/G) = latticeSites a (1/G) ∧
      latticeSites a (1/G) ∩ windowCell T L U i ⊆ Icc l (l+N/G) := by
  let S := latticeSites a (1/G) ∩ windowCell T L U i
  have hf : S.Finite := sampleSites_finite a _ _ (by positivity)
  by_cases h : S.Subsingleton
  · exact Or.inl ((ncard_le_one_iff hf).mpr (fun hy hz => h hy hz))
  right
  have hne := (not_subsingleton_iff.mp h).nonempty
  obtain ⟨l,hl,hmin⟩ := exists_min_image S id hf hne
  obtain ⟨u,hu,hmax⟩ := exists_max_image S id hf hne
  have hspan : S ⊆ Icc l u := fun y hy => ⟨hmin y hy,hmax y hy⟩
  have hlu : l < u := by
    by_contra! hul
    apply h
    intro y hy y' hy'
    exact le_antisymm ((hspan hy).2.trans (hul.trans (hspan hy').1))
      ((hspan hy').2.trans (hul.trans (hspan hy).1))
  have hal : L ≤ l := (le_add_of_nonneg_right (by positivity)).trans hl.2.1
  have hub : u ≤ U := hu.2.2.trans (min_le_left _ _)
  have hlen : T*(u-l) ≤ 1 := by
    apply (le_div_iff₀' ht).mp
    have hu' : u ≤ L+((i.val:ℝ)+1)/T := hu.2.2.trans (min_le_right _ _)
    rw [add_div] at hu'
    linarith [hl.2.1]
  have hshift := lattice_rebase hl.1
  obtain ⟨k,hk⟩ := show u ∈ latticeSites l (1/G) by rw [hshift]; exact hu.1
  change l+1/G*k = u at hk
  rw [one_div,inv_mul_eq_div] at hk
  have hk' : 0 < k := by
    have hpos : 0 < (k:ℝ)/G := by linarith
    exact_mod_cast (show (0:ℝ) < k by simpa using (lt_div_iff₀ hg).mp hpos)
  have he : l+k.toNat/G = u := by
    rw [show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk'.le]
    exact hk
  exact ⟨l,k.toNat,by omega,hal,by rw [he]; exact ⟨hub,hlen,hshift,hspan⟩⟩

/-- The same grid works simultaneously for all samples and all fits. -/
theorem cellMax_le_visitMax_or_one (ht : 0 < T) (hg : 0 < G) (hL : A ≤ L) (hU : U ≤ B)
    (hs : ∀ q, PhysicalSlope A B σ q → ∀ u v, A ≤ u → u < v → v ≤ B → BoundedSlope u v D q)
    (i : Fin r) :
    (∀ z : Fin n → ℝ, cellMax T G β₀ a A B L U σ i z ≤ 1) ∨
    ∃ (l : ℝ) (N : ℕ), 1 ≤ N ∧ A ≤ l ∧ l+N/G ≤ B ∧ T*((l+N/G)-l) ≤ 1 ∧
      ∀ z, cellMax T G β₀ a A B L U σ i z ≤ visitMax n T G l l (l+N/G) D β₀ z := by
  let S := latticeSites a (1/G) ∩ windowCell T L U i
  have hf : S.Finite := sampleSites_finite a _ _ (by positivity)
  have hsub {z : Fin n → ℝ} {q β x j} (hx : WindowFit z T G β₀ a A B L U σ q β x j) :
      x '' Iic j ∩ windowCell T L U i ⊆ S := by
    refine inter_subset_inter ?_ Subset.rfl
    rintro _ ⟨k,hk,rfl⟩
    exact hx.best.mem _ hk
  rcases windowCell_grid ht hg a L U i with h1 | ⟨l,N,hN,hl,hu,hlen,hshift,hspan⟩
  · left
    intro z
    refine cellMax_le_of_bound zero_le_one fun q β x j hx => ?_
    exact_mod_cast (ncard_le_ncard (hsub hx) hf).trans h1
  have hlu : l < l+N/G := lt_add_of_pos_right _ (by positivity)
  have hal := hL.trans hl
  have hub := hu.trans hU
  refine Or.inr ⟨l,N,hN,hal,hub,hlen,fun z => cellMax_le_of_bound (visitMax_nonneg z) ?_⟩
  intro q β x j hx
  have hv : VisitFit z T G l l (l+N/G) D β₀ x j :=
    ⟨q,β,hs q hx.slope l _ hal hlu hub,hx.price,by rw [hshift]; exact hx.best⟩
  refine le_trans (Nat.cast_le.mpr (ncard_le_ncard ?_
    (((finite_Iic j).image x).inter_of_left _))) (hv.le_visitMax hg)
  exact fun y hy => ⟨hy.1,hspan (hsub hx hy)⟩

end OracleCount.GridCone
