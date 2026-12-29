module
public import GridCounts.StableRimPool
import Mathlib.Tactic

/-! # Moving an unused site near a bin endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If a shift preserves an optimum omitting the site, it keeps the
site in the wider strip and cannot add any other point to the pool.
The bound on the pool size thus transfers to every such optimum.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u r s H H' B z d : ℝ} {W V : ℝ → ℝ} {hu : 0 < u} {sel : RimChoice}

theorem rimSource.near (he : rimSource hu r s H H' B z W sel) :
    stripNearSite (latticeSites 0 u) 0 r z H W := by
  refine ⟨he.1,?_⟩
  intro x j hx hb
  obtain ⟨e,he',hz⟩ := Finset.mem_biUnion.mp (he.2 hx hb).1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (sel.2 _ (Finset.mem_filter.mp he').1)
  obtain ⟨hz',hc⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,hl,hr⟩ := stripGrid_mem hu (Finset.mem_filter.mp hz').1
  change x i + u ≤ z at hl
  change z ≤ x (i+1) - u at hr
  exact ⟨i,(Finset.mem_Ico.mp hi).2,(lt_add_of_pos_right _ hu).trans_le hl,
    hr.trans_lt (sub_lt_self _ hu),hc⟩

private theorem rimPool_shift {x : ℕ → ℝ} {j : ℕ}
    (hx : Route (latticeSites 0 u) 0 r x j) (ho : ¬ UsesSite x j z)
    (hz : z ∈ latticeSites 0 u ∩ Icc 0 r)
    (hp : z ∈ rimPool hu s H W (sel.1 (routeEdges x j)))
    (hV : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, V a = raiseSite z d W a)
    (hd : 0 ≤ d) (hh : H+d ≤ H') :
    z ∈ rimPool hu s H' V (sel.1 (routeEdges x j)) ∧
      rimPool hu s H' V (sel.1 (routeEdges x j)) ⊆ rimPool hu s H' W (sel.1 (routeEdges x j)) := by
  have he {e} (h : e ∈ routeEdges x j) (p : ℝ) :
      splitChord V p e.1 e.2 = splitChord W p e.1 e.2 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hi' := (Finset.mem_Ico.mp hi).2
    have hne (a : ℕ) (ha : a ≤ j) : x a ≠ z := fun h => ho ⟨a,ha,h⟩
    simp only [splitChord,hV _ (hx.site hi'.le),hV _ (hx.site hi'),raiseSite,
      ite_eq_right (hne i hi'.le),ite_eq_right (hne (i+1) hi'),add_zero]
  obtain ⟨e,he',hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hg,hc⟩ := Finset.mem_filter.mp hp'
  constructor
  · refine Finset.mem_biUnion.mpr ⟨e,he',Finset.mem_filter.mpr ⟨hg,?_⟩⟩
    rw [he (sel.2 _ (Finset.mem_filter.mp he').1),hV z hz,raiseSite,ite_eq_left rfl,add_sub_right_comm]
    exact (abs_add_le ..).trans ((add_le_add hc (abs_of_nonneg hd).le).trans hh)
  intro v hv
  by_cases hvz : v = z
  · subst v
    exact Finset.mem_biUnion.mpr ⟨e,he',Finset.mem_filter.mpr
      ⟨hg,hc.trans ((le_add_of_nonneg_right hd).trans hh)⟩⟩
  obtain ⟨f,hf,hv'⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨hv₁,hv₂⟩ := Finset.mem_filter.mp hv'
  refine Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨hv₁,?_⟩⟩
  have hv₃ : v ∈ latticeSites 0 u ∩ Icc 0 r := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (sel.2 _ (Finset.mem_filter.mp hf).1)
    have hi' := (Finset.mem_Ico.mp hi).2
    obtain ⟨h,hl,hr⟩ := stripGrid_mem hu (Finset.mem_filter.mp hv₁).1
    change x i + u ≤ v at hl
    change v ≤ x (i+1) - u at hr
    exact ⟨h,(hx.site hi'.le).2.1.trans ((le_add_of_nonneg_right hu.le).trans hl),
      hr.trans ((sub_le_self _ hu.le).trans (hx.site hi').2.2)⟩
  rwa [he (sel.2 _ (Finset.mem_filter.mp hf).1),hV v hv₃,raiseSite,ite_eq_right hvz,add_zero] at hv₂

theorem rimSource.shift (hr : r ∈ latticeSites 0 u) (he : rimSource hu r s H H' B z W sel)
    (hV : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, V a = raiseSite z d W a) (hd : 2*H < d)
    (hd₀ : 0 ≤ d) (hh : H+d ≤ H') :
    rimTarget hu r s H' B z V sel ∧ ¬ rimSource hu r s H H' B z V sel := by
  have hs := sampleSites_finite 0 0 r hu
  have hl : (0:ℝ) ∈ latticeSites 0 u := ⟨0,by simp⟩
  refine ⟨?_,fun h => he.near.disjoint hs hl hr hV hd h.near⟩
  intro x j hx hb
  apply or_iff_not_imp_left.mpr
  intro ho
  have hw := (he.near.shift hs hl hr hV hd hx hb ho).1
  have hz := he.2 hx hw
  obtain ⟨h₁,h₂⟩ := rimPool_shift (sel:=sel) hx ho ⟨he.1.1,Ioo_subset_Icc_self he.1.2⟩ hz.1 hV hd₀ hh
  exact ⟨h₁,(Nat.cast_le.mpr (Finset.card_le_card h₂)).trans hz.2⟩

end OracleCount.GridCone
