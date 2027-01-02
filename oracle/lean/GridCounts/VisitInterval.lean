module
public import GridCounts.VisitCell
public import GridCounts.VisitCount
public import GridCounts.VisitSlope
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! # Counts on intervals of arbitrary length

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i) and (ii).
Cover the interval by closed cells of physical width at most 1/τ.
This permits longer cells in flat regions without changing the fit.
Only the cells need to have probability at most one half.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem BoundedSlope.restrict {q : ℝ → ℝ} {L U D l u : ℝ}
    (h : BoundedSlope L U D q) (hl : L ≤ l) (hu : u ≤ U) : BoundedSlope l u D q :=
  ⟨h.nonneg,h.cont.mono (Icc_subset_Icc hl hu),h.diff.mono (Ioo_subset_Ioo hl hu),
    fun _ ht => h.bound _ (Ioo_subset_Ioo hl hu ht)⟩

variable {n r : ℕ} {τ T G a L U D E β₀ Q : ℝ} {f : ℝ → ℝ}

private theorem tile_bound {P : Measure ℝ} [IsProbabilityMeasure P]
    (ht : 0 < τ) (hg : 0 < G) (hf : BoundedSlope L U E f) (hQ : 1 ≤ Q)
    (h : ∀ {l : ℝ} {N : ℕ}, 1 ≤ N → L ≤ l → l+N/G ≤ U → τ*((l+N/G)-l) ≤ 1 →
      BoundedSlope l (l+N/G) E f →
      Integrable (fun z => (visitMax n T G l l (l+N/G) D β₀ z)^2) (iidLaw P n) ∧
      (∫ z, (visitMax n T G l l (l+N/G) D β₀ z)^2 ∂iidLaw P n) ≤ Q^2) (a : ℝ) (i : Fin r) :
    ∃ V : (Fin n → ℝ) → ℝ, (∀ z, 0 ≤ V z) ∧ Integrable (fun z => V z ^ 2) (iidLaw P n) ∧
      (∫ z, V z ^ 2 ∂iidLaw P n) ≤ Q^2 ∧ ∀ z x j, VisitFit z T G a L U D β₀ x j →
        ((x '' Iic j ∩ windowCell τ L U i).ncard : ℝ) ≤ V z := by
  have hsub {z : Fin n → ℝ} {x j} (hx : VisitFit z T G a L U D β₀ x j) :
      x '' Iic j ∩ windowCell τ L U i ⊆ latticeSites a (1/G) ∩ windowCell τ L U i := by
    obtain ⟨q,β,_,_,hp⟩ := hx
    refine inter_subset_inter ?_ Subset.rfl
    rintro _ ⟨k,hk,rfl⟩
    exact hp.mem _ hk
  rcases windowCell_grid ht hg a L U i with h1 | ⟨l,N,hN,hl,hu,hlen,hshift,hspan⟩
  · refine ⟨fun _ => 1,fun _ => zero_le_one,integrable_const _,?_,?_⟩
    · simpa using one_le_pow₀ (n := 2) hQ
    intro z x j hx
    change ((_ : ℕ) : ℝ) ≤ 1
    exact_mod_cast (ncard_le_ncard (hsub hx) (sampleSites_finite a _ _ (by positivity))).trans h1
  obtain ⟨hi,hm⟩ := h hN hl hu hlen (hf.restrict hl hu)
  refine ⟨_,visitMax_nonneg,hi,hm,?_⟩
  intro z x j hx
  have hv : VisitFit z T G l l (l+N/G) D β₀ x j := by
    obtain ⟨q,β,hs,hb,hp⟩ := hx
    exact ⟨q,β,hs.restrict hl hu,hb,by rw [hshift]; exact hp⟩
  refine le_trans (Nat.cast_le.mpr (ncard_le_ncard ?_
    (((finite_Iic j).image x).inter_of_left _))) (hv.le_visitMax hg)
  exact fun y hy => ⟨hy.1,hspan (hsub hx hy)⟩

theorem visit_tiling {P : Measure ℝ} [IsProbabilityMeasure P] (ht : 0 < τ) (hg : 0 < G)
    (hf : BoundedSlope L U E f) (hQ : 1 ≤ Q) (hr : 0 < r) (hw : τ*(U-L) ≤ r)
    (h : ∀ {l : ℝ} {N : ℕ}, 1 ≤ N → L ≤ l → l+N/G ≤ U → τ*((l+N/G)-l) ≤ 1 →
      BoundedSlope l (l+N/G) E f →
      Integrable (fun z => (visitMax n T G l l (l+N/G) D β₀ z)^2) (iidLaw P n) ∧
      (∫ z, (visitMax n T G l l (l+N/G) D β₀ z)^2 ∂iidLaw P n) ≤ Q^2) :
    Integrable (fun z => visitMax n T G a L U D β₀ z ^ 2) (iidLaw P n) ∧
      (∫ z, visitMax n T G a L U D β₀ z ^ 2 ∂iidLaw P n) ≤ (r*Q)^2 := by
  choose V h0 hi hm hv using tile_bound (r := r) ht hg hf hQ h a
  have hle (z) : visitMax n T G a L U D β₀ z ^ 2 ≤ (r:ℝ) * ∑ i, V i z ^ 2 := by
    have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => V i z)
    rw [Finset.card_univ,Fintype.card_fin] at hsum
    have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h0 i z)
    refine le_trans (pow_le_pow_left₀ (visitMax_nonneg _) (visitMax_le hg hn ?_) _) hsum
    intro x j hx
    have hc := ncard_le_ncard (inter_subset_inter (Subset.refl (x '' Iic j))
      (windowCell_cover ht hr hw)) (((finite_Iic j).image x).inter_of_left _)
    rw [inter_iUnion] at hc
    refine (Nat.cast_le.mpr (hc.trans (ncard_iUnion_le_of_fintype _))).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => hv i z x j hx
  have hint := (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (r:ℝ)
  have hi' : Integrable (fun z => visitMax n T G a L U D β₀ z ^ 2) (iidLaw P n) :=
    hint.mono' ((visitMax_meas hg).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hi',(integral_mono hi' hint hle).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hm i) (Nat.cast_nonneg r)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end OracleCount.GridCone
