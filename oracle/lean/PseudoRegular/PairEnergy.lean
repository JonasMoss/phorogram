module

public import PseudoRegular.PairSaving
import Mathlib.Tactic

/-! A uniform signal threshold discards at most a controlled number of pairs. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk HaarRisk

variable {f : ℝ → ℝ} {B : Bins} {P : Finset BinPair} {n : ℕ} {b : ℝ}

theorem BinPair.proper {p : BinPair} (hb : FreePartition B) (hp : p.cells ⊆ B) :
    0 ≤ p.left ∧ p.left < p.mid ∧ p.mid < p.right ∧ p.right ≤ 1 := by
  have hl := hb.proper (p.left,p.mid) (hp (by simp [cells]))
  have hr := hb.proper (p.mid,p.right) (hp (by simp [cells]))
  exact ⟨hl.1,hl.2.1,hr.2⟩

theorem pair_signal (h : H1Density f) (hn : 0 < n) (hb : FreePartition B)
    {p : BinPair} (hp : p.cells ⊆ B) (he : p.mid-p.left = p.right-p.mid)
    (hw : scale n * (p.mid-p.left) ≤ b) :
    trueEnergy (ext f) n p.left p.mid p.right ≤
      scale n * (2*b)^2 * ∑ e ∈ p.cells, cellInt (energy f) e := by
  obtain ⟨hl,hlm,hmr,hr⟩ := BinPair.proper hb hp
  have hlr := hlm.trans hmr
  have hd := bias_le_energy h.dens hlr.le
  have hs : (∫ x in p.left..p.right, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) =
      ∑ e ∈ p.cells, cellInt (energy f) e := by
    rw [BinPair.cells,Finset.sum_insert (by simp [hlm.ne]),Finset.sum_singleton]
    unfold cellInt energy
    rw [intervalIntegral.integral_of_le hlr.le,intervalIntegral.integral_of_le hlm.le,
      intervalIntegral.integral_of_le hmr.le,← setIntegral_union (show Disjoint (Ioc p.left p.mid) (Ioc p.mid p.right) from disjoint_left.mpr fun _ h1 h2 => h2.1.not_ge h1.2)
        measurableSet_Ioc (h.sq.1.mono_set (Ioc_subset_Ioc hl (hmr.le.trans hr)))
        (h.sq.1.mono_set (Ioc_subset_Ioc (hl.trans hlm.le) hr)),
      Ioc_union_Ioc_eq_Ioc hlm.le hmr.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      rw [indicator_of_mem (Ioc_subset_Ioc hl hr hx)]
  rw [hs] at hd
  have ht := scale_pos hn
  have hmul : (n:ℝ)*(p.right-p.left)^2 ≤ scale n * (2*b)^2 := by
    rw [← scale_cube,show scale n ^ 3 * (p.right-p.left)^2 =
      scale n * (scale n * (p.right-p.left))^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le (sub_nonneg.mpr hlr.le))
      (by linarith [congrArg (fun z => scale n * z) he]) 2) ht.le
  unfold trueEnergy
  refine le_trans (mul_le_mul_of_nonneg_left (c := (p.right-p.left)^2 * ∑ e ∈ p.cells, cellInt (energy f) e) ?_ (Nat.cast_nonneg n)) ?_
  · exact (sub_le_self _ (bias_nonneg hmr.le)).trans
      ((sub_le_self _ (bias_nonneg hlm.le)).trans hd)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (Finset.sum_nonneg fun e hx =>
    cell_nonneg (fun _ _ => sq_nonneg _) hb (hp hx))

theorem pair_signal_sum (h : H1Density f) (hn : 0 < n) (hb : FreePartition B)
    (hp : ∀ p ∈ P, p.cells ⊆ B) (he : ∀ p ∈ P, p.mid-p.left = p.right-p.mid)
    (hd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells)
    (hw : ∀ p ∈ P, scale n * (p.mid-p.left) ≤ b) :
    ∑ p ∈ P, trueEnergy (ext f) n p.left p.mid p.right ≤
      scale n * (2*b)^2 * totalEnergy f := by
  classical
  have ht := scale_pos hn
  refine (Finset.sum_le_sum (fun p hx => pair_signal h hn hb (hp p hx) (he p hx)
    (hw p hx))).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_biUnion hd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : ∑ e ∈ B, cellInt (energy f) e = totalEnergy f := sum_cells h.sq hb
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hp)
    (fun e hx _ => cell_nonneg (fun _ _ => sq_nonneg _) hb hx)


/-- Thin the candidate list to a prescribed cap after excluding high signal.
The threshold depends only on the width bound, the target fraction and f. -/
theorem thin_pairs (h : H1Density f) (hn : 0 < n) (hb : FreePartition B)
    (hp : ∀ p ∈ P, p.cells ⊆ B) (he : ∀ p ∈ P, p.mid-p.left = p.right-p.mid)
    (hd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells)
    (hw : ∀ p ∈ P, scale n * (p.mid-p.left) ≤ b)
    {γ α D : ℝ} (hγα : γ ≤ α) (hD : 0 < D) (hs : (2*b)^2 * totalEnergy f ≤ D*α)
    (hbig : 1 ≤ γ*scale n) (hc : 3*α*scale n ≤ P.card) :
    ∃ Q : Finset BinPair, Q ⊆ P ∧ γ*scale n ≤ Q.card ∧ (Q.card:ℝ) ≤ 2*γ*scale n ∧
      ∀ p ∈ Q, trueEnergy (ext f) n p.left p.mid p.right ≤ D := by
  classical
  let E (p : BinPair) := trueEnergy (ext f) n p.left p.mid p.right
  let A := P.filter fun p => E p ≤ D
  have ht := scale_pos hn
  have hbad : ((P \ A).card:ℝ) ≤ α * scale n := by
    apply le_of_mul_le_mul_left _ hD
    calc
      _ = ∑ _p ∈ P \ A, D := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ p ∈ P \ A, E p := by
        refine Finset.sum_le_sum fun p hx => ?_
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
        exact le_of_not_ge fun hh => h2 (Finset.mem_filter.mpr ⟨h1,hh⟩)
      _ ≤ ∑ p ∈ P, E p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hx _ => ?_
        obtain ⟨_,hl,hr,_⟩ := BinPair.proper hb (hp p hx)
        exact trueEnergy_nonneg h.dens.cont n hl hr
      _ ≤ _ := pair_signal_sum h hn hb hp he hd hw
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs ht.le]
  have hsub : A ⊆ P := Finset.filter_subset _ _
  have hcard : ((P \ A).card:ℝ) + A.card = P.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hsize : ⌈γ*scale n⌉₊ ≤ A.card := Nat.ceil_le.mpr (by linarith [mul_le_mul_of_nonneg_right hγα ht.le])
  obtain ⟨Q,hq,hq'⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨Q,hq.trans hsub,?_,?_,fun p hx => (Finset.mem_filter.mp (hq hx)).2⟩
  · rw [hq']; exact Nat.le_ceil _
  · rw [hq']
    linarith [Nat.ceil_lt_add_one (show 0 ≤ γ*scale n by linarith)]

end OracleCount.PseudoRegular
