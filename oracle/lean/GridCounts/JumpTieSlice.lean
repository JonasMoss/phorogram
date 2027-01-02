module
public import GridCounts.PriceUnitMax
public import GridCounts.TieSlice
public import GridCounts.TieNeighbors
import Mathlib.Tactic

/-! # A height slice of the zero-price lattice problem

For oracle/notes/ratio-one-general.md §1, hypothesis (J), and §5,
Step 3a(c). At an interior site, two opposite increment shifts change
only that height. Apply the two-envelope estimate in lattice units.
-/

open Real Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {u d ε p l r : ℝ} {k : ℕ}

private theorem line_tie_card {s : Finset ℝ} (hu : 0 < u) (hlr : l ≤ r)
    (hs : ∀ a ∈ s, a ∈ latticeSites 0 u ∩ Icc l r) :
    (s.card:ℝ) ≤ (r-l)/u+1 := by
  refine (tie_card_interval (a := 0) (one_div_pos.mpr hu) hlr ?_).trans_eq ?_
  · simpa only [one_div,inv_inv] using hs
  · ring

theorem line_tie_volume (hs : (latticeSites 0 u ∩ Icc l r).Finite)
    (hu : 0 < u) (hd : 0 < d) (he : 0 ≤ ε) (hp : p ∈ latticeSites 0 u ∩ Icc l r)
    (N : ℝ → ℝ → ℝ) (M : ℝ → ℝ)
    (hN : ∀ z a, a ∈ latticeSites 0 u ∩ Icc l r → N z a = M a + if a=p then z else 0) :
    volume {z | SiteTie (latticeSites 0 u) l r p d ε (fee (N z) id 0)} ≤
      ENNReal.ofReal (2*((d/u+1)+(d/u+1)) * (4*√(ε*d))) := by
  have hl : ((leftSites hs p d).card:ℝ) ≤ d/u+1 := by
    refine (line_tie_card hu (sub_le_self p hd.le) ?_).trans_eq ?_
    · intro a ha
      obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp ha
      exact ⟨(hs.mem_toFinset.mp h).1,by linarith only [h₂],h₁.le⟩
    · ring
  have hr : ((rightSites hs p d).card:ℝ) ≤ d/u+1 := by
    refine (line_tie_card hu (le_add_of_nonneg_right (a := p) hd.le) ?_).trans_eq ?_
    · intro a ha
      obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp ha
      exact ⟨(hs.mem_toFinset.mp h).1,h₁.le,by linarith only [h₂]⟩
    · ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num)) (by positivity)))
  refine tie_slice hs hd he _ (fee M id 0)
    (fun a => 1/(p-a)) (fun a => 2*(M p-M a)/(p-a))
    (fun b => 1/(b-p)) (fun b => -2*(M b-M p)/(b-p)) ?_ ?_ ?_
  · intro z a ha b hb _ ha' hb'
    simp only [fee,energy,hN z a ha,hN z b hb,ite_eq_right ha',ite_eq_right hb',add_zero]
  · intro a ha
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp ha
    refine ⟨one_div_le_one_div_of_le (sub_pos.mpr h₁) h₂,?_⟩
    intro z
    simp only [fee,energy,hN z a (hs.mem_toFinset.mp h),hN z p hp,ite_eq_right h₁.ne,
      ite_true,add_zero]
    ring
  intro a ha
  obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp ha
  refine ⟨one_div_le_one_div_of_le (sub_pos.mpr h₁) h₂,?_⟩
  intro z
  simp only [fee,energy,hN z a (hs.mem_toFinset.mp h),hN z p hp,ite_eq_right h₁.ne',
    ite_true,add_zero]
  ring

theorem jump_site_index (hu : 0 < u) {a : ℝ} (ha : a ∈ latticeSites 0 u ∩ Icc 0 (u*k)) :
    ∃ i : Fin (k+1), u*i.val = a := by
  simpa only [one_div,inv_inv,div_inv_eq_mul,mul_comm] using
    (unit_site_idx (k := k) (y := a) (one_div_pos.mpr hu)
      (by simpa only [one_div,inv_inv] using ha.1)
      (by simpa only [one_div,div_inv_eq_mul,mul_comm] using ha.2))

theorem jump_readGrid (hu : 0 < u) (Y : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    readGrid (1/u) Y (u*i.val) = Y i := by
  simpa only [one_div,div_inv_eq_mul,mul_comm] using readGrid_knot (one_div_pos.mpr hu) Y i

/-- Moving the two increments adjacent to p changes the reconstructed
height at p by z, with all other window heights fixed. -/
theorem jump_shift (hu : 0 < u) (hp : p ∈ latticeSites 0 u ∩ Ioo 0 (u*k)) :
    ∃ i j : Fin k, i ≠ j ∧ ∀ (v : Fin k → ℝ) (z a : ℝ),
      a ∈ latticeSites 0 u ∩ Icc 0 (u*k) →
      readGrid (1/u) (gridPath (fun t => v t + if t = i then z else if t = j then -z else 0)) a =
        readGrid (1/u) (gridPath v) a + if a=p then z else 0 := by
  obtain ⟨m,hm⟩ := jump_site_index (k := k) hu (a := p) ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
  have hm₀ : 0 < m.val := Nat.cast_pos.mp
    (pos_of_mul_pos_right (hm.symm ▸ hp.2.1 : 0 < u*m.val) hu.le)
  have hmk : m.val < k := Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ hu).mp (hm.trans_lt hp.2.2))
  let i : Fin k := ⟨m.val-1,by omega⟩
  let j : Fin k := ⟨m.val,hmk⟩
  refine ⟨i,j,ne_of_lt (show i < j from Nat.sub_lt hm₀ one_pos),?_⟩
  intro v z a ha
  obtain ⟨t,rfl⟩ := jump_site_index hu ha
  clear ha
  simp only [jump_readGrid hu,← hm,mul_right_inj' hu.ne',Nat.cast_inj]
  unfold gridPath
  induction t using Fin.induction with
  | zero => simp [hm₀.ne]
  | succ t ih =>
    rw [Fin.partialSum_succ,Fin.partialSum_succ,ih]
    simp only [Fin.val_castSucc,Fin.val_succ,Fin.ext_iff,i,j]
    split_ifs <;> first | omega | ring

end OracleCount.GridCone
