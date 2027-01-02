module
public import GridCounts.WindowChainBins
public import GridCounts.WindowChainLabels
public import GridCounts.ConeDensityLimit
import Mathlib.Tactic

/-! # The bin states on an ordinary sample grid

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Retain every
pair of endpoints among N+1 consecutive grid sites in [0,1], and
each possible hit count from 0 to n. The grid starts at a and has
physical spacing 1/G. Lengths in the chain estimates use units 1/T.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- A nonempty bin with local endpoint indices and a count. -/
abbrev GridBinLabel (n N : ℕ) :=
  {p : Fin N × Fin (N+1) // p.1.val < p.2.val} × Fin (n+1)

/-- The local grid and the lower density bound for converting lengths to rates. -/
structure SampleChainGrid (f : ℝ → ℝ) (n N : ℕ) (a T G m : ℝ) : Prop where
  hf : ContinuousOn f (Icc 0 1)
  hm : 0 < m
  hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x
  ha : 0 ≤ a
  h1 : a+(N:ℝ)/G ≤ 1
  hT : 0 < T
  hG : 0 < G
  hn : T^3 = (n:ℝ)

namespace SampleChainGrid

variable {f : ℝ → ℝ} {n N : ℕ} {a T G m : ℝ} (h : SampleChainGrid f n N a T G m)

include h in
theorem rate_lower {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    m*T^2*((↑(j-i:ℕ):ℝ)/(G/T)) ≤
      (n:ℝ)*(densLaw f).real (Ioc (a+i/G) (a+j/G)) := by
  have hg := h.hG
  have ht := h.hT
  have h0 : 0 ≤ a+i/G := add_nonneg h.ha (by positivity)
  have hb : a+i/G ≤ a+j/G := by gcongr
  have h1 : a+j/G ≤ 1 := le_trans (by gcongr) h.h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (densLaw_lower h.hf h.hm h.hl h0 hb h1)
    (Nat.cast_nonneg n))
  rw [Nat.cast_sub hij.le,← h.hn]
  exact le_of_eq (by field_simp; ring)

/-- All positive-length grid bins, including bins with zero observations. -/
def bins : ChainBins (GridBinLabel n N) (densLaw f) n (G/T) T m ((N:ℝ)/(G/T)) where
  left x := a+(x.1.val.1.val:ℝ)/G
  right x := a+(x.1.val.2.val:ℝ)/G
  cells x := x.1.val.2.val-x.1.val.1.val
  hits x := x.2.val
  ordered x := by
    have hg := h.hG
    have hx := x.1.property.le
    gcongr
  pos x := Nat.sub_pos_of_lt x.1.property
  bounded x := by
    have hl := div_pos h.hG h.hT
    have hx : x.1.val.2.val-x.1.val.1.val ≤ N :=
      (Nat.sub_le _ _).trans (Nat.le_of_lt_succ x.1.val.2.isLt)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx) hl.le
  mass x := h.rate_lower x.1.property (Nat.le_of_lt_succ x.1.val.2.isLt)
  same x y hleft hcells := by
    have hi : x.1.val.1.val = y.1.val.1.val := by
      exact_mod_cast (div_left_inj₀ h.hG.ne').mp (add_left_cancel hleft)
    have hj : x.1.val.2.val = y.1.val.2.val := by
      have := x.1.property
      have := y.1.property
      omega
    exact ⟨by rw [hj],fun hk => Prod.ext
      (Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))) (Fin.ext hk)⟩

theorem starts_le : h.bins.starts ≤ N := by
  let start := fun i : Fin N => a+(i.val:ℝ)/G
  have hsub : Finset.univ.image h.bins.left ⊆ Finset.univ.image start := by
    intro l hl
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨x.1.val.1,Finset.mem_univ _,rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  simpa using (Finset.card_image_le (s := Finset.univ) (f := start))

theorem region_subset (x : GridBinLabel n N) :
    h.bins.region x ⊆ Ioc a (a+(N:ℝ)/G) := by
  have hg := h.hG
  have hx := Nat.le_of_lt_succ x.1.val.2.isLt
  apply Ioc_subset_Ioc
  · change a ≤ a+(x.1.val.1.val:ℝ)/G
    exact le_add_of_nonneg_right (by positivity)
  · change a+(x.1.val.2.val:ℝ)/G ≤ a+(N:ℝ)/G
    gcongr

theorem natural_length (x : GridBinLabel n N) :
    (h.bins.cells x:ℝ)/(G/T) = T*(h.bins.right x-h.bins.left x) := by
  have hg := h.hG
  have ht := h.hT
  simp only [bins,Nat.cast_sub x.1.property.le]
  field_simp
  ring

/-- Every pair of distinct ordered grid endpoints and every admissible
hit count actually occurs in the finite state space. -/
theorem exists_label {i j k : ℕ} (hij : i < j) (hj : j ≤ N) (hk : k ≤ n) :
    ∃ x : GridBinLabel n N, h.bins.left x = a+(i:ℝ)/G ∧
      h.bins.right x = a+(j:ℝ)/G ∧ h.bins.cells x = j-i ∧ h.bins.hits x = k := by
  let x : GridBinLabel n N :=
    (⟨(⟨i,hij.trans_le hj⟩,⟨j,Nat.lt_succ_of_le hj⟩),hij⟩,⟨k,Nat.lt_succ_of_le hk⟩)
  exact ⟨x,rfl,rfl,rfl,rfl⟩

end SampleChainGrid
end OracleCount.GridCone
