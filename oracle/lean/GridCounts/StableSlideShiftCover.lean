module
public import GridCounts.StableCellOsc
import Mathlib.Tactic

/-! # Covering shifted oscillations by three neighboring cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the block length is N times the shift and lies on the lattice, the
lattice of mesh u/N contains both the sampled sites and the shifted origins.
Each block index accounts for at most N shifted origins.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem slide_close {g L b r : ℝ} {W : ℝ → ℝ} (hL : 0 < L) (hr : 0 < r)
    (hm : ¬cellOsc g (-L+b) L r W) (h₀ : ¬cellOsc g (0+b) L r W)
    (hp : ¬cellOsc g (L+b) L r W) (hb : b ∈ latticeSites 0 g) (hc : L+b ∈ latticeSites 0 g) :
    ∀ v ∈ latticeSites 0 g, -L+b ≤ v → v ≤ L+b+L → |W v-W b| ≤ 2*(r*√L) := by
  have test (t : ℝ) (ht : ¬cellOsc g t L r W) (x : ℝ) (hx : x ∈ latticeSites 0 g)
      (h₁ : t ≤ x) (h₂ : x ≤ t+L) : |W x-W t| ≤ r*√L :=
    le_of_not_gt fun h => ht ⟨x,⟨hx,h₁,h₂⟩,h.le⟩
  rw [zero_add] at h₀
  intro v hv hl hu
  rw [two_mul]
  rcases le_total v b with h|h
  · refine (abs_sub_le _ (W (-L+b)) _).trans (add_le_add (test _ hm _ hv hl (by linarith)) ?_)
    rw [abs_sub_comm]
    exact test _ hm _ hb (by linarith) (by linarith)
  rcases le_total v (L+b) with h'|h'
  · exact (test _ h₀ _ hv h (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  exact (abs_sub_le _ (W (L+b)) _).trans (add_le_add (test _ hp _ hv h' hu)
    (test _ h₀ _ hc (by linarith) (by linarith)))

private theorem slide_refine {u y : ℝ} {N : ℕ} (hy : y ∈ latticeSites 0 u) (m : ℕ) :
    (m:ℝ)*y/N ∈ latticeSites 0 (u/N) := by
  obtain ⟨z,rfl⟩ := hy
  refine ⟨(m:ℤ)*z,?_⟩
  simp only [zero_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem slide_osc_cover {u h L r : ℝ} {N i : ℕ} {W : ℝ → ℝ}
    (hh : 0 < h) (hn : 3 ≤ N) (heq : L = N*h) (hlat : L ∈ latticeSites 0 u) (hr : 0 < r)
    (hbad : cellOsc u (i*h) L (5*r) W) :
    let b := (((i+2)/N:ℕ):ℝ)*L
    cellOsc (u/N) (-L+b) L r W ∨ cellOsc (u/N) (0+b) L r W ∨ cellOsc (u/N) (L+b) L r W := by
  let j := (i+2)/N
  intro b
  have hn₀ : 0 < N := by omega
  have hL : 0 < L := by rw [heq]; positivity
  have hl₁ : j*N ≤ i+2 := Nat.div_mul_le_self _ _
  have hr₁ : i+2 < j*N+N := Nat.lt_div_mul_add hn₀
  have hl₂ : (j:ℝ)*N ≤ (i:ℝ)+N := by exact_mod_cast (show j*N ≤ i+N by omega)
  have hr₂ : (i:ℝ) ≤ (j:ℝ)*N+N := by exact_mod_cast (show i ≤ j*N+N by omega)
  have hal : -L+b ≤ i*h := by
    change -L+j*L ≤ i*h
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hl₂ hh.le]
  have har : i*h ≤ L+b := by
    change i*h ≤ L+j*L
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hr₂ hh.le]
  have fine {y : ℝ} (hy : y ∈ latticeSites 0 u) (k : ℕ) : (k:ℝ)*y ∈ latticeSites 0 (u/N) := by
    have hf := slide_refine (N := N) hy (k*N)
    rwa [Nat.cast_mul,show (k:ℝ)*N*y/N = k*y by field_simp] at hf
  have ha : (i:ℝ)*h ∈ latticeSites 0 (u/N) := by
    have hf := slide_refine (N := N) hlat i
    rwa [heq,show (i:ℝ)*(N*h)/N = i*h by field_simp] at hf
  have hb : b ∈ latticeSites 0 (u/N) := fine hlat j
  have hc : L+b ∈ latticeSites 0 (u/N) := by
    change L+j*L ∈ _
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm L] using fine hlat (j+1)
  obtain ⟨z,⟨hzu,hz₁,hz₂⟩,hz⟩ := hbad
  have hz' : z ∈ latticeSites 0 (u/N) := by simpa only [Nat.cast_one,one_mul] using fine hzu 1
  by_contra! hno
  have cl := slide_close hL hr hno.1 hno.2.1 hno.2.2 hb hc
  have h₁ := cl _ ha hal (by linarith)
  have h₂ := cl _ hz' (hal.trans hz₁) (by linarith)
  linarith only [h₁,h₂,hz,abs_sub_le (W z) (W b) (W (i*h)),abs_sub_comm (W b) (W (i*h)),
    show 0 < r*√L by positivity]

theorem slide_cover_card {I A B C : Finset ℕ} {N : ℕ} (hn : 0 < N)
    (h : ∀ i ∈ I, (i+2)/N ∈ A ∨ (i+2)/N ∈ B ∨ (i+2)/N ∈ C) :
    I.card ≤ (A.card+B.card+C.card)*N := by
  have hc : I.card ≤ ((A ∪ B ∪ C) ×ˢ range N).card := by
    refine card_le_card_of_injOn (fun i => ((i+2)/N,(i+2)%N)) ?_ ?_
    · intro i hi
      refine mem_product.mpr ⟨?_,mem_range.mpr (Nat.mod_lt _ hn)⟩
      simp only [mem_union]
      exact or_assoc.mpr (h i hi)
    intro i _ j _ he
    obtain ⟨hd,hm⟩ := Prod.mk.inj he
    have hh : i+2 = j+2 := by
      rw [← Nat.div_add_mod (i+2) N,← Nat.div_add_mod (j+2) N,hd,hm]
    omega
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right N ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A B) _)))

end OracleCount.GridCone
