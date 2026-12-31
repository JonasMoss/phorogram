module
public import GridCounts.StableBlockDistance
public import GridCounts.StableOrderRun
import Mathlib.Tactic

/-! # Transfer a low knot to one endpoint of the enclosing bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the first line on an ordered run as an affine reference. If both endpoints have large discrepancies of one sign, linear interpolation forces the same discrepancy near the middle.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r h A X H σ : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m i M : ℕ}

private theorem band_between {a p b u v : ℝ}
    (ha : H < σ*(splitChord W a u v-W a)) (hb : H < σ*(splitChord W b u v-W b))
    (hap : a < p) (hpb : p < b) :
    H < σ*(splitChord W p u v-splitChord W p a b) := by
  have hd := sub_pos.mpr (hap.trans hpb)
  have he : (b-a) * (σ*(splitChord W p u v-splitChord W p a b)) =
      (b-p) * (σ*(splitChord W a u v-W a)) + (p-a) * (σ*(splitChord W b u v-W b)) := by
    have hid : (b-a)*((p-a)/(b-a)) = p-a := mul_div_cancel₀ _ hd.ne'
    unfold splitChord
    simp only [div_eq_mul_inv] at hid ⊢
    linear_combination σ*(W a-W b)*hid
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [he]
  linarith only [mul_lt_mul_of_pos_left ha (sub_pos.mpr hpb),
    mul_lt_mul_of_pos_left hb (sub_pos.mpr hap)]

private theorem band_shift {a b c : ℝ} (hσ : |σ| = 1)
    (hb : |b-c| ≤ X^2) (ha : H < σ*(b-a)) : H-X^2 < σ*(c-a) := by
  have h : σ*(b-c) ≤ X^2 := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul,hσ,one_mul]
  linarith only [h,ha]

def bandEdges (W : ℝ → ℝ) (H : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range j).filter fun k => ∃ a ≤ m, x k < y a ∧ y a < x (k+1) ∧
    |W (y a)-splitChord W (y a) (x k) (x (k+1))| ≤ H

theorem Route.bandEdges_le (hx : Route S 0 r x j) (hy : Route S 0 r y m) (W : ℝ → ℝ) (H : ℝ) :
    (bandEdges W H x j y m).card ≤ (lowSites W H y m x j).card := by
  choose! f hf hl hr hh using fun k (hk : k ∈ bandEdges W H x j y m) => (mem_filter.mp hk).2
  refine card_le_card_of_injOn (fun k => y (f k)) (fun k hk => hy.lowSites_mem hx
    (hf k hk) (mem_range.mp (mem_filter.mp hk).1) (hl k hk) (hr k hk) (hh k hk)) ?_
  intro p hp q hq he
  change y (f p) = y (f q) at he
  exact hx.refine_unique (mem_range.mp (mem_filter.mp hp).1) (mem_range.mp (mem_filter.mp hq).1)
    (hl _ hp).le (hr _ hp) ((hl _ hq).le.trans_eq he.symm) (he.trans_lt (hr _ hq))

private theorem band_endpoint (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (ho : BestPath S (fee W id 0) x j) (hh : 0 < h) (hσ : |σ| = 1)
    (hi : i+M ≤ j) (hs : x (i+M)-x i ≤ X)
    (ha : ∀ k, i ≤ k → k < i+M → aboveBin W h σ (x k) (x (k+1)) y m)
    (hb : ∀ k, i ≤ k → k < i+M → k ∉ bandEdges W H x j y m)
    {a : ℕ} (ham : a ≤ m) (hl : x i < y a) (hr : y a < x (i+M)) :
    H-X^2 < σ*(splitChord W (y a) (x i) (x (i+1))-W (y a)) := by
  have ht : ∃ k, y a < x k := ⟨_,hr⟩
  have hk := Nat.find_spec ht
  have hk' := Nat.find_min' ht hr
  have hil := (hx.mono.lt_iff_lt (show i ≤ j by omega) (hk'.trans hi)).mp (hl.trans hk)
  generalize he : Nat.find ht = k at hk hk' hil
  cases k with
  | zero => omega
  | succ k =>
    have hk₀ : x k ≤ y a := le_of_not_gt (Nat.find_min ht (show k < Nat.find ht by omega))
    have hik : i ≤ k := by omega
    have hki : k < i+M := hk'
    have hkj := hki.trans_le hi
    have hh' := ha k hik hki
    have hk₁ : x k < y a := by
      refine hk₀.lt_of_ne ?_
      intro h
      obtain ⟨v,hv,h₁,h₂,_⟩ := hh'.1
      rw [h] at h₁ h₂
      have := (hy.mono.lt_iff_lt hv.le ham).mp h₁
      have := (hy.mono.lt_iff_lt ham (show v+1 ≤ m from hv)).mp h₂
      omega
    have hg : H < |W (y a)-splitChord W (y a) (x k) (x (k+1))| := by
      by_contra! h
      exact hb k hik hki (mem_filter.mpr ⟨mem_range.mpr hkj,a,ham,hk₁,hk,h⟩)
    have hp := hh'.2.2 a ham hk₁ hk
    have hsg : H < σ*(splitChord W (y a) (x k) (x (k+1))-W (y a)) := by
      rw [← neg_sub,mul_neg,← neg_mul,← abs_of_pos (hh.trans hp),abs_mul,abs_neg,hσ,one_mul]
      exact hg
    exact band_shift hσ (ho.chord_distance hik hkj
      ((sub_le_sub (hx.mono.monotoneOn (show k+1 ≤ j from hkj) hi hk') le_rfl).trans hs)
      hk₀ hk.le) hsg

theorem Route.band_transfer (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (ho : BestPath S (fee W id 0) x j) (hh : 0 < h) (hσ : |σ| = 1)
    (hi : i+M ≤ j) (hs : x (i+M)-x i ≤ X)
    (ha : ∀ k, i ≤ k → k < i+M → OracleCount.GridCone.aboveBin W h σ (x k) (x (k+1)) y m)
    {a p : ℕ} (ham : a < m) (hl : x i < y a) (hr : y (a+1) < x (i+M))
    (hp : y a < x p) (hp' : x p < y (a+1)) (hpj : p ≤ j)
    (hA : |W (x p)-splitChord W (x p) (y a) (y (a+1))| ≤ A)
    (hH : A+2*X^2 ≤ H) : ∃ k, i ≤ k ∧ k < i+M ∧ k ∈ bandEdges W H x j y m := by
  by_contra! hb
  have h₁ := band_endpoint hx hy ho hh hσ hi hs ha hb ham.le hl ((hy.inc _ ham).trans hr)
  have h₂ := band_endpoint hx hy ho hh hσ hi hs ha hb (show a+1 ≤ m from ham)
    (hl.trans (hy.inc _ ham)) hr
  have h₃ := band_between h₁ h₂ hp hp'
  have hip := (hx.mono.lt_iff_lt (show i ≤ j by omega) hpj).mp (hl.trans hp)
  have hpi := (hx.mono.lt_iff_lt hpj hi).mp (hp'.trans hr)
  have h₄ := ho.knot_distance hip.le hpj ((sub_le_sub (hx.mono hpj hi hpi).le le_rfl).trans hs)
  rw [abs_sub_comm] at h₄
  have h₅ := band_shift hσ h₄ h₃
  have h₆ := h₅.trans_le (le_abs_self _)
  rw [abs_mul,hσ,one_mul] at h₆
  linarith only [h₆,hA,hH]

end OracleCount.GridCone
