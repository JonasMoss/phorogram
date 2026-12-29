module
public import GridCounts.StableBlock
public import GridCounts.StableBlockMeas
import Mathlib.Tactic

/-! # Dependence of the block test on a finite window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The test uses only the route up to its final knot. Its contact sets
are unchanged by a constant translation of all window heights.
-/

open Finset
open Set (Icc)
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.BlockSpec

variable {P : BlockSpec} {W V : ℝ → ℝ} {x y : ℕ → ℝ} {j i k : ℕ}

private theorem sites_eq_of_points (r : ℕ) (h : ℝ)
    (he : ∀ i ≤ j, x i = y i)
    (hp : ∀ b i, i+P.d ≤ j → P.points b W x i = P.points b V y i) :
    P.sites W x j r h = P.sites V y j r h := by
  have hr (i) (hi : i+P.d ≤ j) : blockReady P.D P.d x i ↔ blockReady P.D P.d y i := by
    unfold blockReady
    rw [he i (by omega),he (i+P.d/2) (by omega),he _ hi]
  have hc (i) : P.clear W x j i ↔ P.clear V y j i := by
    refine and_congr_right fun hi => ?_
    rw [hr i hi,hp _ _ hi]
  have hl (i) : P.later W x j i ↔ P.later V y j i := by
    simp only [later,hc]
  have hlevel : P.level W x j r = P.level V y j r := by
    refine filter_congr fun i _ => and_congr_right fun hi => ?_
    rw [hr i hi,hl i,hp _ _ hi,hp _ _ hi]
  unfold sites
  rw [hlevel]
  exact biUnion_congr rfl fun i hi => hp _ _ (mem_filter.mp hi).2.1

theorem sites_congr (P : BlockSpec) (r : ℕ) (h : ℝ) {x y : ℕ → ℝ} {j : ℕ}
    {W : ℝ → ℝ} (he : ∀ i ≤ j, x i = y i) : P.sites W x j r h = P.sites W y j r h := by
  refine sites_eq_of_points r h he fun b i hi => ?_
  refine biUnion_congr rfl fun v hv => ?_
  have hv' := (mem_Ico.mp hv).2
  rw [he v (by omega),he (v+1) (by omega)]

private theorem points_add {c : ℝ} (h : ℝ) (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hi : i+P.d ≤ j)
    (he : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), V a = W a + c) :
    P.points h W x i = P.points h V x i := by
  refine biUnion_congr rfl fun v hv => ?_
  have hvj := (mem_Ico.mp hv).2.trans_le hi
  refine filter_congr fun z hz => ?_
  obtain ⟨hs,h₁,h₂⟩ := stripGrid_mem P.hu hz
  have ha := hx.site hvj.le
  have hb := hx.site hvj
  have hZ : z ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k) :=
    ⟨hs,by linarith only [ha.2.1,h₁,P.hu],by linarith only [hb.2.2,h₂,P.hu]⟩
  unfold splitChord
  rw [he _ hZ,he _ ha,he (x (v+1)) hb,add_sub_add_right_eq_sub]
  ring_nf

theorem witness_congr (P : BlockSpec) (k r : ℕ) (h z : ℝ) {W V : ℝ → ℝ} {c : ℝ}
    (he : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), V a = W a + c) :
    P.witness k r h z W ↔ P.witness k r h z V := by
  have he' : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), W a = V a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  refine exists_congr fun x => exists_congr fun j => and_congr_right fun hx => ?_
  have hp : P.sites W x j r h = P.sites V x j r h :=
    sites_eq_of_points r h (fun _ _ => rfl) (fun b _ hi => points_add b hx hi he)
  rw [hp]
  exact and_congr_left fun _ => ⟨hx.best_height_shift he,hx.best_height_shift he'⟩

end OracleCount.GridCone.BlockSpec
