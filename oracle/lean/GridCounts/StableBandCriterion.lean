module
public import GridCounts.StableBandOrder
public import GridCounts.StableOrderCriterion
import Mathlib.Tactic

/-! # One choice of height and length suffices for the ordered count test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both parameters may depend on the block count, without an upper bound or an order of choice. The event still compares every near minimizer to every optimum and the cost allowance must be fixed before the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def StableBand : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∃ M : ℕ, 0 < M ∧ ∃ A > (0:ℝ),
      ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧
          let L := ((m*k:ℕ):ℝ)*u
          let t := (1/u)^((1:ℝ)/5)
          L ≤ R ∧ lineLaw.real (orderedGap (m*k) M u (δ*L*u) (A/t^4) (ε*L*t)) ≤ 1-q

theorem StableBand.stableWindow (hf : StableBand) : StableWindow := by
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨q,hq,hfm⟩ := hf _ hε'
  refine ⟨q/2,half_pos hq,(hfm.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,M,hM,A,hA,d,hd,hk⟩,hm⟩
  obtain ⟨g,hg,hg'⟩ := stable_band_order hR hA hM hε' (half_pos hq)
  refine ⟨min g d,lt_min hg hd,?_⟩
  filter_upwards [hg',hk,self_mem_nhdsWithin] with u hg' hk hu
  change 0 < u at hu
  obtain ⟨k,hk,hr,hf⟩ := hk
  let L := ((m*k:ℕ):ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm).trans_le hk) hu.le)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hk)
  obtain ⟨E,hE,hc⟩ := hg' _ (Nat.mul_pos hm hk') hl hr
  have hmle {a b : ℝ} (h : a ≤ b) : a*L*u ≤ b*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  refine ⟨k,hk,?_⟩
  change lineLaw.real (nearGap _ u (min g d*L*u) (ε*L*t)) ≤ _
  rw [show ε*L*t = 2*(ε/4*L*t + ε/4*L*t) by ring]
  exact (measureReal_mono (hc.near le_rfl
    hu (Nat.mul_pos hm hk') (hmle (min_le_left g d))
    (hmle (min_le_right g d)) _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE hf).trans_eq (by ring)))

theorem NoJump.stableBand (hj : NoJump) : StableBand := by
  intro ε hε
  obtain ⟨q,hq,h⟩ := hj.stableOrdered ε hε
  refine ⟨q,hq,h.mono ?_⟩
  rintro m ⟨R,hR,hM⟩
  obtain ⟨M,hc,hM'⟩ := (hM.and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨A,hA,_,h⟩ := hc 1 one_pos
  exact ⟨R,hR,M,hM',A,hA,h⟩

theorem noJump_iff_stableBand : NoJump ↔ StableBand :=
  ⟨NoJump.stableBand,fun h => h.stableWindow.noJump⟩

end OracleCount.GridCone
