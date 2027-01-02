module
public import GridCounts.StableShort
public import GridCounts.StableFarMeas
import Mathlib.Tactic

/-! # An equivalent test using only long stretches

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Arbitrarily large cutoffs M may be chosen after the window bound R.
In both directions the successful probability is bounded below by
a positive number independent of the block count and cutoff.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def StableFar : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∃ᶠ M : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧
        let L := ((m*k:ℕ):ℝ)*u
        L ≤ R ∧ lineLaw.real (farGap (m*k) M u (δ*L*u) (ε*L*(1/u)^((1:ℝ)/5))) ≤ 1-q

theorem StableFar.stableWindow (hf : StableFar) : StableWindow := by
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨q,hq,hfm⟩ := hf _ hε'
  refine ⟨q/2,half_pos hq,(hfm.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,hM⟩,hm⟩
  obtain ⟨M,⟨d,hd,hk⟩,hM⟩ := (hM.and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨g,hg,hg'⟩ := stable_short hR hM hε' (half_pos hq)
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
  exact (measureReal_mono (hc.near hu (Nat.mul_pos hm hk') (hmle (min_le_left g d))
    (hmle (min_le_right g d)) _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE hf).trans_eq (by ring)))

theorem stable_block_window {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ (m:ℝ) ≤ (k:ℝ)*u ∧
      (m:ℝ) ≤ ((m*k:ℕ):ℝ)*u ∧ ((m*k:ℕ):ℝ)*u ≤ (m:ℝ)*(2*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hk,hl,hr⟩ := jump_window_length hm' hu hu'
  refine ⟨_,hk,hl,?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact ⟨hl.trans (le_mul_of_one_le_left (by positivity) hm'),by gcongr⟩

theorem NoJump.stableFar (hj : NoJump) : StableFar := by
  intro ε hε
  obtain ⟨B,_,d,hd,hn⟩ := hj.near_uniform (half_pos hε) (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    eventually_gt_atTop (0:ℕ)] with m hmB hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := (m:ℝ)*(2*m)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  refine ⟨R,hR,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  obtain ⟨g,hg,hc⟩ := stable_short hR hM (half_pos hε) (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨min g d,lt_min hg hd,?_⟩
  filter_upwards [hn,hc,Ioo_mem_nhdsGT one_pos] with u hn hc hu
  obtain ⟨k,hk,hl,hmL,hL⟩ := stable_block_window hm hu.1 hu.2.le
  obtain ⟨E,hE,hs⟩ := hc _ (Nat.mul_pos hm hk) (hm'.trans hmL) hL
  let L := ((m*k:ℕ):ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have hp : 0 < L := (Nat.cast_pos.mpr hm).trans_le hmL
  have hu' := hu.1
  have hmle {a b : ℝ} (h : a ≤ b) : a*L*u ≤ b*L*u := by gcongr
  have hd' : 0 ≤ min g d*L*u := by positivity
  refine ⟨k,hl,hL,?_⟩
  change lineLaw.real (farGap _ M u (min g d*L*u) (ε*L*t)) ≤ _
  rw [show ε*L*t = ε/2*L*t + ε/2*L*t by ring]
  exact (measureReal_mono (hs.far hu' hd' (hmle (min_le_left g d))
    (hmle (min_le_right g d)) _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE (hn _ (hmB.trans hmL))).trans (by norm_num)))

theorem noJump_iff_stableFar : NoJump ↔ StableFar :=
  ⟨NoJump.stableFar,fun h => h.stableWindow.noJump⟩

end OracleCount.GridCone
