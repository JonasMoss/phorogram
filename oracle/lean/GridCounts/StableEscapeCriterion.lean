module
public import GridCounts.StableEscapeGap
import Mathlib.Tactic

/-! # The remaining test on ordered runs with repeated large discrepancies

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The height threshold can be arbitrarily large. Fix it before the
piece length, then take arbitrarily many pieces at that same length.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def StableEscape : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∃ᶠ A : ℝ in atTop, ∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∀ c₀ > (0:ℝ), ∃ c > (0:ℝ), c ≤ c₀ ∧
      ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧
          let L := ((m*k:ℕ):ℝ)*u
          let t := (1/u)^((1:ℝ)/5)
          L ≤ R ∧ lineLaw.real (escapeGap (m*k) M N u (δ*L*u) (c/t^4) (A/t^4) (ε*L*t)) ≤ 1-q

theorem StableEscape.stableWindow (hf : StableEscape) : StableWindow := by
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨q,hq,hfm⟩ := hf _ hε'
  refine ⟨q/2,half_pos hq,(hfm.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,hA⟩,hm⟩
  obtain ⟨A,hmany,hA⟩ := (hA.and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨M₀,_,h⟩ := stable_escape hR hA hε' (half_pos hq)
  obtain ⟨M,hN,hM⟩ := (hmany.and_eventually (eventually_ge_atTop M₀)).exists
  obtain ⟨N,hmarg,hN⟩ := (hN.and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨c₀,hc₀,g,hg,hg'⟩ := h M hM N hN
  obtain ⟨c,_,hmarg',d,hd,hk⟩ := hmarg c₀ hc₀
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
  exact (measureReal_mono (hc.near (div_le_div_of_nonneg_right hmarg' (by positivity : 0 ≤ t^4))
    hu (Nat.mul_pos hm hk') (hmle (min_le_left g d))
    (hmle (min_le_right g d)) _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE hf).trans_eq (by ring)))

theorem NoJump.stableEscape (hj : NoJump) : StableEscape := by
  intro ε hε
  obtain ⟨B,_,d,hd,hn⟩ := hj.near_uniform (half_pos hε) (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    eventually_gt_atTop (0:ℕ)] with m hmB hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := (m:ℝ)*(2*m)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  refine ⟨R,hR,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  obtain ⟨M₀,_,h⟩ := stable_escape hR hA (half_pos hε) (show (0:ℝ) < 1/4 by norm_num)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop M₀] with M hM
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  intro c₀ hc₀
  obtain ⟨c,hc',g,hg,hc⟩ := h M hM N hN
  refine ⟨min c c₀,lt_min hc' hc₀,min_le_right _ _,min g d,lt_min hg hd,?_⟩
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
  change lineLaw.real (escapeGap _ M N u (min g d*L*u) (min c c₀/t^4) (A/t^4) (ε*L*t)) ≤ _
  rw [show ε*L*t = ε/2*L*t + ε/2*L*t by ring]
  exact (measureReal_mono (hs.escape (div_le_div_of_nonneg_right (min_le_left c c₀)
    (by positivity : 0 ≤ t^4)) hu' hd' (hmle (min_le_left g d))
    (hmle (min_le_right g d)) _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE (hn _ (hmB.trans hmL))).trans (by norm_num)))

theorem noJump_iff_stableEscape : NoJump ↔ StableEscape :=
  ⟨NoJump.stableEscape,fun h => h.stableWindow.noJump⟩

end OracleCount.GridCone
