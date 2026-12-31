module
public import GridCounts.StableTollBandTest
import Mathlib.Tactic

/-! # Necessity of the intermediate length test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the price support bound and the uniform comparison between window
and lattice counts at opposite prices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem NoJump.stableTollBand (hj : NoJump) : StableTollBand := by
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [stable_bridge_uniform hε' (show (0:ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with m hm hm' c hc
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hj _ hε',Ioo_mem_nhdsGT one_pos] with d hj hd
  have hd₀ := hd.1
  have hd' := hd.2
  filter_upwards [hm,bridgeCube.eventually hj,Ioo_mem_nhdsGT one_pos] with u hm hj hu
  have hu₁ := hu.2
  replace hu := hu.1
  let k := ⌈(m:ℝ)/u⌉₊
  obtain ⟨hk',hk,_⟩ := jump_window_length (show 1 ≤ (m:ℝ) by exact_mod_cast hm') hu hu₁.le
  have hn : 0 < m*k := Nat.mul_pos hm' hk'
  obtain ⟨E,hE,he⟩ := hm k hk
  refine (measureReal_mono ?_).trans (hE.trans_eq (by norm_num))
  intro p hp
  by_contra hpe
  apply hp
  obtain ⟨x,hx,hx',hb⟩ := lineBins_attained hn hu 0 p
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hb
  have hr := hb.route hx hx'
  have hs := sampleSites_finite 0 0 (u*(m*k:ℕ)) hu
  refine ⟨x,_,hr,hb,(hr.toll_pair_band hs _ _ (Nat.ceil_pos.mpr (div_pos hc hd₀)) _).trans ?_⟩
  have heq := hr.toll_gain_pair (h:=d) hu hb
  dsimp only at heq
  rw [heq]
  refine (sub_nonneg.mp (priceGain_bounds hn hu d 0 p).1).trans ?_
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu (-d) p
  obtain ⟨z,hz⟩ := bridgeOpt_attained hn hu d p
  have h₁ := (abs_le.mp (he p hpe hy (by rw [abs_neg,abs_of_pos hd₀]; exact hd'))).2
  have h₂ := (abs_le.mp (he p hpe hz (by rw [abs_of_pos hd₀]; exact hd'))).1
  have h₃ : bridgeRate u (-d) - bridgeRate u d ≤ ε/3 := by
    unfold bridgeRate
    rw [← mul_sub]
    exact hj
  have hg : lineBinsGap (m*k) u d p ≤ ε*(((m*k:ℕ):ℝ)*u)*(1/u)^((1:ℝ)/5) := by
    unfold lineBinsGap
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ ((m*k:ℕ):ℝ)*u*(1/u)^((1:ℝ)/5) by positivity)]
  exact (mul_le_mul_of_nonneg_left hg (show 0 ≤ linePrice u d by
    unfold linePrice; positivity)).trans_eq (linePrice_window hu _ _ _)


end OracleCount.GridCone
