module
public import GridCounts.StablePinGap
public import GridCounts.StableBridgeUniform
public import GridCounts.StableFarCriterion
import Mathlib.Tactic

/-! # An equivalent test using only the cost of sparse endpoint constraints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the width cutoff arbitrarily large before the price and mesh.
For sufficiency a single fixed cutoff per block count is enough.
The successful price may be chosen after seeing the sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def StablePins : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∃ B > (0:ℝ), ∀ a > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧ ((m*k:ℕ):ℝ)*u ≤ R ∧
        lineLaw.real {p | ¬ pinSuccess (m*k) u B d a ε p} ≤ 1-q

theorem StablePins.stableWindow (hs : StablePins) : StableWindow := by
  intro v hv
  have hε : 0 < v/4 := by positivity
  obtain ⟨q,hq,hf⟩ := hs _ hε
  refine ⟨q/2,half_pos hq,(hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,B,_,hB⟩,hm⟩
  obtain ⟨a,ha,he⟩ := stable_pin_gap hR B hε (half_pos hq)
  obtain ⟨d,hd,hw⟩ := hB a ha
  refine ⟨d*(v/4),mul_pos hd hε,?_⟩
  filter_upwards [he,hw,self_mem_nhdsWithin] with u he hw hu
  change 0 < u at hu
  obtain ⟨k,hk,hr,hc⟩ := hw
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm).trans_le hk) hu.le)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hk)
  obtain ⟨E,hE,he⟩ := he _ (Nat.mul_pos hm hk') hl hr
  refine ⟨k,hk,(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hE hc).trans_eq (by ring)))⟩
  intro p hp
  refine or_iff_not_imp_left.mpr fun hpe h => he p hpe d hd h ?_
  rw [show 4*(v/4) = v by ring]
  exact hp

theorem NoJump.pin_control (hj : NoJump) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ a > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ B : ℝ, pinSuccess (m*k) u B d a ε p := by
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [stable_bridge_uniform hε' hq,eventually_gt_atTop (0:ℕ)] with m hm hm' a ha
  obtain ⟨d,hj,hd⟩ := ((hj _ hε').and (Ioo_mem_nhdsGT (lt_min one_pos ha))).exists
  obtain ⟨hd',hda⟩ := lt_min_iff.mp hd.2
  have hd₀ := hd.1
  refine ⟨d,hd₀,?_⟩
  filter_upwards [hm,bridgeCube.eventually hj,self_mem_nhdsWithin] with u hm hj hu k hk
  change 0 < u at hu
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm').trans_le hk) hu.le)
  have hn := Nat.mul_pos hm' hk'
  obtain ⟨E,hE,he⟩ := hm k hk
  refine ⟨E,hE,?_⟩
  intro p hp B
  obtain ⟨x,hx,hx',hb⟩ := lineBins_attained hn hu 0 p
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hb
  have hr := hb.route hx hx'
  refine ⟨x,_,hr,hb,d,⟨le_rfl,hda.le⟩,(hr.pin_cost_line hn hu hb _).trans ?_⟩
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu (-d) p
  obtain ⟨z,hz⟩ := bridgeOpt_attained hn hu d p
  have h₁ := (abs_le.mp (he p hp hy (by rw [abs_neg,abs_of_pos hd₀]; exact hd'))).2
  have h₂ := (abs_le.mp (he p hp hz (by rw [abs_of_pos hd₀]; exact hd'))).1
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

theorem NoJump.stablePins (hj : NoJump) : StablePins := by
  intro ε hε
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [hj.pin_control hε (show (0:ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with m hm hm'
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  refine ⟨(m:ℝ)*(2*m),one_le_mul_of_one_le_of_one_le h₁ (by linarith),1,one_pos,?_⟩
  intro a ha
  obtain ⟨d,hd,hw⟩ := hm a ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,Ioo_mem_nhdsGT one_pos] with u hw hu
  obtain ⟨k,_,hk,_,hr⟩ := stable_block_window hm' hu.1 hu.2.le
  obtain ⟨E,hE,he⟩ := hw k hk
  refine ⟨k,hk,hr,(measureReal_mono ?_).trans (hE.trans_eq (by norm_num))⟩
  intro p hp
  exact by_contra fun h => hp (he p h 1)

theorem noJump_iff_stablePins : NoJump ↔ StablePins :=
  ⟨NoJump.stablePins,fun h => h.stableWindow.noJump⟩

end OracleCount.GridCone
