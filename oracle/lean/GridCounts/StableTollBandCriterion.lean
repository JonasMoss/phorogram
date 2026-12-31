module
public import GridCounts.StableTollBandPins
import Mathlib.Tactic

/-! # An equivalent test using weighted exact cuts at intermediate lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For sufficiency the finite list of price tests is eventually available
on the same mesh. Only the test at the selected price is used.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem StableTollBand.stablePins (hb : StableTollBand) : StablePins := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hb (ε/2) (half_pos hε)
  refine ⟨q/2,half_pos hq,(hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨hm,hm'⟩
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  let R := (m:ℝ)*(2*m)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm₁ (by linarith only [hm₁])
  obtain ⟨c,hc,h₁⟩ := stable_toll_band hR (half_pos hε) (half_pos hq)
  obtain ⟨η,hη,h₂⟩ := hm (c/2) (half_pos hc)
  obtain ⟨n,_,h₃⟩ := h₁ η hη
  refine ⟨R,hR,1,one_pos,?_⟩
  intro a ha
  obtain ⟨z,hz,hz'⟩ := eventually_nhdsWithin_iff.mp h₂ |>.exists_mem
  obtain ⟨b,hb,hbz⟩ := Metric.mem_nhds_iff.mp hz
  let A := min (min (1/8) (c/8)) (min (a/2) (b/4))
  have hA : 0 < A := by unfold A; positivity
  have ha₁ : A ≤ 1/8 := (min_le_left _ _).trans (min_le_left ..)
  have ha₂ : A ≤ c/8 := (min_le_left _ _).trans (min_le_right ..)
  have ha₃ : A ≤ a/2 := (min_le_right _ _).trans (min_le_left ..)
  have ha₄ : A ≤ b/4 := (min_le_right _ _).trans (min_le_right ..)
  let H (f : ℕ) := A/2^f
  let d := 2*H n
  have hd : 0 < d := by unfold d H; positivity
  have htop (f : ℕ) : H f ≤ A := div_le_self hA.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hpos (f : ℕ) : 0 < H f := by unfold H; positivity
  let J (f : ℕ) := ⌈c/2/(2*H f)⌉₊
  have htest : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ f : Fin n,
      lineLaw.real {p | ¬ tollBandSuccess (m*⌈(m:ℝ)/u⌉₊) u (2*H f.val) (c/2) η (ε/2) p} ≤ 1-q ∧
      J f.val ≤ ⌈η*((1/u)^((1:ℝ)/5))⌉₊ := by
    refine eventually_all.mpr fun f => ?_
    have hh := hpos f.val
    have hz₁ : 2*H f.val ∈ z := by
      apply hbz
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < 2*H f.val)]
      linarith only [htop f.val,ha₄,hb]
    filter_upwards [hz' (2*H f.val) hz₁ (show 0 < 2*H f.val by positivity),
      stable_large_scale.eventually_ge_atTop ((J f.val:ℝ)/η)] with u hu hJ
    exact ⟨hu,Nat.cast_le (α:=ℝ) |>.mp (((div_le_iff₀' hη).mp hJ).trans (Nat.le_ceil _))⟩
  refine ⟨d,hd,?_⟩
  filter_upwards [htest,h₃,Ioo_mem_nhdsGT one_pos] with u htest h₃ hu
  let k := ⌈(m:ℝ)/u⌉₊
  obtain ⟨hk,hk₁,hk₂⟩ := jump_window_length hm₁ hu.1 hu.2.le
  have hL : 1 ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hk₁)
  have hU : ((m*k:ℕ):ℝ)*u ≤ R := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk₂ (Nat.cast_nonneg _)
  obtain ⟨f,hf,E,hE,he⟩ := h₃ (m*k) (Nat.mul_pos hm' hk) hL hU A hA ha₁
  obtain ⟨hg,hJ⟩ := htest ⟨f,hf⟩
  refine ⟨k,hk₁,hU,(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hE hg).trans_eq (by ring)))⟩
  intro p hp
  apply or_iff_not_imp_left.mpr
  intro hpe
  change ¬ tollBandSuccess (m*k) u (2*H f) (c/2) η (ε/2) p
  intro hpass
  have hlo : H n ≤ H f := div_le_div_of_nonneg_left hA.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hf.le)
  exact hp (hpass.pins hu.1 (hpos f) hε hL
    ⟨mul_le_mul_of_nonneg_left hlo zero_le_two,by linarith only [htop f,ha₃]⟩
    hc ((htop f).trans ha₂) hJ (he p hpe))

theorem noJump_iff_stableTollBand : NoJump ↔ StableTollBand :=
  ⟨NoJump.stableTollBand,fun h => noJump_iff_stablePins.mpr h.stablePins⟩

end OracleCount.GridCone
