module
public import GridCounts.StableBridgeLevels
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # One high probability event controls the entire interior price curve

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the signed law of large numbers only at the finitely many
price brackets. Strict inequalities cover arbitrary tie choices
and allow prices selected from the observed window.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_bridge_uniform {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u →
      let n := m*k
      let L := (n:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt n u β p x j →
          |β| < 1 → |(j:ℝ) - bridgeRate u β*L*t| ≤ ε*L*t := by
  obtain ⟨B,hB,hb⟩ := latticePsi_bounded
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  let N := ⌈B/η⌉₊+3
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  filter_upwards [stable_bridge_lln hη (div_pos hq hN),eventually_gt_atTop (0:ℕ)]
    with m hm hm'
  filter_upwards [hm,bridgeCube.eventually hb,bridgeCube.eventually latticePsi_regular,
    self_mem_nhdsWithin] with u hm hb hr hu k hk
  change 0 < u at hu
  intro n L t
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm').trans_le hk) hu.le)
  have hn : 0 < n := Nat.mul_pos hm' hk'
  have hl : 0 ≤ L := by unfold L; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hw : 0 ≤ (u^3)^(-(4:ℝ)/15) := by positivity
  have hanti : AntitoneOn (bridgeRate u) (Icc (-1) 1) :=
    fun _ ha _ hb hab => mul_le_mul_of_nonneg_left (hr.1 ha hb hab) hw
  have hc : ContinuousOn (bridgeRate u) (Icc (-1) 1) := continuousOn_const.mul hr.2
  have hzero : 0 ≤ bridgeRate u 1 := mul_nonneg hw measureReal_nonneg
  obtain ⟨S,hS,hs,hgrid⟩ := bridge_levels hη hanti hc hzero (hb (-1) (by norm_num))
  have he := fun z hz => hm z (hs z hz) k hk
  choose! F hF hf using he
  refine ⟨⋃ z ∈ S, F z,?_,?_⟩
  · refine (measureReal_biUnion_finset_le S F).trans ((sum_le_sum hF).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (show S.card ≤ N from hS))
      (div_pos hq hN).le).trans_eq (mul_div_cancel₀ q hN.ne')
  · intro p hp β x j hx hβ
    have hdev (z : ℝ) (hz : z ∈ S) :
        |(lineBins n u z p:ℝ) - bridgeRate u z*L*t| ≤ η*L*t :=
      hf z hz p (fun h => hp (Set.mem_iUnion₂.mpr ⟨z,hz,h⟩))
    obtain ⟨a,ha,b,hb,ha',hb',hlo,hhi⟩ := hgrid β hβ
    obtain ⟨hj,hj'⟩ := hx.bracket hn hu ha' hb'
    have hmul {a b : ℝ} (h : a ≤ b) : a*L*t ≤ b*L*t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hl) ht
    have h₁ := hmul hlo
    have h₂ := hmul hhi
    have h₃ := (abs_le.mp (hdev a ha)).2
    have h₄ := (abs_le.mp (hdev b hb)).1
    unfold η at h₁ h₂ h₃ h₄
    exact abs_le.mpr ⟨by linarith only [h₂,h₄,Nat.cast_le (α:=ℝ) |>.mpr hj],
      by linarith only [h₁,h₃,Nat.cast_le (α:=ℝ) |>.mpr hj']⟩

end OracleCount.GridCone
