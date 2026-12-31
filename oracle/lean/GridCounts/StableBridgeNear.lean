module
public import GridCounts.StableBridgeLLN
public import GridCounts.StableBridgeClip
public import GridCounts.StableBridgePin
public import GridCounts.JumpWindowNear
import Mathlib.Tactic

/-! # Uniform clipping for the pinned signed optima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use one count at price −1 to control all sufficiently small tilts.
This gives a single exceptional set for all the cutoffs, all the
tilts and all the choices of optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem BridgeOpt.near {x : ℕ → ℝ} {n j : ℕ} {p : Path × Path} {u β : ℝ}
    (hx : BridgeOpt n u β p x j) (hn : 0 < n) (hu : 0 < u) (hβ : |β| < 1) :
    turnNear (latticeSites 0 u) 0 (u*n)
      (linePrice u |β| * lineBins n u (-1) p) (linePath p) x j := by
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu 0 p
  have hx' := bestPath_bridgeField.mp hx.2.2
  have hy' := bestPath_bridgeField.mp hy.2.2
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hy'
  have hz := (hy'.route hy.1 hy.2.1).optimum_cost (sampleSites_finite _ _ _ hu) hy'
  have hc := hx'.best y _ (hy.1.trans hx.1.symm) (hy.2.1.trans hx.2.1.symm) hy'.mem hy'.inc
  rw [fee_path_price,fee_path_price _ _ (linePrice u β),hz] at hc
  have hm : |(lineBins n u 0 p:ℝ) - j| ≤ lineBins n u (-1) p := by
    have h₁ := Nat.cast_le (α:=ℝ) |>.mpr
      (hx.bracket hn hu (abs_lt.mp hβ).1 (abs_lt.mp hβ).2).2
    have h₂ := Nat.cast_le (α:=ℝ) |>.mpr
      (hy.bracket hn hu neg_one_lt_zero zero_lt_one).2
    exact abs_le.mpr ⟨by linarith only [h₁,Nat.cast_nonneg (α:=ℝ) (lineBins n u 0 p)],
      by linarith only [h₂,Nat.cast_nonneg (α:=ℝ) j]⟩
  have hh : linePrice u β * ((lineBins n u 0 p:ℝ)-j) ≤
      |linePrice u β| * lineBins n u (-1) p := le_trans (le_abs_self (linePrice u β * ((lineBins n u 0 p:ℝ)-j)))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg (linePrice u β)))
  rw [show |linePrice u β| = linePrice u |β| by unfold linePrice; rw [abs_mul,
    abs_of_pos (show 0 < (u^3)^((2:ℝ)/5) by positivity)]] at hh
  refine ⟨hx'.route hx.1 hx.2.1,?_⟩
  unfold segmentValue at hc
  linarith only [hc,hh]

theorem bridgeCube : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).pow 3).mono_left
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact pow_pos hu _

theorem stable_bridge_opt_clip {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt (m*k) u β p x j → |β| ≤ a →
            ∀ D : ℝ, 0 < D → D ≤ a → |(j:ℝ) - bridgeClip t D x j| ≤ ε*L*t := by
  obtain ⟨B,hB,hb⟩ := latticePsi_bounded
  filter_upwards [stable_bridge_lln one_pos (half_pos hq),
    eventually_gt_atTop (0:ℕ)] with m hm hm' R hR
  obtain ⟨D,hD,δ,hδ,he⟩ := stable_bridge_clip hR hε (half_pos hq)
  have hB' := add_pos hB one_pos
  refine ⟨min D (min (1/2) (δ/(B+1))),lt_min hD (lt_min (by norm_num)
    (div_pos hδ hB')),?_⟩
  filter_upwards [hm,he,bridgeCube.eventually hb,self_mem_nhdsWithin] with u hm he hb hu k hk hr
  change 0 < u at hu
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm').trans_le hk) hu.le)
  have hn := Nat.mul_pos hm' hk'
  let L := ((m*k:ℕ):ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hl : 1 ≤ L := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₁ (h₁.trans hk)
  have hl' := zero_le_one.trans hl
  obtain ⟨E,hE,he⟩ := he _ hn hl hr
  obtain ⟨F,hF,hf⟩ := hm (-1) (by norm_num) k hk
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp β x j hx hβ d hd hd'
  obtain ⟨-,hhalf,hδ'⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp hβ
  refine he p (fun h => hp (Or.inl h)) ((hx.near hn hu (hhalf.trans_lt
    (by norm_num))).mono ?_) _ hd (hd'.trans (min_le_left _ _))
  have h₁ : bridgeRate u (-1) ≤ B := hb (-1) (by norm_num)
  have h₂ : (lineBins (m*k) u (-1) p:ℝ) ≤ (B+1)*L*t := by
    have hlow := (abs_le.mp (hf p (fun h => hp (Or.inr h)))).2
    change (lineBins (m*k) u (-1) p:ℝ) - bridgeRate u (-1)*L*t ≤ 1*L*t at hlow
    linarith only [hlow,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hl') ht.le]
  refine (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ linePrice u |β| by
    unfold linePrice; positivity)).trans ?_
  unfold t
  rw [linePrice_window hu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hB').mp hδ') hl') hu.le

end OracleCount.GridCone
