module
public import GridCounts.StableBridgeNear
public import GridCounts.StableBandOrder
import Mathlib.Tactic

/-! # Centering a near-optimal duration profile by ordered starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At zero price the least optimal count concentrates at the stationary
rate. For an arbitrary near optimizer the correction is precisely
the signed excess of separated runs, up to the prescribed tolerance.
No limit of the rate as the mesh goes to zero is assumed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeSurplus (W : ℝ → ℝ) (H : ℝ) (M : ℕ)
    (y : ℕ → ℝ) (l : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  ((orderedKnots W H M y l x j).card:ℝ) - (orderedKnots W H M x j y l).card

theorem stable_bridge_order {q ε : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ A : ℝ, 0 < A → ∀ M : ℕ, 0 < M →
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        let n := m*k
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃l : ℕ⦄, BridgeOpt n u 0 p x (lineBins n u 0 p) →
            turnNear (latticeSites 0 u) 0 (u*n) (a*L*u) (linePath p) y l →
            ∀ D : ℝ, 0 < D → D ≤ a → ∀ H : ℝ, H ≤ A/t^4 →
            |(bridgeClip t D y l - bridgeRate u 0*L*t) -
              bridgeSurplus (linePath p) H M y l x (lineBins n u 0 p)| ≤ ε*L*t := by
  have he : 0 < ε/3 := by positivity
  have hp : 0 < q/3 := by positivity
  filter_upwards [stable_bridge_lln he hp,eventually_gt_atTop (0:ℕ)] with m hm hm' R hR A hA M hM
  obtain ⟨d,hd,ho⟩ := stable_band_order hR hA hM he hp
  obtain ⟨D,hD,g,hg,hc⟩ := stable_bridge_clip hR he hp
  let a := min D (min d g)
  refine ⟨a,lt_min hD (lt_min hd hg),?_⟩
  filter_upwards [ho,hc,hm,self_mem_nhdsWithin] with u ho hc hm hu k hk hr
  change 0 < u at hu
  intro n L t
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm').trans_le hk) hu.le)
  have hn : 0 < n := Nat.mul_pos hm' hk'
  have hl : 1 ≤ L := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
    unfold L n
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₁ (h₁.trans hk)
  obtain ⟨E,hE,he⟩ := ho n hn hl hr
  obtain ⟨F,hF,hf⟩ := hc n hn hl hr
  obtain ⟨G,hG,hg⟩ := hm 0 (by norm_num) k hk
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hpe x y l hx hy B hB hBa H hH
  have hb := bestPath_bridgeField.mp hx.2.2
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hb
  have hmul {b : ℝ} (h : a ≤ b) : a*L*u ≤ b*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  have h₁ := abs_le.mp (he.gap hH (fun h => hpe (Or.inl h)) (hb.route hx.1 hx.2.1) hb
    (hy.mono (hmul ((min_le_right _ _).trans (min_le_left _ _)))))
  have h₂ := abs_le.mp (hf p (fun h => hpe (Or.inr (Or.inl h)))
    (hy.mono (hmul ((min_le_right _ _).trans (min_le_right _ _)))) B hB
      (hBa.trans (min_le_left _ _)))
  have h₃ := abs_le.mp (hg p (fun h => hpe (Or.inr (Or.inr h))))
  unfold bridgeSurplus
  unfold t L n at *
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃])

end OracleCount.GridCone
