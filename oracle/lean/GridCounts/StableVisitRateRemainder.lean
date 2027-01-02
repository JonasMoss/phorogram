module
public import GridCounts.StableVisitRateSign
import Mathlib.Tactic

/-! # A jump forces a signed remainder on paired samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the uniform law of large numbers to choose a surplus before the
sample. Both samples may be required to avoid any fixed measurable set.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_remainder {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ c > (0:ℝ), ∀ κ₀ > (0:ℝ),
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ κ₀ ∧ ∃ v > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitCompared (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ (3*ε*L*t) (σ*h) p w := by
  filter_upwards [stable_bridge_uniform hε (half_pos hq),eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR c hc κ₀ hκ₀
  obtain ⟨C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ',v,hv,a,ha,hw⟩ :=
    stable_visit_surplus hR hε hc (half_pos hq) hκ₀
  refine ⟨C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ',v,hv,min a (1/2),lt_min ha (by norm_num),?_⟩
  filter_upwards [hw,hm,self_mem_nhdsWithin] with u hw hm hu k hk hl hr h hh hh' hg t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨σ,hσ,hs⟩ := visit_rate_sign hg
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  have he : |σ*h| = h := by rw [abs_mul,hσ,one_mul,abs_of_pos hh]
  have h₁ : |σ*h| ≤ a := he.trans_le (le_min_iff.mp hh').1
  have h₂ : |σ*h| < 1 := he.trans_lt ((le_min_iff.mp hh').2.trans_lt (by norm_num))
  obtain ⟨F,hF,hf⟩ := hw (m*k) hL hr (σ*h) h₁ σ hσ.le (3*ε*L*t + ε*t) Z hZ
  obtain ⟨G,hG,hg⟩ := hm k hl
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans ((add_le_add hF hG).trans_eq (add_halves _)),?_⟩
  intro p hp hz
  obtain ⟨x,hx⟩ := bridgeOpt_attained (NeZero.pos (m*k)) hu 0 p
  obtain ⟨y,hy⟩ := bridgeOpt_attained (NeZero.pos (m*k)) hu (σ*h) p
  have hb := hg p (fun h => hp (.inr h))
  have hc := visit_rate_count hε ht hL hσ hs (hb hx (by norm_num)) (hb hy h₂)
  simpa only [t,L,add_sub_cancel_right] using hf p (fun h => hp (.inl h)) hz hx hy hc

end OracleCount.GridCone
