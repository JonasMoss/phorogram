module
public import GridCounts.StableVisitPairRange
import Mathlib.Tactic

/-! # A common mesh for paired visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the prediction tolerance independently of the allowed increment
change. The latter is in mesh units and only costs one cell unit.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_pair_mesh {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ H > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ a > (0:ℝ), ∃ τ > (0:ℝ), ∀ F > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let D := (⌈(T^6/t^2)/u⌉₊ : ℝ)*u
        T^6/t^2 ≤ D ∧ D ≤ 2*(T^6/t^2) ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ w ∉ E, visitIncrementClose u (u*k) (F*√u) p w →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m →
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath w) id (linePrice u β)) x j →
          ∀ I : Finset ℕ, I ⊆ range m →
            (∀ i ∈ I, ∀ l ≤ j, 3*D < |y i-x l|) →
            (∀ i ∈ I, |rampHeight (linePath w) x j (y i) - linePath w (y i)| ≤ τ*√u) →
            ((I.image fun i => ⌊y i/D⌋₊).card:ℝ) ≤ H/T^4/√D := by
  obtain ⟨H,hH,h⟩ := stable_visit_pair_range hR hq
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with T hT he
  obtain ⟨a,ha,κ,hκ,M,hM,hm,hf⟩ := he
  have ht₀ := zero_lt_one.trans_le hT
  refine ⟨min a (1/4),by positivity,min κ 1,by positivity,?_⟩
  intro F hF
  filter_upwards [hf,visit_scale_mesh_rate hκ hM (one_le_pow₀ hT) hm,
    stable_large_scale.eventually_ge_atTop 1, stable_large_scale.eventually_ge_atTop (F^2),
    self_mem_nhdsWithin] with u hf hs ht₁ ht₂ hu k hk hl hr β hβ t D
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hn : 1 ≤ (⌈(T^6/t^2)/u⌉₊ : ℝ) := Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have hd' : u ≤ D := le_mul_of_one_le_left hu.le hn
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  obtain ⟨hβ,hβ'⟩ := le_min_iff.mp hβ
  have hv : linePrice u β ≤ D^3/4 := by
    obtain ⟨ht₁,ht₂,_⟩ := jump_units hu (show t = _ from rfl)
    have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
      apply (eq_div_iff (by positivity)).mpr
      rw [← ht₂] at ht₁
      convert ht₁ using 1
      ring
    have h₀ : 1/t^2 ≤ D := (div_le_div_of_nonneg_right (one_le_pow₀ hT)
      (sq_nonneg t)).trans h₁
    rw [linePrice,hw]
    refine (mul_le_mul_of_nonneg_right ((le_abs_self β).trans hβ') (by positivity : 0 ≤ 1/t^6)).trans ?_
    exact (show 1/4*(1/t^6) = (1/t^2)^3/4 by ring).trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ 3) (by norm_num))
  obtain ⟨E,hE,he⟩ := hf k hk hl hr hd' rfl h₃ h₄ h₅ β hβ hv
  have hf' : F*√u ≤ √D := by
    apply (Real.le_sqrt (by positivity) (hu.trans_le hd').le).mpr
    rw [mul_pow,Real.sq_sqrt hu.le]
    refine le_trans ?_ h₁
    have heq : u = 1/t^5 := (eq_div_iff (by positivity)).mpr (jump_units hu rfl).1
    change F^2*u ≤ T^6/t^2
    rw [heq]
    field_simp
    exact (ht₂.trans (le_self_pow₀ ht₁ (by decide : 3 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT))
  refine ⟨h₁,h₂,E,hE,?_⟩
  intro p hp w hw hshift y m hy x j hx hb I hi hfar hheight
  refine he p hp w hw (fun a ha b hb => (hshift a ha b hb).trans hf') hy hx hb I hi hfar ?_
  intro i h
  exact (hheight i h).trans (le_min_iff.mpr
    ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity),
      (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans (sqrt_le_sqrt hd')⟩)

end OracleCount.GridCone
