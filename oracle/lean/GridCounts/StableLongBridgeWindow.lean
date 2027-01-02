module
public import GridCounts.StableLongBridgeMass
public import GridCounts.StableRampWhole
public import GridCounts.StableRampMatch
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Comparing all large clipped-duration profiles at once

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the height control on the whole window to pair bins above the fourth
root of the mesh. The same exceptional event works at every larger
physical threshold and for every localization of the duration measure.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem longBridge_scale {C η γ u : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hη' : η ≤ 1/4) (hu : 0 < u) (hu' : u ≤ 1) (hγ : 0 < γ)
    (ha : γ ≤ η/64*u) (hb : γ ≤ η^2/(64*C^2)*u) :
    let d := √(√u)
    let b := η*d
    4*b ≤ d ∧ 8*(C*√γ) ≤ b*d ∧ 32*γ < b*d^2 := by
  intro d b
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    have hs : √u ≤ 1 := by simpa using sqrt_le_sqrt hu'
    simpa [d] using sqrt_le_sqrt hs
  have he : d^4 = u := by
    unfold d
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt hu.le]
  rw [← he] at ha hb
  unfold b
  refine ⟨by linarith only [mul_le_mul_of_nonneg_right hη' hd.le],?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hγ.le]
    field_simp at hb
    linarith only [hb]
  · have h₁ := mul_le_mul_of_nonneg_left hd' (show 0 ≤ η*d^3 by positivity)
    linarith only [ha,h₁,hγ]

theorem stable_long_bridge_mass {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let d := √(√u)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
          (∀ i < j, d ≤ x (i+1)-x i → ∃ v < m,
            |y v-x i| ≤ ε*d ∧ |y (v+1)-x (i+1)| ≤ ε*d) ∧
          ∀ D ≥ d, ∀ f : ℝ → ℝ, Monotone f → (∀ a c, |f a-f c| ≤ |a-c|) →
            |longBridgeMass f D x j - longBridgeMass f D y m| ≤ ε*√d := by
  obtain ⟨C,hC,hG⟩ := stable_ramp_whole hR (half_pos hq)
  obtain ⟨K,hK,hN⟩ := stable_wide_starts hR (half_pos hq)
  let η := min (1/4) (min ε (ε/(2*K)))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := min_le_left _ _
  have hηε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hηK : η ≤ ε/(2*K) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := min (η/64) (η^2/(64*C^2))/R
  have hR' := zero_lt_one.trans_le hR
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hG,hN,Ioo_mem_nhdsGT one_pos] with u hG hN hu k hk hl hr
  intro d L S
  have hu' := hu.1
  have hs : √u ≤ 1 := by simpa using sqrt_le_sqrt hu.2.le
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by simpa [d] using sqrt_le_sqrt hs
  let γ := δ*L*u
  have hL := zero_lt_one.trans_le hl
  have hγ : 0 < γ := by unfold γ; positivity
  have ha : γ ≤ δ*R*u := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hδ.le) hu'.le
  rw [show δ*R = min (η/64) (η^2/(64*C^2)) by unfold δ; field_simp] at ha
  have ha₁ := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu'.le)
  have ha₂ := ha.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu'.le)
  have hγ' : γ ≤ 1/4 := by
    have h := mul_le_of_le_one_right (show 0 ≤ η/64 by positivity) hu.2.le
    linarith only [h,ha₁,hη',hη]
  obtain ⟨hd₁,hd₂,hd₃⟩ := longBridge_scale hC hη hη' hu' hu.2.le hγ ha₁ ha₂
  obtain ⟨E,hE,he⟩ := hG k hk hl hr γ hγ (hγ'.trans (by norm_num))
  obtain ⟨F,hF,hf⟩ := hN k hk hl hr d hd hd'
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hx hy
  have hm {z v : ℕ → ℝ} {a c : ℕ}
      (hz : turnNear S 0 (u*k) γ (linePath p) z a)
      (hv : turnNear S 0 (u*k) γ (linePath p) v c) (i) (hi : i < a)
      (hw : d ≤ z (i+1)-z i) :
      ∃ n < c, |v n-z i| ≤ η*d ∧ |v (n+1)-z (i+1)| ≤ η*d := by
    apply hv.ramp_match (sampleSites_finite 0 0 (u*k) hu') hz hi (by positivity) hd₁ hw hd₂ hd₃
    intro w hw'
    exact he p (fun h => hp (Or.inl h)) hv hz w
      ⟨(hz.1.site hi.le).2.1.trans hw'.1,hw'.2.trans (hz.1.site hi).2.2⟩
  constructor
  · intro i hi hw
    obtain ⟨v,hv,h₁,h₂⟩ := hm hx hy i hi hw
    have hb := mul_le_mul_of_nonneg_right hηε hd.le
    exact ⟨v,hv,h₁.trans hb,h₂.trans hb⟩
  intro D hD f hmon hLip
  have hbound {z v : ℕ → ℝ} {a c : ℕ}
      (hz : turnNear S 0 (u*k) γ (linePath p) z a)
      (hv : turnNear S 0 (u*k) γ (linePath p) v c) :
      longBridgeMass f D v c - longBridgeMass f D z a ≤ ε*√d := by
    refine (hz.1.longBridgeMass_diff hv.1 (by positivity) hd₁ hD (hm hz hv) hmon hLip).trans ?_
    have hn := hf p (fun h => hp (Or.inr h)) 1 (by decide) (hz.mono hγ')
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*(η*d))).trans ?_
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hηK
    rw [show K*((1:ℕ):ℝ)/√d*(2*(η*d)) = η*(2*K)*√d by
      push_cast; field_simp; rw [sq_sqrt hd.le]]
    exact mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)
  exact abs_sub_le_iff.mpr ⟨hbound hy hx,hbound hx hy⟩

end OracleCount.GridCone
