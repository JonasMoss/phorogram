module
public import GridCounts.StableRampWhole
public import GridCounts.StableRampSlope
import Mathlib.Tactic

/-! # Matching long bins with no return hypothesis

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At excess δ L u the whole path bound is of order square root of u. A bin longer than the tenth root of u turns this into an endpoint and slope error on the fine scale. The leading constant can be made arbitrarily small.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem ramp_global_scale {C ε u t γ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 4 ≤ t) (hut : u*t^5 = 1) (hγ : 0 < γ)
    (h₁ : γ ≤ ε/64*u) (h₂ : γ ≤ ε^2/(64*C^2)*u) :
    let b := ε/t^2
    let D := 1/√t
    4*b ≤ D ∧ 8*(C*√γ) ≤ b*D ∧ 32*γ < b*D^2 := by
  intro b D
  have ht' : 0 < t := by linarith
  have ht₁ : 1 ≤ t := by linarith
  have ht₂ := le_self_pow₀ ht₁ (by norm_num : 2 ≠ 0)
  have hs : √t ≤ t := by
    exact (sqrt_le_iff.mpr ⟨ht'.le,ht₂⟩)
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut] at h₁ h₂
  unfold b D
  refine ⟨?_,?_,?_⟩
  · field_simp
    have h : 4*ε ≤ t := by linarith
    exact (mul_le_mul h hs (by positivity) ht'.le).trans_eq (sq t).symm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hγ.le,mul_pow,div_pow,div_pow,sq_sqrt ht'.le]
    field_simp at h₂ ⊢
    linarith only [h₂]
  · rw [div_pow,sq_sqrt ht'.le]
    field_simp at h₁ ⊢
    have h₃ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) ht₁)
      (by positivity : 0 ≤ γ*t^3)
    have h₄ : 0 < γ*t^3 := by positivity
    linarith only [h₁,h₃,h₄]

theorem stable_ramp_global {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        let b := ε/t^2
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ∀ i < m, 1/√t ≤ y (i+1)-y i →
              ∃ v < j, |x v-y i| ≤ b ∧ |x (v+1)-y (i+1)| ≤ b ∧
                |edgeSlope (linePath p) (x v) (x (v+1)) -
                  edgeSlope (linePath p) (y i) (y (i+1))| ≤ b/2 := by
  obtain ⟨C,hC,h⟩ := stable_ramp_whole hR hq
  let δ := min (ε/64) (ε^2/(64*C^2))/R
  have hR' := zero_lt_one.trans_le hR
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,stable_large_scale.eventually_ge_atTop 4,
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(δ*R))] with u h ht hu k hk hl hr
  intro t S L b
  have ht' : 0 < t := by unfold t; have := hu.1; positivity
  have hL := zero_lt_one.trans_le hl
  have hu' := hu.1
  let γ := δ*L*u
  have hγ : 0 < γ := by unfold γ; positivity
  have ha : γ ≤ δ*R*u := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hδ.le) hu'.le
  have hg := ha.trans ((lt_div_iff₀' (by positivity : 0 < δ*R)).mp hu.2).le
  obtain ⟨E,hE,he⟩ := h k hk hl hr γ hγ hg
  rw [show δ*R = min (ε/64) (ε^2/(64*C^2)) by unfold δ; field_simp] at ha
  obtain ⟨hD,hH,hg'⟩ := ramp_global_scale hC hε hε' ht (jump_units hu' rfl).1 hγ
    (ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu'.le))
    (ha.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu'.le))
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy i hi hw
  have hs := sampleSites_finite 0 0 (u*k) hu'
  have hb : 0 < b := by unfold b; positivity
  have hh (a : ℝ) (ha : a ∈ Icc (y i) (y (i+1))) :
      |rampHeight (linePath p) x j a - rampHeight (linePath p) y m a| ≤ C*√γ :=
    he p hp hx hy a ⟨(hy.1.site hi.le).2.1.trans ha.1,ha.2.trans (hy.1.site hi).2.2⟩
  obtain ⟨v,hv,hl',hr'⟩ := hx.ramp_match hs hy hi hb hD hw hH hg' hh
  refine ⟨v,hv,hl',hr',?_⟩
  have hslope := hx.1.ramp_overlap hy.1 hv hi hb hD hw hl' hr' hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/√t)
  change 8*(C*√γ) ≤ b*(1/√t) at hH
  linarith only [hslope,hH]

end OracleCount.GridCone
