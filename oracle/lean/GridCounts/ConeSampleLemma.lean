module
public import GridCounts.ConeSampleNatural
import Mathlib.Tactic

/-! # Exact common knots in the fixed sample

The sample part of oracle/notes/ratio-one-general.md, §3, Lemma 1.
The constants precede the grid sequence and the bound on prices.
The physical test interval [L,U] has natural length at least d.
The same knot works for all eligible fits in both interval alternatives.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The failure bound for a density law P, for arbitrary grid offsets. -/
def SampleRate (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ) (δ C c : ℝ) : Prop :=
  ∀ {T G : ℕ → ℝ} {β₀ : ℝ}, SampleRegime T G → 0 ≤ β₀ →
    ∀ᶠ n in atTop, ∀ {a A B L U σ d : ℝ},
      0 ≤ A → A ≤ L → U ≤ B → B ≤ 1 →
      T n*(B-A) ≤ 2*(Real.log n)^2 → 1 ≤ d → d ≤ T n*(U-L) →
      δ ≤ |σ| → PhysicalSlope A B σ f →
      (iidLaw P n).real {w | ¬ NaturalKnot n (draw n w) (T n) (G n) β₀ a A B L U σ} ≤
        C * exp (-c*√d)

theorem sample_common_rate {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SampleRate (densLaw f) f δ C c := by
  have hc := hf.continuousOn
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨M,hmax⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hl : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun _ hy => hmin hy
  have hu : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ M := fun _ hy => hmax (mem_image_of_mem f hy)
  have hm := hp x hx
  have hM := hm.trans_le (hu x hx)
  obtain ⟨Δ,hΔ,hslope⟩ := physical_slope_bound hf δ
  obtain ⟨l,H,hlo,hhi,hunit⟩ := sample_units hm (hu x hx) hδ hΔ
  have hH := hlo.trans_le hhi
  obtain ⟨C,c,K,hC,hc',hk,hrate⟩ := fixed_sample_rate hc hm hl hu
  have hK := zero_lt_one.trans_le hk
  refine ⟨C,c/√H,hC,by positivity,?_⟩
  intro T G β₀ h hβ
  filter_upwards [h.cube,h.root,h.size,eventually_gt_atTop 0,
    sample_thresholds h.cube h.root h.size h.fine h.many hK hlo hM,
    h.natural_knot hm hM hδ hβ] with n hcube ht hg hn hcut hprice
  intro a A B L U σ d ha hL hU hb hwidth hd hlen hσ hs
  have hLU : L < U := sub_pos.mp (pos_of_mul_pos_right
    ((zero_lt_one.trans_le hd).trans_le hlen) ht.le)
  have hab := (hL.trans_lt hLU).trans_le hU
  have hsub : Icc A B ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hmss : (densLaw f).real (Ioc A B) ≤ 1/2 := by
    refine (densLaw_upper hc (fun y hy => (hp y hy).le) hu ha hab.le hb).trans ?_
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) hcut.2.2
    rw [← mul_div_assoc,mul_one,le_div_iff₀ ht,mul_comm]
    exact hwidth
  have hlen' : L+H*(1/T n)*(d/H) ≤ U := by
    rw [show H*(1/T n)*(d/H) = d/T n by field_simp]
    exact le_sub_iff_add_le'.mp ((div_le_iff₀' ht).mpr hlen)
  have hτ : (n:ℝ)*(1/T n)^3 = 1 := by rw [← hcube]; field_simp
  have hscale (y : ℝ) (hy : y ∈ Icc A B) :
      ∃ h : ℝ, (1/G n)*K ≤ h ∧ h ≤ H*(1/T n) ∧ (n:ℝ)*h^3*σ^2 = f y := by
    obtain ⟨s,hs₁,hs₂,h₃⟩ := hunit (by positivity : 0 < 1/T n) hτ hσ
      (hslope ha hab hb hs) (hl y (hsub hy)) (hu y (hsub hy))
    exact ⟨s,hcut.2.1.trans hs₁,hs₂,h₃⟩
  have he := hrate (a := a) hn ha hab.le hb hmss hL hU (by positivity) hlen'
    (by positivity) hcut.1 (abs_pos.mp (hδ.trans_le hσ)) hs hscale
  rw [Real.sqrt_div (zero_le_one.trans hd),
    show -c*(√d/√H) = -(c/√H)*√d by ring] at he
  refine (measureReal_mono ?_).trans he
  intro w hw hgood
  exact hw (hprice hσ (fun y hy => ⟨hl y (hsub hy),hu y (hsub hy)⟩) hgood)

end OracleCount.GridCone
