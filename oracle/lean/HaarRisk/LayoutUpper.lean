module

public import HaarRisk.LayoutError
public import HaarRisk.BoundaryCost
import Mathlib.Tactic

/-! Any fixed initial layout gives an upper bound that agrees with the
target in the limit. Refine it once to make the total length of blocks
straddling breakpoints small, then pass to the limit for that fixed tree. -/

open MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℝ → ℝ → Finset ℝ} {f : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ}
    {A R : ℝ → ℝ → ℝ} {B : Finset ℝ} {η γ K : ℝ} {T : Tree}

omit [MeasurableSpace Ω] in
theorem layout_eq_fold (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (hv : T.Valid η 0 1) (m : ℝ) (ω : Ω) :
    layout D f X T m ω = T.fold (fun _ _ _ => 0) (blockValue D f (fun t => X m t ω) m) 0 1 :=
  (hv.fold_bins _).symm

private theorem refined_upper (h : BlockLimit μ D f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1)
    (hg : 0 ≤ γ) (hw : ∀ e ∈ T.bins 0 1, e.2-e.1 ≤ γ) :
    ∀ᶠ m in atTop, (∫ ω, layout D f X T m ω ∂μ) ≤ R m 1 - R m 0 +
      (∫ ω, goodError D f X R B T m ω ∂μ) + 2*K*(B.card*γ) := by
  let p := fun e : ℝ × ℝ => ∃ x ∈ B, e.1 < x ∧ x < e.2
  let bad := (T.bins 0 1).filter p
  let good := (T.bins 0 1).filter fun e => ¬p e
  have hb : ∀ᶠ m in atTop, ∀ e ∈ bad,
      (∫ ω, cellOpt D f X m e ω ∂μ) ≤ K*(e.2-e.1) := by
    rw [Filter.eventually_all_finset]
    exact fun e he => h.bad e ⟨T,hv.zero_balance,ha,(Finset.mem_filter.mp he).1⟩
      (Finset.mem_filter.mp he).2
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with m hbad hm
  let c := fun e => ∫ ω, cellOpt D f X m e ω ∂μ
  let d := fun e : ℝ × ℝ => R m e.2 - R m e.1
  let err := fun e => ∫ ω, |cellOpt D f X m e ω - d e| ∂μ
  have hi (e) (he : e ∈ T.bins 0 1) : Integrable (cellOpt D f X m e) μ :=
    blockValue_integrable D f m (hv.bins_free.proper e he).2.1 (hx m hm)
  have h₁ : (∑ e ∈ bad, c e) ≤ (∑ e ∈ bad, d e) + 2*K*(B.card*γ) := by
    have hcost := mul_le_mul_of_nonneg_left (bad_width hv.bins_free B hg hw)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.pos)
    rw [Finset.mul_sum] at hcost
    refine le_trans ?_ (add_le_add_right hcost _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hh : |d e| ≤ K*(e.2-e.1) :=
      h.target m hm e ⟨T,hv.zero_balance,ha,(Finset.mem_filter.mp he).1⟩
    exact (hbad e he).trans (by linarith only [(abs_le.mp hh).1])
  have h₂ : (∑ e ∈ good, c e) ≤ (∑ e ∈ good, d e) + ∑ e ∈ good, err e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hi' := (hi e (Finset.mem_filter.mp he).1).sub (integrable_const (d e))
    have hle := integral_mono hi' hi'.abs (fun _ => le_abs_self _)
    simp only [Pi.sub_apply] at hle
    rw [integral_sub (hi e (Finset.mem_filter.mp he).1) (integrable_const _),integral_const,
      probReal_univ,one_smul] at hle
    exact sub_le_iff_le_add'.mp hle
  have hl : (∫ ω, layout D f X T m ω ∂μ) = ∑ e ∈ T.bins 0 1, c e :=
    integral_finsetSum _ hi
  have he : (∫ ω, goodError D f X R B T m ω ∂μ) = ∑ e ∈ good, err e :=
    integral_finsetSum _ fun e he =>
      ((hi e (Finset.mem_filter.mp he).1).sub (integrable_const (d e))).abs
  rw [hl,he,← target_sum hv (R m),← Finset.sum_filter_add_sum_filter_not _ p c,
    ← Finset.sum_filter_add_sum_filter_not _ p d]
  change (∑ e ∈ bad, c e) + (∑ e ∈ good, c e) ≤ (∑ e ∈ bad, d e) + (∑ e ∈ good, d e) +
    (∑ e ∈ good, err e) + 2*K*(B.card*γ)
  linarith only [h₁,h₂]

theorem layout_upper (h : BlockLimit μ D f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hη : 0 < η)
    (hs : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t)
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, (∫ ω, layout D f X T m ω ∂μ) ≤ R m 1 - R m 0 + ε := by
  have hK := h.pos
  let γ := ε/2 / (2*K*B.card + 1)
  have hg : 0 < γ := by unfold γ; positivity
  have hsmall : 2*K*(B.card*γ) ≤ ε/2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hg.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨U,hp,hu,haU,hw,_⟩ := refine_band hη hg (mul_pos hη hg).le hs le_rfl le_rfl hv ha
    (fun e he => sub_nonneg.mpr (hv.bins_free.proper _ he).2.1.le)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    refined_upper h hx hu haU hg.le (fun e he => (hw e he).2),
    (goodError_tendsto h hx hu haU).eventually_le_const (half_pos hε)] with m hm hupp he
  refine (integral_mono (layout_int (hx m hm) hv) (layout_int (hx m hm) hu)
    (fun ω => ?_)).trans (hupp.trans ?_)
  · rw [layout_eq_fold _ _ _ hv,layout_eq_fold _ _ _ hu]
    exact blockValue_mono _ _ _ hp hu haU
  linarith only [hsmall,he]

end OracleCount.HaarRisk
