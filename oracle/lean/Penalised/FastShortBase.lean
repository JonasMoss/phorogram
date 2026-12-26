module
public import Penalised.FastSubcritical
public import Penalised.FastWindowScale
import Mathlib.Tactic

/-! Deterministic long-bin base for the subcritical short-bin competitor. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M q : ℝ} {w : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w

theorem Dense.window_slack (hw : Dense w) :
    ∀ᶠ n in atTop, w n + 1/(scale n * (Λ n)^7) ≤ splitAt (scale n) (Λ n) := by
  filter_upwards [hw.window_grid (by norm_num : (0:ℝ) < 1/100) le_rfl,
    hw.positive,hw.gap_top.eventually (eventually_ge_atTop 2),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n h hw' hl hd
  have hl' : 0 < Λ n := by linarith
  have he : w n ≤ 1/(scale n * (Λ n)^7) :=
    (le_mul_of_one_le_left hw'.le (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (exp_pos ((1-1/100/2)*Λ n/2))).ne')).trans h
  apply (add_le_add_left he _).trans
  unfold splitAt
  field_simp
  linarith

private theorem short_optimum (hm : 0 < M) (hq : 1/2 < q) (hq' : q < 1) :
    let c := Price.root (M^3/12) (2*q-1) / M
    M/(12*c^2)+(2*q-1)*(c*M) = Price.benchmark (M^3/12) q := by
  intro c
  have ha : 0 < M^3/12 := by positivity
  have hp : 0 < 2*q-1 := by linarith
  have hr := Price.root_pos ha hp
  have he := Price.root_cube ha hp
  unfold Price.benchmark Price.effective c
  rw [ite_eq_left hq']
  field_simp at he ⊢
  linarith only [he]

theorem Model.short_base (h : Model f g γ M) (hw : Dense w) (hq : 1/2 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ P, Valid (w n + 1/(scale n*(Λ n)^7)) P ∧ (P.card:ℝ)/scale n ≤ C ∧
        sizeTerm γ f (scale n) P ≤ C ∧
        Bias.scaledBias f γ (scale n) P + (2*q-1)*tally γ f (scale n) P ≤
          Price.benchmark (M^3/12) q + ε := by
  have hm := h.positive
  have hv := h.v_pos
  have ht : 0 < 2*q-1 := by linarith
  obtain ⟨b,B,P,k,hP⟩ := h.layout
  let c := Price.root (M^3/12) (2*q-1) / M
  have hc : 0 < c := div_pos (Price.root_pos (by positivity) ht) hm
  obtain ⟨η,hη,hu⟩ := Bias.matching hw h.regular h.power h.V_nn hP hc le_rfl h.mass hm.le
  refine ⟨max ((1+c*M)/h.v) (3+c*M+M/(12*c^2)),by positivity,?_⟩
  intro ε hε
  filter_upwards [hu,hη.bound one_pos,hw.window_slack,
    hw.draft_zero.eventually (ge_mem_nhds one_pos),
    hw.draft_zero.eventually (ge_mem_nhds (by positivity : 0 < ε/2)),
    hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n hu he hw' hr hr' hl hd
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n)] at he
  obtain ⟨D,hD,hs,h1,h2⟩ := hu c ⟨le_rfl,le_rfl⟩
  have htally : tally γ f (scale n) D = Bias.priceCount f γ (Λ n) (scale n) D := by
    rw [tally_eq f γ (Λ n),shortCount,hs]
    simp [total]
  have hle := (le_abs_self _).trans he
  have hQ := (abs_le.mp (h1.trans hle)).2
  rw [← htally] at hQ
  have hB := (abs_le.mp (h2.trans hle)).2
  refine ⟨D,⟨hD.1,?_⟩,le_max_of_le_left ?_,le_max_of_le_right ?_,?_⟩
  · intro e he
    apply hw'.trans
    by_contra! hh
    have : e ∈ shorts D (splitAt (scale n) (Λ n)) := Finset.mem_filter.mpr ⟨he,hh.le⟩
    simp [hs] at this
  · have hd' := (measures h.dens.cont hv h.weights hd hD.1 (fun _ : Fin n => 0) hl).2.1
    exact (le_div_iff₀ hv).mpr (hd'.trans (by linarith only [hQ,hr]))
  · unfold sizeTerm
    linarith only [hQ,hB,hr]
  have hopt : M/(12*c^2)+(2*q-1)*(c*M) = Price.benchmark (M^3/12) q :=
    short_optimum hm hq hq'
  linarith only [hopt,hB,hr',mul_le_mul_of_nonneg_left hQ ht.le,
    mul_le_mul_of_nonneg_right (show 2*q-1 ≤ 1 by linarith) (draft_nn w n)]

end OracleCount.Penalised.Extreme.Fast
