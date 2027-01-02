module

public import HaarRisk.KnotBase
import Mathlib.Tactic

/-! Passing from a fixed tilt to both assertions of (7) in
oracle/notes/knot-stein.md. The width cost is not assumed bounded. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot.Many
open MeasureTheory Filter Set Real
open scoped Topology

def line (r b w : ℝ) := (1-8*b^3)*r + b^2/2*w
def bound (r w : ℝ) := r + w * min w 1 ^ 2 / 4096

/-- Round the slope up, so only the intercept needs an approximation. -/
theorem mesh {r ε : ℝ} (hr : r ≤ 1) (hε : 0 < ε) :
    ∃ s : Finset ℝ, (∀ b ∈ s, 0 < b ∧ b ≤ 1/16) ∧
      ∀ w, 0 ≤ w → ∃ b ∈ s, bound r w ≤ line r b w + ε := by
  let U (b : ℝ) := {x | x < b ∧ (1-8*x^3)*r < (1-8*b^3)*r + ε}
  have hop (b : ℝ) : IsOpen (U b) := isOpen_lt continuous_id continuous_const |>.inter
    (isOpen_lt (show Continuous (fun x : ℝ => (1-8*x^3)*r) by fun_prop) continuous_const)
  have hcov : Icc (0:ℝ) (1/32) ⊆ ⋃ b ∈ Ioc (0:ℝ) (1/16), U b := by
    intro t ht
    have h : ∀ᶠ b in 𝓝[>] t, (1-8*t^3)*r < (1-8*b^3)*r + ε :=
      (show Continuous (fun b : ℝ => (1-8*b^3)*r + ε) by fun_prop).continuousWithinAt.eventually
        (lt_mem_nhds (by dsimp; linarith))
    have hh : ∀ᶠ b in 𝓝[>] t, b < 1/16 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [ht.2]))
    obtain ⟨b,hb,hb',hb''⟩ := (h.and (hh.and self_mem_nhdsWithin)).exists
    have hb0 : t < b := hb''
    exact mem_biUnion (show b ∈ Ioc (0:ℝ) (1/16) from ⟨ht.1.trans_lt hb0,hb'.le⟩) ⟨hb0,hb⟩
  obtain ⟨s,hs,hf,h⟩ := isCompact_Icc.elim_finite_subcover_image (fun b _ => hop b) hcov
  refine ⟨hf.toFinset, fun b hb => hs (hf.mem_toFinset.mp hb), ?_⟩
  intro w hw
  let t := min w 1 / 32
  have ht : t ∈ Icc (0:ℝ) (1/32) :=
    ⟨by unfold t; positivity, div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)⟩
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (h ht)
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 hb'.1.le 2) hw
  have he : 8*t^3*r ≤ 8*t^2*(w/32) := by
    rw [show 8*t^3*r = 8*t^2*(t*r) by ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right ht.1 hr).trans
      (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))) (by positivity)
  refine ⟨b, hf.mem_toFinset.mpr hb, ?_⟩
  have hi := hb'.2
  unfold line bound
  change (1-8*t^3)*r < (1-8*b^3)*r + ε at hi
  have ht' : min w 1 = 32*t := by unfold t; ring
  rw [ht']
  linarith only [hsq, he, hi]

def slack (r b w x : ℝ) := max 0 (line r b w - x)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W R : Ω → ℝ} {r : ℝ}

theorem slack_int (hw : Integrable W P) (hx : Integrable R P) (r b : ℝ) :
    Integrable (fun ω => slack r b (W ω) (R ω)) P :=
  (integrable_const (0:ℝ)).sup
    (((integrable_const ((1-8*b^3)*r)).add (hw.const_mul (b^2/2))).sub hx)

theorem slack_mean (hw : Integrable W P) (hx : Integrable R P) (r b : ℝ) :
    line r b (∫ ω, W ω ∂P) - (∫ ω, R ω ∂P) ≤ ∫ ω, slack r b (W ω) (R ω) ∂P := by
  have h : Integrable (fun ω => line r b (W ω)) P :=
    (integrable_const _).add (hw.const_mul _)
  have he : (∫ ω, line r b (W ω) - R ω ∂P) ≤ ∫ ω, slack r b (W ω) (R ω) ∂P :=
    integral_mono (h.sub hx) (slack_int hw hx _ _) fun ω => le_max_right _ _
  rw [integral_sub h hx] at he
  unfold line at he ⊢
  rwa [integral_add (integrable_const _) (hw.const_mul _), integral_const_mul (b^2/2) W, integral_const,
    probReal_univ, one_smul] at he

theorem mesh_apply {s : Finset ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ w, 0 ≤ w → ∃ b ∈ s, bound r w ≤ line r b w + a)
    (hw : Integrable W P) (hx : Integrable R P) (hn : ∀ ω, 0 ≤ W ω) :
    let err := ∑ b ∈ s, ∫ ω, slack r b (W ω) (R ω) ∂P
    a * P.real {ω | R ω + 2*a < bound r (W ω)} ≤ err ∧
      bound r (∫ ω, W ω ∂P) ≤ (∫ ω, R ω ∂P) + a + err := by
  let V (ω : Ω) := ∑ b ∈ s, slack r b (W ω) (R ω)
  have hn' (b : ℝ) (ω : Ω) : 0 ≤ slack r b (W ω) (R ω) := le_max_left _ _
  have hi (b : ℝ) (_ : b ∈ s) := slack_int hw hx r b
  constructor
  · have hs : {ω | R ω + 2*a < bound r (W ω)} ⊆ {ω | a ≤ V ω} := by
      intro ω hω
      obtain ⟨b,hb,he⟩ := h _ (hn ω)
      have ht : line r b (W ω) - R ω ≤ slack r b (W ω) (R ω) := le_max_right _ _
      exact le_trans (by change R ω + 2*a < bound r (W ω) at hω; linarith :
        a ≤ slack r b (W ω) (R ω)) (Finset.single_le_sum (fun j _ => hn' j ω) hb)
    have hp : 0 ≤ᵐ[P] V := ae_of_all _ fun ω => Finset.sum_nonneg fun b _ => hn' b ω
    have he := mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum s hi) a
    unfold V at he
    rw [integral_finsetSum s hi] at he
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) ha.le).trans he
  obtain ⟨b,hb,he⟩ := h _ (integral_nonneg hn)
  have hh := (slack_mean hw hx r b).trans
    (Finset.single_le_sum (f := fun j => ∫ ω, slack r j (W ω) (R ω) ∂P) (fun j _ => integral_nonneg (hn' j)) hb)
  linarith

/-- A one-sided law in probability and in mean, from the expected
positive part of each fixed-slope deficit. -/
theorem optimize_many {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
    {Q : ∀ n, Measure (Ξ n)} [∀ n, IsProbabilityMeasure (Q n)]
    {w x : ∀ n, Ξ n → ℝ} (hr : r ≤ 1)
    (hw : ∀ n, Integrable (w n) (Q n)) (hx : ∀ n, Integrable (x n) (Q n))
    (hn : ∀ n ω, 0 ≤ w n ω)
    (hs : ∀ b : ℝ, 0 < b → b ≤ 1/16 →
      Tendsto (fun n => ∫ ω, slack r b (w n ω) (x n ω) ∂Q n) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Q n).real {ω | x n ω + ε < bound r (w n ω)}) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, bound r (∫ ω, w n ω ∂Q n) ≤ (∫ ω, x n ω ∂Q n) + ε := by
  have ha := half_pos hε
  obtain ⟨s,hb,h⟩ := mesh hr ha
  let err (n : ℕ) := ∑ b ∈ s, ∫ ω, slack r b (w n ω) (x n ω) ∂Q n
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using tendsto_finsetSum s (f := fun b n =>
      ∫ ω, slack r b (w n ω) (x n ω) ∂Q n) (fun b h => hs b (hb b h).1 (hb b h).2)
  have hm (n : ℕ) := mesh_apply ha h (hw n) (hx n) (hn n)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => err n / (ε/2)) atTop (𝓝 0) by
        simpa using he.div_const (ε/2)) (fun _ => measureReal_nonneg) ?_
    intro n
    apply (le_div_iff₀ ha).mpr
    have hh := (hm n).1
    rw [show 2*(ε/2) = ε by ring, mul_comm] at hh
    exact hh
  filter_upwards [he.eventually_lt_const ha] with n hlt
  unfold err at hlt
  linarith [(hm n).2]

end OracleCount.Knot.Many
