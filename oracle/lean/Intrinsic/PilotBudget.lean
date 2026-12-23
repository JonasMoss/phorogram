module

public import TailCounts.Attain

/-! Uniform excess over sample-dependent families, for example all bin
budgets above a minimum. A single feasible comparison bounds the entire
curve. Neither attainment of the truth infimum nor independence is needed. -/

open Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

variable {E : Type*} [SeminormedAddCommGroup E]

def bestLoss (f : E) (S : Set E) : ℝ := ⨅ c : S, ‖(c : E) - f‖ ^ 2

theorem constrained_excess {S : Set E} {f g H : E} {τ η : ℝ}
    (hH : H ∈ S) (hτ : 0 ≤ τ) (hη : 0 < η)
    (hfit : ∀ c ∈ S, ‖H-g‖^2 ≤ ‖c-g‖^2 + τ) :
    0 ≤ ‖H-f‖^2 - bestLoss f S ∧
    ‖H-f‖^2 - bestLoss f S ≤ η * bestLoss f S +
      (1 + 1/η) * (8 * ‖g-f‖^2 + 2*τ) := by
  have : Nonempty S := ⟨⟨H,hH⟩⟩
  constructor
  · exact sub_nonneg.mpr (ciInf_le (f := fun c : S => ‖(c:E)-f‖^2)
      ⟨0, by rintro _ ⟨c,rfl⟩; exact sq_nonneg _⟩ ⟨H,hH⟩)
  let D := 2 * ‖g-f‖ + Real.sqrt τ
  have hd : D^2 ≤ 8 * ‖g-f‖^2 + 2*τ := by
    unfold D
    linarith only [Real.sq_sqrt hτ, sq_nonneg (2 * ‖g-f‖ - Real.sqrt τ)]
  have h : (‖H-f‖^2 - (1+1/η)*(8 * ‖g-f‖^2 + 2*τ))/(1+η) ≤ bestLoss f S := by
    apply le_ciInf
    intro c
    rw [div_le_iff₀ (by positivity : 0 < 1+η)]
    have ha : ‖H-g‖ ≤ ‖(c:E)-g‖ + Real.sqrt τ := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
      linarith only [hfit _ c.2, Real.sq_sqrt hτ,
        mul_nonneg (norm_nonneg ((c:E)-g)) (Real.sqrt_nonneg τ)]
    have hb : ‖H-f‖ ≤ ‖(c:E)-f‖ + D := by
      unfold D
      have hc := norm_sub_le_norm_sub_add_norm_sub (c:E) f g
      rw [norm_sub_rev f g] at hc
      linarith only [ha,hc,norm_sub_le_norm_sub_add_norm_sub H g f]
    have hc : 2 * ‖(c:E)-f‖ * D ≤ η * ‖(c:E)-f‖^2 + 1/η * D^2 := by
      field_simp
      linarith only [sq_nonneg (η * ‖(c:E)-f‖ - D)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2, hc,
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+1/η)]
  rw [div_le_iff₀ (by positivity : 0 < 1+η)] at h
  linarith

/-- The worst excess over all admissible budgets is controlled by the
loss of a single common feasible histogram. -/
theorem simultaneous_excess {ι : Type*} [Nonempty ι] (S : ι → Set E) (H : ι → E)
    {f g C : E} {τ η : ℝ} (hC : ∀ i, C ∈ S i) (hH : ∀ i, H i ∈ S i)
    (hτ : 0 ≤ τ) (hη : 0 < η)
    (hfit : ∀ i, ∀ c ∈ S i, ‖H i-g‖^2 ≤ ‖c-g‖^2 + τ) :
    (⨆ i, |‖H i-f‖^2 - bestLoss f (S i)|) ≤
      η * ‖C-f‖^2 + (1 + 1/η) * (8 * ‖g-f‖^2 + 2*τ) := by
  apply ciSup_le
  intro i
  obtain ⟨h0,h1⟩ := constrained_excess (f := f) (hH i) hτ hη (hfit i)
  rw [abs_of_nonneg h0]
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hη.le) le_rfl)
  exact ciInf_le (f := fun c : S i => ‖(c:E)-f‖^2)
    ⟨0, by rintro _ ⟨c,rfl⟩; exact sq_nonneg _⟩ ⟨C,hC i⟩

/-- Uniform transfer of the benchmark loss across a menu of constraints.
The common comparator only needs bounded scaled risk. The last smallness
hypothesis combines pilot risk and squared-loss optimization tolerance. -/
theorem pilot_menu_limit {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Nonempty (ι n)] (μ : ∀ n, Measure (Ω n))
    (S : ∀ n, Ω n → ι n → Set E) (H : ∀ n, Ω n → ι n → E)
    (f : E) (g C : ∀ n, Ω n → E) (τ : ∀ n, Ω n → ℝ)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hfit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, 0 ≤ τ n x ∧
      (∀ i, C n x ∈ S n x i) ∧ (∀ i, H n x i ∈ S n x i) ∧
      ∀ i, ∀ c ∈ S n x i, ‖H n x i - g n x‖^2 ≤ ‖c - g n x‖^2 + τ n x)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun x => ⨆ i, |‖H n x i-f‖^2 - bestLoss f (S n x i)|) (μ n))
    {M : ℝ} (hM : 0 < M)
    (hc : ∀ᶠ n in atTop, Integrable (fun x => ‖C n x-f‖^2) (μ n) ∧
      r n * (∫ x, ‖C n x-f‖^2 ∂μ n) ≤ M)
    (hd : ∀ᶠ n in atTop, Integrable (fun x => 8*‖g n x-f‖^2 + 2*τ n x) (μ n))
    (hl : Tendsto (fun n => r n * ∫ x, 8*‖g n x-f‖^2 + 2*τ n x ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ x, (⨆ i, |‖H n x i-f‖^2 - bestLoss f (S n x i)|) ∂μ n)
      atTop (𝓝 0) := by
  let Y := fun n (x : Ω n) => ⨆ i, |‖H n x i-f‖^2 - bestLoss f (S n x i)|
  have hn (n) (x : Ω n) : 0 ≤ Y n x := Real.iSup_nonneg fun _ => abs_nonneg _
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (mul_nonneg (hr n) (integral_nonneg (hn n))), fun ε he => ?_⟩
  let η := ε/(2*M)
  have hη : 0 < η := by unfold η; positivity
  have heq : η*M = ε/2 := by unfold η; field_simp
  filter_upwards [hfit,hm,hc,hd,(hl.const_mul (1+1/η)).eventually
    (gt_mem_nhds (show (1+1/η)*0 < ε/2 by rw [mul_zero]; positivity))]
    with n hF hY hC hD hsmall
  have hb : ∀ᵐ x ∂μ n, Y n x ≤ η * ‖C n x-f‖^2 +
      (1+1/η)*(8*‖g n x-f‖^2 + 2*τ n x) := by
    filter_upwards [hF] with x hx
    exact simultaneous_excess _ _ hx.2.1 hx.2.2.1 hx.1 hη hx.2.2.2
  have hi : Integrable (fun x => η * ‖C n x-f‖^2 +
      (1+1/η)*(8*‖g n x-f‖^2 + 2*τ n x)) (μ n) :=
    (hC.1.const_mul η).add (hD.const_mul _)
  have hy : Integrable (Y n) (μ n) := hi.mono' hY (hb.mono fun x hx => by
    rw [Real.norm_of_nonneg (hn n x)]; exact hx)
  have h := integral_mono_ae hy hi hb
  rw [integral_add (hC.1.const_mul _) (hD.const_mul _), integral_const_mul,
    integral_const_mul] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (hr n))
  linarith only [hsmall, heq, mul_le_mul_of_nonneg_left hC.2 hη.le]

end OracleCount.Intrinsic
