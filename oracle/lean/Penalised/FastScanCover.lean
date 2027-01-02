module
public import Penalised.FastPhasePrediction
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! A Gaussian bound for one endpoint square in the two-parameter scan.
A tangent exponential integrates exactly, even for a large strip error. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCover
open Real MeasureTheory ProbabilityTheory Set

def prefactor (u : ℝ) := (√(2*π))⁻¹ * exp (-(u^2)/2) / u

theorem shifted_tail {u : ℝ} (hu : 0 < u) (v : ℝ) :
    (gaussianReal 0 1).real (Ioi (u - v/u)) ≤ prefactor u * exp v := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) (u-v/u)).const_mul
    ((√(2*π))⁻¹ * exp (u^2/2))
  refine (integral_mono (integrable_gaussianPDFReal 0 1).restrict hi ?_).trans_eq ?_
  · intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x-u)])
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hu)]
    unfold prefactor
    have he : exp (u^2/2) * exp (-u * (u - v/u)) = exp (-(u^2)/2) * exp v := by
      rw [← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    calc
      _ = (√(2*π))⁻¹ * (exp (u^2/2) * exp (-u * (u-v/u))) / u := by ring
      _ = _ := by rw [he]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One-sided exceedance. G is the standardised common increment.
V controls the discarded strips and can be unbounded. -/
theorem random_shift {u : ℝ} (hu : 0 < u) {V G : Ω → ℝ}
    (hv : Measurable V) (hg : Measurable G) (hl : HasLaw G (gaussianReal 0 1) μ)
    (hind : IndepFun V G μ) (he : Integrable (fun ω => exp (V ω)) μ) :
    μ.real {ω | u - V ω/u < G ω} ≤ prefactor u * ∫ ω, exp (V ω) ∂μ := by
  let S := {z : ℝ × ℝ | u - z.1/u < z.2}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  change μ.real ((fun ω => (V ω, G ω)) ⁻¹' S) ≤ _
  rw [← map_measureReal_apply (hv.prodMk hg) hs,
    hind.map_prod_eq_prod_map_map hv.aemeasurable hg.aemeasurable, hl.map_eq]
  let ν := μ.map V
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (ν.prod (gaussianReal 0 1)) :=
    (integrable_const _).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  have hν : Integrable exp ν := (integrable_map_measure
    (by fun_prop) hv.aemeasurable).2 he
  rw [← integral_map hv.aemeasurable (f := exp) (by fun_prop), ← integral_const_mul]
  refine integral_mono hi.integral_prod_left (hν.const_mul _) ?_
  intro v
  change (∫ x, (Ioi (u - v/u)).indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1) ≤ _
  rw [integral_indicator_one measurableSet_Ioi]
  exact shifted_tail hu v

/-- Split a signed increment into a common core and two strips. The larger
strip suffices, so no joint law for the two maxima is needed. -/
theorem strip_split {u r d core a b l t : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hd : r ≤ d)
    (ha : u * a ≤ √r * l) (hb : u * b ≤ √r * t)
    (h : u * √d < core + a + b) :
    u - 2*l/u < core/√r ∨ u - 2*t/u < core/√r := by
  have hs := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) hu.le).trans_lt h
  by_contra! hn
  have h₁ := (div_le_iff₀ (sqrt_pos.mpr hr)).mp hn.1
  have h₂ := (div_le_iff₀ (sqrt_pos.mpr hr)).mp hn.2
  field_simp at h₁ h₂
  linarith [mul_lt_mul_of_pos_left hs hu]

/-- Union bound at the sharp polynomial scale, conditional on the
endpoint cover and a uniform strip exponential moment. -/
theorem scan_upper {ι : Type*} [Fintype ι] {u M K : ℝ} (hu : 0 < u)
    {E : Set Ω} {V G : ι → Ω → ℝ}
    (hc : ∀ ω ∈ E, ∃ i, u - V i ω/u < G i ω)
    (hn : (Fintype.card ι : ℝ) ≤ K * u^4)
    (hv : ∀ i, Measurable (V i)) (hg : ∀ i, Measurable (G i))
    (hl : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ)
    (hind : ∀ i, IndepFun (V i) (G i) μ)
    (he : ∀ i, Integrable (fun ω => exp (V i ω)) μ)
    (hm : ∀ i, (∫ ω, exp (V i ω) ∂μ) ≤ M) (hm0 : 0 ≤ M) :
    μ.real E ≤ K * M * (√(2*π))⁻¹ * u^3 * exp (-(u^2)/2) := by
  let S := fun i => {ω | u - V i ω/u < G i ω}
  have hp : 0 ≤ prefactor u := by unfold prefactor; positivity
  calc
    _ ≤ μ.real (⋃ i, S i) := measureReal_mono (fun ω h => mem_iUnion.mpr (hc ω h))
    _ ≤ ∑ i, μ.real (S i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, prefactor u * M := Finset.sum_le_sum fun i _ =>
      (random_shift hu (hv i) (hg i) (hl i) (hind i) (he i)).trans
        (mul_le_mul_of_nonneg_left (hm i) hp)
    _ = (Fintype.card ι : ℝ) * (prefactor u * M) := by simp
    _ ≤ K * u^4 * (prefactor u * M) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by unfold prefactor; field_simp

/-- Exponential moment needed when a strip maximum has the reflected
standard normal law. -/
theorem reflected_moment {V X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) μ)
    (a : ℝ) (h : IdentDistrib V (fun ω => a * |X ω|) μ μ) :
    Integrable (fun ω => exp (V ω)) μ ∧
      (∫ ω, exp (V ω) ∂μ) ≤ 2 * exp (a^2/2) := by
  have hi (t : ℝ) : Integrable (fun ω => exp (t * X ω)) μ := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact exp_pos _
  have hb (ω : Ω) : exp (a * |X ω|) ≤ exp (a * X ω) + exp (-a * X ω) := by
    rcases le_total 0 (X ω) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hd := h.comp measurable_exp
  have hm : Integrable (fun ω => exp (a * |X ω|)) μ :=
    ((hi a).add (hi (-a))).mono_nonneg hd.aemeasurable_snd.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) (Filter.Eventually.of_forall hb)
  refine ⟨hd.integrable_iff.mpr hm, hd.integral_eq.trans_le ?_⟩
  refine (integral_mono hm ((hi a).add (hi (-a))) hb).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi a) (hi (-a))]
  change mgf X μ a + mgf X μ (-a) = _
  simp [mgf_gaussianReal hX, two_mul]

/-- Endpoint grid for one rescaled window of length three. -/
abbrev Grid (u : ℝ) := Fin (⌊3*u^2⌋₊ + 1)

theorem grid_count {u : ℝ} (hu : 2 ≤ u) :
    (Fintype.card (Grid u × Grid u) : ℝ) ≤ 16 * u^4 := by
  simp only [Fintype.card_prod, Grid, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h : (⌊3*u^2⌋₊ : ℝ) + 1 ≤ 4*u^2 := by
    nlinarith [Nat.floor_le (show 0 ≤ 3*u^2 by positivity)]
  exact (mul_self_le_mul_self (by positivity) h).trans_eq (by ring)

theorem grid_cell {u x : ℝ} (hu : 2 ≤ u) (hx : x ∈ Icc (0:ℝ) 3) :
    ∃ i : Grid u, (i.val : ℝ)/u^2 ≤ x ∧ x ≤ (i.val : ℝ)/u^2 + 1/u^2 := by
  have hp : 0 < u := by linarith
  refine ⟨⟨⌊x*u^2⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hx.2 (sq_nonneg u)))⟩, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg hx.1 (sq_nonneg u)))
  rw [← add_div]
  exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le

/-- The inner grid endpoints leave a common core of length at least 1/2. -/
theorem grid_core {u x y : ℝ} (hu : 2 ≤ u) (hx : x ∈ Icc (0:ℝ) 3)
    (hy : y ∈ Icc (0:ℝ) 3) (hd : 1 ≤ y-x) :
    ∃ i j : Grid u, let a := (i.val : ℝ)/u^2 + 1/u^2
                    let b := (j.val : ℝ)/u^2
                    x ≤ a ∧ a ≤ x + 1/u^2 ∧ b ≤ y ∧ y ≤ b + 1/u^2 ∧ 1/2 ≤ b-a := by
  obtain ⟨i,hi,hi'⟩ := grid_cell hu hx
  obtain ⟨j,hj,hj'⟩ := grid_cell hu hy
  have ht : 1/u^2 ≤ 1/4 := (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by nlinarith))
  exact ⟨i,j,hi',add_le_add_left hi _,hj,hj',by linarith⟩

abbrev Box (u : ℝ) := Grid u × Grid u

/-- A single rescaled window. For valid grid pairs supply the standardised
core and two strip bounds. Unused pairs may reuse any valid triple.
No independence between boxes or between strips is required. -/
theorem window_upper {u M : ℝ} (hu : 2 ≤ u) (W : ℝ → Ω → ℝ)
    (G : Box u → Ω → ℝ) (V : Box u × Bool → Ω → ℝ)
    (hs : ∀ (i j : Grid u) (x y : ℝ) (ω : Ω),
      let a := (i.val : ℝ)/u^2 + 1/u^2
      let b := (j.val : ℝ)/u^2
      x ∈ Icc (0:ℝ) 3 → y ∈ Icc (0:ℝ) 3 →
      x ≤ a → a ≤ x + 1/u^2 → b ≤ y → y ≤ b + 1/u^2 → 1/2 ≤ b-a →
      G (i,j) ω = (W b ω - W a ω)/√(b-a) ∧
      u * (W a ω - W x ω) ≤ √(b-a) * (V ((i,j),false) ω / 2) ∧
      u * (W y ω - W b ω) ≤ √(b-a) * (V ((i,j),true) ω / 2))
    (hv : ∀ i, Measurable (V i)) (hg : ∀ i, Measurable (G i))
    (hl : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ)
    (hind : ∀ i, IndepFun (V i) (G i.1) μ)
    (he : ∀ i, Integrable (fun ω => exp (V i ω)) μ)
    (hm : ∀ i, (∫ ω, exp (V i ω) ∂μ) ≤ M) (hm0 : 0 ≤ M) :
    μ.real {ω | ∃ x ∈ Icc (0:ℝ) 3, ∃ y ∈ Icc (0:ℝ) 3,
      1 ≤ y - x ∧ u * √(y-x) < W y ω - W x ω} ≤
        32 * M * (√(2*π))⁻¹ * u^3 * exp (-(u^2)/2) := by
  have hp : 0 < u := by linarith
  refine scan_upper (G := fun i : Box u × Bool => G i.1) hp ?_ ?_ hv
    (fun i => hg i.1) (fun i => hl i.1) hind he hm hm0
  · rintro ω ⟨x,hx,y,hy,hd,hw⟩
    obtain ⟨i,j,ha,ha',hb,hb',hr⟩ := grid_core hu hx hy hd
    obtain ⟨hg',hl',ht'⟩ := hs i j x y ω hx hy ha ha' hb hb' hr
    have h := strip_split hp (by linarith)
      (d := y-x) (core := W ((j.val : ℝ)/u^2) ω - W ((i.val : ℝ)/u^2 + 1/u^2) ω)
      (by linarith) hl' ht' (by linarith)
    rw [← hg', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h.elim (fun h => ⟨((i,j),false),h⟩) (fun h => ⟨((i,j),true),h⟩)
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  unfold Box
  linarith [grid_count hu]

end OracleCount.Penalised.Extreme.Fast.ScanCover
