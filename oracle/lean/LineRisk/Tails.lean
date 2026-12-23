module

public import LineRisk.WindowLine

/-! # The tails of the upper bound

The windows of the tail bins have length 3w and distance 2w. So the integrals over the windows add
up to at most twice the integral over the tail. The tail integrals of f and f'² vanish. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f u : ℝ → ℝ} {b c w : ℝ} {n : ℕ}

/-- The integral outside [-b,b]. -/
def outside (u : ℝ → ℝ) (b : ℝ) : ℝ := (∫ x, u x) - ∫ x in -b..b, u x

theorem outside_tendsto (hu : Integrable u) : Tendsto (outside u) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral hu tendsto_neg_atTop_atBot tendsto_id).const_sub
    (∫ x, u x)
  rwa [sub_self] at h

theorem interval_le_integral (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) {a c : ℝ} (hac : a ≤ c) :
    ∫ x in a..c, u x ≤ ∫ x, u x := by
  rw [intervalIntegral.integral_of_le hac]
  exact setIntegral_le_integral hu (ae_of_all _ h0)

theorem outside_nonneg (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) (hb : 0 ≤ b) : 0 ≤ outside u b :=
  sub_nonneg.mpr (interval_le_integral hu h0 (by linarith))

theorem right_le_outside (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) (hb : 0 ≤ b) {a e : ℝ}
    (ha : b ≤ a) (hae : a ≤ e) : ∫ x in a..e, u x ≤ outside u b := by
  have hi (a e : ℝ) : IntervalIntegrable u volume a e := hu.intervalIntegrable
  have h1 : ∫ x in a..e, u x ≤ ∫ x in b..e, u x :=
    intervalIntegral.integral_mono_interval ha hae le_rfl (Eventually.of_forall h0) (hi _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-b) b) (hi b e)
  have h3 := interval_le_integral hu h0 (show -b ≤ e by linarith)
  rw [outside]; linarith

theorem left_le_outside (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) (hb : 0 ≤ b) {a e : ℝ}
    (ha : e ≤ -b) (hae : a ≤ e) : ∫ x in a..e, u x ≤ outside u b := by
  have hi (a e : ℝ) : IntervalIntegrable u volume a e := hu.intervalIntegrable
  have h1 : ∫ x in a..e, u x ≤ ∫ x in a..-b, u x :=
    intervalIntegral.integral_mono_interval le_rfl hae ha (Eventually.of_forall h0) (hi _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi a (-b)) (hi (-b) b)
  have h3 := interval_le_integral hu h0 (show a ≤ b by linarith)
  rw [outside]; linarith

/-- The windows to the right of c. -/
theorem right_windows (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hc : b ≤ c) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∫ x in c+2*i*w..c+2*i*w+3*w, u x ≤ 2*outside u b := by
  have hi (a e : ℝ) : IntervalIntegrable u volume a e := hu.intervalIntegrable
  have h1 (i : ℕ) : ∫ x in c+2*i*w..c+2*i*w+3*w, u x ≤
      (∫ x in c+2*i*w..c+2*(i+1:ℕ)*w, u x) +
        ∫ x in c+2*(i+1:ℕ)*w..c+2*(i+1+1:ℕ)*w, u x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by push_cast; linarith)
      (Eventually.of_forall h0) (hi _ _)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => c+2*(i:ℝ)*w) fun i _ => hi _ _,
    intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => c+2*((i+1:ℕ):ℝ)*w) fun i _ => hi _ _]
  have hm : 0 ≤ (m:ℝ)*w := by positivity
  have h2 : ∫ x in c+2*((0:ℕ):ℝ)*w..c+2*(m:ℝ)*w, u x ≤ outside u b :=
    right_le_outside hu h0 hb (by simpa using hc) (by push_cast; linarith)
  have h3 : ∫ x in c+2*((0+1:ℕ):ℝ)*w..c+2*((m+1:ℕ):ℝ)*w, u x ≤ outside u b :=
    right_le_outside hu h0 hb (by push_cast; linarith) (by push_cast; linarith)
  exact (add_le_add h2 h3).trans_eq (two_mul _).symm

/-- The windows to the left of c. -/
theorem left_windows (hu : Integrable u) (h0 : ∀ x, 0 ≤ u x) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hc : c ≤ -b) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∫ x in c-2*i*w-3*w..c-2*i*w-3*w+3*w, u x ≤ 2*outside u b := by
  have hi (a e : ℝ) : IntervalIntegrable u volume a e := hu.intervalIntegrable
  have h1 (i : ℕ) : ∫ x in c-2*i*w-3*w..c-2*i*w-3*w+3*w, u x ≤
      -(∫ x in c-2*i*w..c-2*(i+1:ℕ)*w, u x) -
        ∫ x in c-2*(i+1:ℕ)*w..c-2*(i+1+1:ℕ)*w, u x := by
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi (c-2*i*w) (c-2*(i+1:ℕ)*w)) (hi _ (c-2*(i+1+1:ℕ)*w))
    rw [← neg_add', h2, ← intervalIntegral.integral_symm]
    exact intervalIntegral.integral_mono_interval (by push_cast; linarith) (by linarith)
      (by linarith) (Eventually.of_forall h0) (hi _ _)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => c-2*(i:ℝ)*w) fun i _ => hi _ _,
    intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => c-2*((i+1:ℕ):ℝ)*w) fun i _ => hi _ _,
    ← intervalIntegral.integral_symm, sub_eq_add_neg, ← intervalIntegral.integral_symm]
  have hm : 0 ≤ (m:ℝ)*w := by positivity
  have h2 : ∫ x in c-2*(m:ℝ)*w..c-2*((0:ℕ):ℝ)*w, u x ≤ outside u b :=
    left_le_outside hu h0 hb (by simpa using hc) (by push_cast; linarith)
  have h3 : ∫ x in c-2*((m+1:ℕ):ℝ)*w..c-2*((0+1:ℕ):ℝ)*w, u x ≤ outside u b :=
    left_le_outside hu h0 hb (by push_cast; linarith) (by push_cast; linarith)
  exact (add_le_add h2 h3).trans_eq (two_mul _).symm

/-- Short windows have small mass, uniformly in the position. -/
theorem mass_small (h : LineH1 f) {v : ℝ} (hv : 0 ≤ v)
    (hv1 : v * ((∫ x, f x ^ 2) + 1) ≤ 1/4) (a : ℝ) : ∫ x in a..a+v, f x ≤ 1/2 := by
  set F := ∫ x, f x ^ 2
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hi := h.density.sq
  have h1 : ∫ x in a..a+v, f x ≤ ∫ x in a..a+v, ((F+1) + f x ^ 2/(4*(F+1))) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      h.density.integrable.intervalIntegrable
      (intervalIntegrable_const.add (hi.div_const _).intervalIntegrable) fun x _ => ?_
    have h2 : (F+1) + f x ^ 2/(4*(F+1)) - f x = (f x - 2*(F+1))^2/(4*(F+1)) := by
      field_simp; ring
    have h3 : 0 ≤ (f x - 2*(F+1))^2/(4*(F+1)) := by positivity
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const _).intervalIntegrable,
    intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul,
    add_sub_cancel_left] at h1
  have h4 := interval_le_integral hi (fun x => sq_nonneg _) (show a ≤ a+v by linarith)
  have h5 : (∫ x in a..a+v, f x ^ 2)/(4*(F+1)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **Both tails.** The chains start at points right of b and left of -b. -/
theorem tails_upper : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, LineH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ b w cL cR : ℝ, 0 ≤ b → 0 < w → 3*w * ((∫ x, f x ^ 2) + 1) ≤ 1/4 → b + w ≤ cR → cL ≤ -b →
    ∃ T : (Fin n → ℝ) → ℝ, Integrable T (sampleLaw n (tailLaw f)) ∧
      (∫ X, T X ∂sampleLaw n (tailLaw f)) ≤
        36*w^2*outside (fun x => deriv f x ^ 2) b + 4*A*outside f b/(n*w) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ ρ : ℝ → ℝ, (∀ z, ρ z ≤ z ∧ z - ρ z ≤ w) →
        ∀ M M', (∑ i ∈ Finset.range M,
          binLossOf f X (ρ (cL-2*(i+1:ℕ)*w)) (ρ (cL-2*(i:ℕ)*w))) +
        (∑ i ∈ Finset.range M', binLossOf f X (ρ (cR+2*(i:ℕ)*w)) (ρ (cR+2*(i+1:ℕ)*w))) ≤ T X := by
  obtain ⟨A, hA, ht⟩ := tail_var
  refine ⟨A, hA, fun {f} h n hn b w cL cR hb hw hs hR hL => ?_⟩
  have hf := h.density.integrable
  have h2 := h.deriv_sq
  have hf0 := h.density.nonneg
  have o1 := outside_nonneg hf hf0 hb
  have o2 := outside_nonneg h2 (fun x => sq_nonneg _) hb
  obtain ⟨T, hTi, hTe, hT⟩ := ht h n hn (fun i => (cR-w)+2*i*w) w
    (2*outside (fun x => deriv f x ^ 2) b) (2*outside f b) hw (by positivity) (by positivity)
    (fun i => mass_small h (by positivity) hs _)
    (right_windows hf hf0 hb hw.le (by linarith))
    (right_windows h2 (fun x => sq_nonneg _) hb hw.le (by linarith))
  obtain ⟨T', hTi', hTe', hT'⟩ := ht h n hn (fun i => cL-2*i*w-3*w) w
    (2*outside (fun x => deriv f x ^ 2) b) (2*outside f b) hw (by positivity) (by positivity)
    (fun i => mass_small h (by positivity) hs _)
    (left_windows hf hf0 hb hw.le hL)
    (left_windows h2 (fun x => sq_nonneg _) hb hw.le hL)
  refine ⟨fun X => T' X + T X, hTi'.add hTi, ?_, ?_⟩
  · rw [integral_add hTi' hTi]
    exact (add_le_add hTe' hTe).trans_eq (by ring)
  · filter_upwards [hT, hT'] with X h3 h4 ρ hρ M M'
    refine add_le_add (h4 (fun i => ρ (cL-2*(i+1:ℕ)*w)) (fun i => ρ (cL-2*(i:ℕ)*w))
      (fun i => ?_) M) (h3 (fun i => ρ (cR+2*(i:ℕ)*w)) (fun i => ρ (cR+2*(i+1:ℕ)*w))
      (fun i => ?_) M')
    · obtain ⟨a1, a2⟩ := hρ (cL-2*(i+1:ℕ)*w)
      obtain ⟨a3, a4⟩ := hρ (cL-2*(i:ℕ)*w)
      push_cast at a1 a2 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨a1, a2⟩ := hρ (cR+2*(i+1:ℕ)*w)
      obtain ⟨a3, a4⟩ := hρ (cR+2*(i:ℕ)*w)
      push_cast at a1 a2 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith

end OracleCount.LineRisk
