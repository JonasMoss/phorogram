module

public import TameBins.SparseEndsArm
import Mathlib.Tactic

/-!
# Sets with few bins

`Thin D f Y S`: the sets `S n` meet `o(Y n)` bins, and they contribute `o(Y n)` to `n * farMass`.
This holds for a bounded part (`rest_thin`), for an end with index more than one (`light_thin`), and
at an end of index one between a fixed place and the far region (`middle_thin`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends
open TameBins.Exhaust (seg Nice)

variable {f ψ : ℝ → ℝ} {e : End} {D Q T : Set ℝ} {S S' : ℕ → Set ℝ} {Y : ℕ → ℝ}
  {v w a c δ β R : ℝ} {n : ℕ}

/-- The set of `farMass`. -/
def Far (f : ℝ → ℝ) (n : ℕ) : Set ℝ := {x | n * (gap f x * f x) ≤ 1}

theorem measurableSet_far (hf : Density f) (n : ℕ) : MeasurableSet (Far f n) :=
  measurableSet_le (((Metric.continuous_infDist_pt _).measurable.mul hf.meas).const_mul _)
    measurable_const

def Thin (D : Set ℝ) (f : ℝ → ℝ) (Y : ℕ → ℝ) (S : ℕ → Set ℝ) : Prop := ∃ κ : ℕ → ℝ,
  (∀ᶠ n in atTop, MeetD D f n (S n) (κ n) ∧ n * (law f).real (S n ∩ Far f n) ≤ κ n) ∧
    Tendsto (fun n => κ n / Y n) atTop (𝓝 0)

theorem Thin.union (hf : Density f) (h : Thin D f Y S) (h' : Thin D f Y S') :
    Thin D f Y fun n => S n ∪ S' n := by
  have := isProb hf
  obtain ⟨κ, h1, h2⟩ := h
  obtain ⟨κ', h1', h2'⟩ := h'
  refine ⟨fun n => κ n + κ' n, ?_, by simpa only [add_div, add_zero] using h2.add h2'⟩
  filter_upwards [h1, h1'] with n h3 h4
  refine ⟨h3.1.union h4.1, ?_⟩
  rw [union_inter_distrib_right]
  have := mul_le_mul_of_nonneg_left (measureReal_union_le (μ := law f) (S n ∩ Far f n)
    (S' n ∩ Far f n)) (Nat.cast_nonneg (α := ℝ) n)
  linarith [h3.2, h4.2]

theorem Thin.mono (hf : Density f) (h : Thin D f Y S') (hS : ∀ᶠ n in atTop, S n ⊆ S' n) :
    Thin D f Y S := by
  have := isProb hf
  obtain ⟨κ, h1, h2⟩ := h
  refine ⟨κ, ?_, h2⟩
  filter_upwards [h1, hS] with n h3 h4
  refine ⟨h3.1.mono h4 le_rfl, le_trans ?_ h3.2⟩
  exact mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_inter_left _ h4))
    (Nat.cast_nonneg _)

theorem thin_empty (hf : Density f) : Thin D f Y fun _ => ∅ :=
  ⟨fun _ => 0, .of_forall fun n =>
    ⟨(MeetD.tally hf D n MeasurableSet.empty).mono subset_rfl (by simp), by simp⟩, by simp⟩

theorem Thin.biUnion {ι : Type*} (hf : Density f) (s : Finset ι) {S : ι → ℕ → Set ℝ}
    (h : ∀ i ∈ s, Thin D f Y (S i)) : Thin D f Y fun n => ⋃ i ∈ s, S i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thin_empty hf
  | insert i s hi ih =>
    simp only [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union hf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## Powers of `n` -/

/-- `Y` is larger than each power with exponent less than one. -/
def Big (Y : ℕ → ℝ) : Prop := ∀ β : ℝ, β < 1 → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≤ Y n

theorem Big.pow_div (h : Big Y) (hβ : β < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ β / Y n) atTop (𝓝 0) := by
  suffices h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ β / Y n) atTop (𝓝 0) by
    simpa only [mul_div_assoc, mul_zero] using h1.const_mul C
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 - β) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [h _ hβ] with n hn
    exact div_nonneg (by positivity) (le_trans (by positivity) hn)
  · filter_upwards [h ((1 + β) / 2) (by linarith), eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
    have h3 : (0 : ℝ) < (n : ℝ) ^ ((1 + β) / 2) := Real.rpow_pos_of_pos h0' _
    rw [div_le_iff₀ (h3.trans_le hn)]
    calc (n : ℝ) ^ β = (n : ℝ) ^ (-((1 - β) / 2)) * (n : ℝ) ^ ((1 + β) / 2) := by
          rw [← Real.rpow_add h0']; ring_nf
      _ ≤ _ := by gcongr

/-! ## The shells of an arm -/

theorem shell_weight (e : End) (v : ℝ) : ∃ m : ℝ, 0 ≤ m ∧
    |Real.exp (e.ρ * (v + Real.log 2)) - Real.exp (e.ρ * v)| * m = 1 ∧
      ∀ u ∈ Ioo v (v + Real.log 2), Real.exp (-(e.ρ * u)) ≤ m := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hv := Real.exp_pos v
  have h3 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
  rcases e.rho with h | h
  · refine ⟨Real.exp (-v), (Real.exp_pos _).le, ?_, fun u hu => ?_⟩
    · rw [h, one_mul, one_mul, Real.exp_add, h2, show Real.exp v * 2 - Real.exp v = Real.exp v by
        ring, abs_of_pos hv, mul_comm, h3]
    · rw [h, one_mul]; exact Real.exp_le_exp.2 (neg_le_neg hu.1.le)
  · refine ⟨2 * Real.exp v, by positivity, ?_, fun u hu => ?_⟩
    · rw [h, neg_one_mul, neg_one_mul, neg_add, Real.exp_add, Real.exp_neg (Real.log 2), h2,
        show Real.exp (-v) * 2⁻¹ - Real.exp (-v) = -(Real.exp (-v) / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    · rw [h, neg_one_mul, neg_neg, mul_comm, ← h2, ← Real.exp_add]
      exact Real.exp_le_exp.2 hu.2.le

theorem Arm.nice (h : Arm f e a) (hT : T ⊆ Ici a) : Nice f (e.pt '' T) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨u, hu, rfl⟩
  · exact h.pos u (hT hu)
  · exact (h.smooth u (hT hu)).contDiffWithinAt
  · exact h.slope u (hT hu)

/-- The bins that meet the first `K` shells. -/
theorem shells_few : ∃ C : ℝ, 0 < C ∧ ∀ f D e a, Density f → IsDomain f D → Arm f e a →
    ∀ n K : ℕ, MeetD D f n (e.pt '' Ioo a (a + K * Real.log 2))
      (C * ∑ k ∈ Finset.range K, (n * e.psi f (a + k * Real.log 2)) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, h1⟩ := few_goal
  refine ⟨C, hC, fun f D e a hf hD h n K => ?_⟩
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  induction K with
  | zero => simpa using MeetD.tally hf D n MeasurableSet.empty
  | succ K ih =>
    have h3 : a ≤ a + K * Real.log 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0.le)
    rw [Finset.sum_range_succ, mul_add, show a + ((K + 1 : ℕ) : ℝ) * Real.log 2 =
      a + K * Real.log 2 + Real.log 2 by push_cast; ring]
    set w := a + K * Real.log 2
    have hw : MeetD D f n (e.pt '' Ioo w (w + Real.log 2))
        (C * (n * e.psi f w) ^ (2 / 3 : ℝ)) := by
      obtain ⟨m, hm0, hm1, hm2⟩ := shell_weight e w
      obtain ⟨b, c, hbc, h4, h5, -⟩ := e.slice_Ioo (v := w) (w := w + Real.log 2) (by linarith)
      have hsub : Ioo w (w + Real.log 2) ⊆ Ici a := fun u hu => h3.trans hu.1.le
      have h6 := h.nice hsub
      have h7 : ∀ x ∈ e.pt '' Ioo w (w + Real.log 2), f x ≤ m * e.psi f w := by
        rintro _ ⟨u, hu, rfl⟩
        rw [e.f_pt f u]
        exact mul_le_mul (hm2 u hu) (h.antitone h3 (hsub hu) hu.1.le) (psi_nonneg hf e u) hm0
      rw [h4] at h6 h7 ⊢
      refine (h1 f D hf hD b c _ hbc ⟨h6.pos, h6.smooth,
        h6.monotone isOpen_Ioo ordConnected_Ioo⟩ h7 n).mono subset_rfl (le_of_eq ?_)
      rw [h5, ← mul_assoc |Real.exp _ - _|, hm1, one_mul]
    refine ((ih.union hw).union_null (S' := {e.pt w}) ?_ hf).mono ?_ le_rfl
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (e.pt w))] with x hx hx' using
        (hx hx').elim
    · rintro _ ⟨u, hu, rfl⟩
      rcases lt_trichotomy u w with h4 | h4 | h4
      · exact .inl (.inl (mem_image_of_mem _ ⟨hu.1, h4⟩))
      · exact .inr (by rw [h4]; rfl)
      · exact .inl (.inr (mem_image_of_mem _ ⟨h4, hu.2⟩))

/-- The bins that meet the part `a < u ≤ v` of an arm. -/
theorem part_few : ∃ C : ℝ, 0 < C ∧ ∀ f D e a, Density f → IsDomain f D → Arm f e a →
    ∀ (n : ℕ) (v : ℝ), MeetD D f n (e.pt '' Ioc a v) (C * ∑ k ∈ Finset.range (shells a v),
      (n * e.psi f (a + k * Real.log 2)) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := shells_few
  refine ⟨C, hC, fun f D e a hf hD h1 n v => (h f D e a hf hD h1 n _).mono ?_ le_rfl⟩
  exact image_mono fun u hu => ⟨hu.1, hu.2.trans_lt (lt_shells a v)⟩

/-- The far mass in a part of an arm is at most its length. -/
theorem far_le (hf : Density f) (h : Arm f e a) (hT : MeasurableSet T) (hTa : T ⊆ Ici a)
    (hv : volume T ≠ ⊤) (n : ℕ) : n * (law f).real (e.pt '' T ∩ Far f n) ≤ 2 * volume.real T := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp
  have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
  have hm : MeasurableSet (T ∩ e.pt ⁻¹' Far f n) :=
    hT.inter (e.continuous_pt.measurable (measurableSet_far hf n))
  have hv' : volume (T ∩ e.pt ⁻¹' Far f n) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hv.lt_top
  rw [← image_inter_preimage, law_slice hf e hm]
  have h1 : ‖∫ u in T ∩ e.pt ⁻¹' Far f n, e.psi f u‖ ≤
      2 / n * volume.real (T ∩ e.pt ⁻¹' Far f n) := by
    refine norm_setIntegral_le_of_norm_le_const hv' fun u hu => ?_
    rw [Real.norm_of_nonneg (psi_nonneg hf e u), le_div_iff₀ h0']
    have h2 : n * (gap f (e.pt u) * f (e.pt u)) ≤ 1 := hu.2
    have h3 := mul_le_mul_of_nonneg_right (h.lower u (hTa hu.1)) (hf.nonneg (e.pt u))
    have h4 := mul_le_mul_of_nonneg_left h3 h0'.le
    rw [End.psi]; linarith
  have h2 : volume.real (T ∩ e.pt ⁻¹' Far f n) ≤ volume.real T :=
    measureReal_mono inter_subset_left hv
  have h3 := (le_abs_self _).trans h1
  calc _ ≤ (n : ℝ) * (2 / n * volume.real T) := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by field_simp

/-- **An end of index one**, up to the far region. -/
theorem middle_thin (hf : Density f) (hD : IsDomain f D) (h : Arm f e a) (hs : Slow (e.psi f) a)
    (hδ : 0 < δ) {v : ℕ → ℝ} (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * e.psi f (v n) = δ)
    (hY : ∀ᶠ n in atTop, beyond (e.psi f) v n ≤ Y n) :
    Thin D f Y fun n => e.pt '' Ioc a (v n) := by
  obtain ⟨C, hC, h1⟩ := part_few
  set A := C * (12 * δ ^ (2 / 3 : ℝ)) + 2 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨fun n => A * v n, ?_, ?_⟩
  · filter_upwards [hv] with n h2
    have hv0 : 0 < v n := one_pos.trans_le (h.one_le.trans h2.1)
    refine ⟨(h1 f D e a hf hD h n (v n)).mono subset_rfl ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hs.sum_le h2.1 h2.2 hδ) hC.le
      rw [hA, add_mul]; linarith
    · refine (far_le hf h measurableSet_Ioc (fun u hu => hu.1.le) (by simp) n).trans ?_
      rw [Real.volume_real_Ioc_of_le h2.1, hA, add_mul]
      have : 0 ≤ C * (12 * δ ^ (2 / 3 : ℝ)) * v n := by positivity
      linarith [h.one_le]
  · have h2 := (hs.level_div hv hδ).const_mul A
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    all_goals
      filter_upwards [hv, hY, hs.beyond_ge hv hδ one_pos] with n h3 h4 h5
      have hv0 : 0 < v n := one_pos.trans_le (h.one_le.trans h3.1)
      rw [one_mul] at h5
      have h6 := hv0.trans_le h5
    · exact div_nonneg (by positivity) (h6.le.trans h4)
    · rw [mul_div_assoc]
      gcongr

/-- **An end of index more than one.** -/
theorem light_thin (hf : Density f) (hD : IsDomain f D) (h : Arm f e a) (hs : Light (e.psi f) a)
    (hY : Big Y) : Thin D f Y fun _ => e.arm a := by
  obtain ⟨C, hC, h1⟩ := part_few
  obtain ⟨α, B, hα, hB, h2⟩ := hs
  have ha0 : 0 < a := one_pos.trans_le h.one_le
  set A := C * (2 * e.psi f a ^ (2 / 3 : ℝ))
  have hA : 0 ≤ A := mul_nonneg hC.le (mul_nonneg two_pos.le
    (Real.rpow_nonneg (psi_nonneg hf e a) _))
  have hU : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => A * (n : ℝ) ^ (5 / 6 : ℝ) + 2 * (n : ℝ) ^ (1 / 6 : ℝ) +
    B / (α - 1) * (n : ℝ) ^ (1 - (α - 1) / 6), ?_, ?_⟩
  · filter_upwards [hU.eventually_ge_atTop a, eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
    obtain ⟨U, hUn⟩ : ∃ U, U = (n : ℝ) ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
    rw [← hUn] at hn
    have hU0 : 0 < U := ha0.trans_le hn
    have tail : n * ∫ u in Ioi U, e.psi f u ≤ B / (α - 1) * (n : ℝ) ^ (1 - (α - 1) / 6) := by
      have h3 : ∫ u in Ioi U, e.psi f u ≤ ∫ u in Ioi U, B * u ^ (-α) :=
        setIntegral_mono_on (integrableOn_psi hf.integrable e measurableSet_Ioi)
          ((integrableOn_Ioi_rpow_of_lt (by linarith) hU0).const_mul B) measurableSet_Ioi
          fun u hu => h2 u (hn.trans (le_of_lt hu))
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hU0,
        show -α + 1 = -(α - 1) by ring, neg_div_neg_eq] at h3
      have h4 : U ^ (-(α - 1)) = (n : ℝ) ^ (1 / 6 * -(α - 1)) := by
        rw [hUn, ← Real.rpow_mul h0'.le]
      rw [h4] at h3
      calc _ ≤ (n : ℝ) * (B * ((n : ℝ) ^ (1 / 6 * -(α - 1)) / (α - 1))) := by gcongr
        _ = B / (α - 1) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 6 * -(α - 1))) := by
          rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add h0']; ring_nf
    have hsplit : e.arm a = e.pt '' Ioc a U ∪ e.pt '' Ioi U := by
      rw [← image_union, Ioc_union_Ioi_eq_Ioi hn, End.arm]
    have := isProb hf
    have hp : ∀ s : ℝ, 0 ≤ (n : ℝ) ^ s := fun s => by positivity
    rw [hsplit]
    constructor
    · refine ((h1 f D e a hf hD h n U).union (MeetD.tally hf D n
        (e.measurableSet_slice measurableSet_Ioi))).mono subset_rfl (add_le_add ?_ ?_)
      · have h3 : ∑ k ∈ Finset.range (shells a U), (n * e.psi f (a + k * Real.log 2)) ^ (2 / 3 : ℝ)
            ≤ 2 * U * (n * e.psi f a) ^ (2 / 3 : ℝ) := by
          refine (Finset.sum_le_card_nsmul _ _ ((n * e.psi f a) ^ (2 / 3 : ℝ))
            fun k _ => ?_).trans ?_
          · have h4 : a ≤ a + k * Real.log 2 := le_add_of_nonneg_right
              (mul_nonneg (Nat.cast_nonneg _) (by linarith [log_two_ge]))
            have h5 := psi_nonneg hf e (a + k * Real.log 2)
            have h6 := h.antitone self_mem_Ici h4 h4
            gcongr
          · rw [Finset.card_range, nsmul_eq_mul]
            have h7 := psi_nonneg hf e a
            gcongr
            exact shells_le h.one_le hn
        have h4 : C * (2 * U * (n * e.psi f a) ^ (2 / 3 : ℝ)) = A * (n : ℝ) ^ (5 / 6 : ℝ) := by
          rw [Real.mul_rpow h0'.le (psi_nonneg hf e a), hUn,
            show (5 / 6 : ℝ) = 1 / 6 + 2 / 3 by norm_num, Real.rpow_add h0']
          ring
        have h5 := mul_le_mul_of_nonneg_left h3 hC.le
        rw [h4] at h5
        linarith [hp (1 / 6)]
      · rw [e.setIntegral_slice measurableSet_Ioi]; exact tail
    · have h3 := far_le hf h (measurableSet_Ioc (a := a) (b := U)) (fun u hu => hu.1.le) (by simp) n
      rw [Real.volume_real_Ioc_of_le hn] at h3
      have h4 : (law f).real (e.pt '' Ioi U ∩ Far f n) ≤ ∫ u in Ioi U, e.psi f u := by
        rw [← law_slice hf e measurableSet_Ioi]
        exact measureReal_mono inter_subset_left
      have h5 := measureReal_union_le (μ := law f) (e.pt '' Ioc a U ∩ Far f n)
        (e.pt '' Ioi U ∩ Far f n)
      rw [union_inter_distrib_right]
      have h6 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h4 _)) h0'.le
      have h7 := mul_nonneg hA (hp (5 / 6))
      rw [← hUn]
      linarith
  · have h3 := ((hY.pow_div (show (5 / 6 : ℝ) < 1 by norm_num) A).add
      (hY.pow_div (show (1 / 6 : ℝ) < 1 by norm_num) 2)).add
      (hY.pow_div (show 1 - (α - 1) / 6 < 1 by linarith) (B / (α - 1)))
    simpa only [add_div, add_zero] using h3

/-! ## The bounded part -/

theorem law_le (hf : Density f) (hT : MeasurableSet T) (hc : ∀ x ∈ T, f x ≤ c)
    (hv : volume T < ⊤) : (law f).real T ≤ c * volume.real T := by
  rw [law_real hf hT]
  have h1 : ‖∫ x in T, f x‖ ≤ c * volume.real T := by
    refine norm_setIntegral_le_of_norm_le_const hv fun x hx => ?_
    rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hc x hx
  exact (le_abs_self _).trans h1

theorem rest_thin (hf : Shape f) (hQ : MeasurableSet Q) (h : Mild D f Q)
    (hR : ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0) (hY : Big Y) : Thin D f Y fun _ => Q := by
  have hd := hf.density
  have := isProb hd
  obtain ⟨C, hC, h1, h2⟩ := h
  set P := (finite_places hf).toFinset with hP
  set B := P.card * (2 * C) + 2 * |R| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨fun n => C * (n : ℝ) ^ (2 / 3 : ℝ) + B * (n : ℝ) ^ (1 / 2 : ℝ), ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n h0
    have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
    refine ⟨(h2 n).mono subset_rfl (le_add_of_nonneg_right (by positivity)), ?_⟩
    obtain ⟨h, hh⟩ : ∃ h, h = (n : ℝ) ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
    have hh0 : 0 < h := hh ▸ Real.rpow_pos_of_pos h0' _
    have hnh : (n : ℝ) * h = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hh]; nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add h0']; norm_num
    have hhh : (n : ℝ) * h * h = 1 := by
      rw [hnh, hh, ← Real.rpow_add h0']; norm_num
    have hsub : Q ∩ Far f n ⊆ (⋃ s ∈ P, Q ∩ Icc (s - h) (s + h)) ∪
        ((Q ∩ {x | f x ≤ h} ∩ Icc (-|R|) |R|) ∪ (Q ∩ {x | f x ≤ 0})) := by
      rintro x ⟨hxQ, hxF⟩
      by_cases hx : gap f x < h
      · obtain ⟨s, hs, hxs⟩ := (Metric.infDist_lt_iff (insert_nonempty _ _)).1 hx
        rw [Real.dist_eq, abs_lt] at hxs
        exact .inl (mem_iUnion₂.2 ⟨s, (finite_places hf).mem_toFinset.2 hs, hxQ,
          by linarith [hxs.1], by linarith [hxs.2]⟩)
      by_cases hx' : x ∈ Icc (-R) R
      · refine .inr (.inl ⟨⟨hxQ, ?_⟩, by linarith [hx'.1, le_abs_self R],
          hx'.2.trans (le_abs_self R)⟩)
        have h3 := mul_le_mul_of_nonneg_right (not_lt.1 hx) (hd.nonneg x)
        have h4 : n * (gap f x * f x) ≤ 1 := hxF
        have h5 := mul_le_mul_of_nonneg_left h3 h0'.le
        have h6 : (n * h) * f x ≤ (n * h) * h := by linarith
        exact le_of_mul_le_mul_left h6 (by positivity)
      · exact .inr (.inr ⟨hxQ, (hR x hxQ hx').le⟩)
    have m1 : MeasurableSet (Q ∩ {x | f x ≤ h} ∩ Icc (-|R|) |R|) :=
      (hQ.inter (measurableSet_le hd.meas measurable_const)).inter measurableSet_Icc
    have k1 : (law f).real (⋃ s ∈ P, Q ∩ Icc (s - h) (s + h)) ≤ P.card * (C * (2 * h)) := by
      refine (measureReal_biUnion_finset_le P _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (C * (2 * h)) fun s _ => ?_).trans (by simp)
      refine (law_le hd (hQ.inter measurableSet_Icc) (fun x hx => h1 x hx.1)
        ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)).trans ?_
      gcongr
      refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]; linarith
    have k2 : (law f).real (Q ∩ {x | f x ≤ h} ∩ Icc (-|R|) |R|) ≤ h * (2 * |R|) := by
      refine (law_le hd m1 (fun x hx => hx.1.2)
        ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)).trans ?_
      gcongr
      refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg R])]; linarith
    have k3 : (law f).real (Q ∩ {x | f x ≤ 0}) ≤ 0 := by
      rw [law_real hd (hQ.inter (measurableSet_le hd.meas measurable_const))]
      refine le_of_eq (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)
      exact le_antisymm hx.2 (hd.nonneg x)
    have k4 := (measureReal_mono (μ := law f) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add k1 ((measureReal_union_le _ _).trans (add_le_add k2 k3))))
    have k5 := mul_le_mul_of_nonneg_left k4 h0'.le
    have k6 : (n : ℝ) * (P.card * (C * (2 * h)) + (h * (2 * |R|) + 0)) =
        B * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← hnh, hB]; ring
    rw [k6] at k5
    exact k5.trans (le_add_of_nonneg_left (by positivity))
  · have h3 := (hY.pow_div (show (2 / 3 : ℝ) < 1 by norm_num) C).add
      (hY.pow_div (show (1 / 2 : ℝ) < 1 by norm_num) B)
    simpa only [add_div, add_zero] using h3

end TameBins.Sparse.Ends
