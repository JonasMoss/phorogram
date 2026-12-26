module

public import TameBins.SureEndSum
import Mathlib.Tactic

/-!
# The family of a critical end

`end_fam`: the blocks of `arm_fam` for an end with the limit `3/2`, up to a place beyond which there are
few observations.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Sparse.Ends TameBins.Profile.Tails TameBins.Profile.Tails.CritRange TameBins.Total
open Edge (Slow lam mass Kind)

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a : ℝ} {n m N p q : ℕ}

/-- The ends of the shells in the coordinate `u`. -/
theorem span_exp (e : End) (m p q : ℕ) :
    (e.ρ = 1 ∧ spanL (jd e m) (kd e) p q = Real.exp (vv m p) ∧
      spanR (jd e m) (kd e) p q = Real.exp (vv m q)) ∨
    (e.ρ = -1 ∧ spanL (jd e m) (kd e) p q = Real.exp (-vv m q) ∧
      spanR (jd e m) (kd e) p q = Real.exp (-vv m p)) := by
  rcases e.rho with h | h
  · refine .inl ⟨h, ?_, ?_⟩ <;> simp only [kd, jd, h, ite_true, spanL, spanR, vv, two_zpow]
      <;> push_cast <;> rfl
  · have h1 : ¬(-1 : ℝ) = 1 := by norm_num
    refine .inr ⟨h, ?_, ?_⟩ <;> simp only [kd, jd, h, h1, ite_false, spanL, spanR, vv, two_zpow] <;>
      congr 1 <;> push_cast <;> ring

theorem span_le (h : p ≤ q) : spanL (jd e m) (kd e) p q ≤ spanR (jd e m) (kd e) p q := by
  rcases span_exp e m p q with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2, Real.exp_le_exp]
  · exact vv_mono h
  · exact neg_le_neg (vv_mono h)

/-- The shells are a part of the arm. -/
theorem shells_sub (h : p ≤ q) :
    Shells e.z e.σ (jd e m) (kd e) p q ⊆ e.pt '' Icc (vv m p) (vv m q) := by
  intro x hx
  have h1 := img_sub e.dir (span_le h) hx
  rw [e.mem_slice]
  have h0 := spanL_pos.trans_le h1.1
  refine ⟨h0, ?_⟩
  rcases span_exp e m p q with ⟨h4, h2, h3⟩ | ⟨h4, h2, h3⟩ <;> rw [h2, h3] at h1 <;> rw [h4]
  · rw [one_mul]; exact ⟨(Real.le_log_iff_exp_le h0).2 h1.1, (Real.log_le_iff_le_exp h0).2 h1.2⟩
  · have h5 := (Real.le_log_iff_exp_le h0).2 h1.1
    have h6 := (Real.log_le_iff_le_exp h0).2 h1.2
    constructor <;> linarith

theorem sub_shells : e.pt '' Ioo (vv m p) (vv m q) ⊆ Shells e.z e.σ (jd e m) (kd e) p q := by
  intro x hx
  obtain ⟨h0, h1⟩ := e.mem_slice.1 hx
  refine img_mem e.dir ?_
  rcases span_exp e m p q with ⟨h4, h2, h3⟩ | ⟨h4, h2, h3⟩ <;> rw [h2, h3] <;> rw [h4] at h1
  · rw [one_mul] at h1
    exact ⟨(Real.lt_log_iff_exp_lt h0).1 h1.1, (Real.log_lt_iff_lt_exp h0).1 h1.2⟩
  · exact ⟨(Real.lt_log_iff_exp_lt h0).1 (by linarith [h1.2]),
      (Real.log_lt_iff_lt_exp h0).1 (by linarith [h1.1])⟩

theorem law_real (hf : Density f) {A : Set ℝ} (hA : MeasurableSet A) : (law f).real A = ∫ x in A, f x :=
  hf.real_eq hA

/-- The tails of `ψ` tend to zero. -/
theorem psi_tail (hf : Density f) (e : End) : Tendsto (fun b => ∫ u in Ioi b, e.psi f u) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_psi hf.integrable e (measurableSet_Ioi (a := (0 : ℝ)))) tendsto_id
  have h1 := (tendsto_const_nhds (x := ∫ u in Ioi 0, e.psi f u)).sub h
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  have hi := integrableOn_psi hf.integrable e (measurableSet_Ioi (a := (0 : ℝ)))
  rw [id, intervalIntegral.integral_of_le hb, ← Ioc_union_Ioi_eq_Ioi hb, setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hb)), add_sub_cancel_left]

/-- The probability of an arm. -/
theorem arm_law (hf : Density f) (e : End) (m : ℕ) :
    (law (vf f e.z e.σ)).real ((kd e).arm (jd e m)) ≤ ∫ u in Ioi (vv m 0), e.psi f u := by
  have hmeas : MeasurableSet ((kd e).arm (jd e m)) := by
    unfold kd; split_ifs
    exacts [measurableSet_Ici, measurableSet_Icc]
  have : IsProbabilityMeasure (law f) := hf.prob
  rw [← (view_law (f := f) (z := e.z) e.dir).measureReal_preimage hmeas.nullMeasurableSet,
    ← integral_Ici_eq_integral_Ioi, ← e.setIntegral_slice measurableSet_Ici,
    ← law_real hf (e.measurableSet_slice measurableSet_Ici)]
  have h0 : (law f).real {e.z} = 0 := by
    rw [law_real hf (measurableSet_singleton _)]; simp
  refine (measureReal_mono (s₂ := {e.z} ∪ e.pt '' Ici (vv m 0)) (fun x hx => ?_)
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (by rw [h0, zero_add]))
  have hx : e.σ * (x - e.z) ∈ (kd e).arm (jd e m) := hx
  have h1 : 0 ≤ e.σ * (x - e.z) := by
    unfold kd at hx; split_ifs at hx
    · exact (zpow_pos two_pos _).le.trans hx
    · exact hx.1
  rcases h1.eq_or_lt with h1 | h1
  · left
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · rcases e.dir with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
    · simpa [sub_eq_zero] using h2
  · right
    obtain ⟨u, h2, h3⟩ := arm_exp e m hx h1
    rw [e.mem_slice]
    refine ⟨h1, ?_⟩
    rw [h3, Real.log_exp, ← mul_assoc, e.sq_rho, one_mul]; exact h2

/-- The integral over the row is at most of the order `n`. -/
theorem row_le (hf : Density f) (h : Crit' f e a) (n : ℕ) {U : ℝ} (hU : a ≤ U) (hU1 : 0 ≤ a) :
    (n : ℝ) ^ (2 / 3 : ℝ) * ∫ u in a..U, e.psi (rate f) u ≤ 2 * U + 2 * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hi := (integrableOn_psi hf.integrable e (measurableSet_Ioc (a := a) (b := U)))
  have hi' : IntervalIntegrable (e.psi f) volume a U :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).2 hi
  have hc : IntervalIntegrable (e.psi (rate f)) volume a U :=
    (h.crit.cont.mono fun x hx => by
      rw [uIcc_of_le hU] at hx; exact hx.1).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  have h1 := intervalIntegral.integral_mono_on hU (hc.const_mul ((n : ℝ) ^ (2 / 3 : ℝ)))
    ((intervalIntegrable_const (c := (2 : ℝ))).add ((hi'.const_mul (n : ℝ)).const_mul 2)) fun u hu => by
      have h2 := h.upper u hu.1
      have h3 := psi_nonneg hf e u
      have h4 : (n * e.psi f u) ^ (2 / 3 : ℝ) ≤ 1 + n * e.psi f u := by
        have h5 : 0 ≤ n * e.psi f u := mul_nonneg hn h3
        rcases le_total (n * e.psi f u) 1 with h6 | h6
        · linarith [Real.rpow_le_one h5 h6 (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
        · have := Real.rpow_le_rpow_of_exponent_le h6 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
          rw [Real.rpow_one] at this; linarith
      rw [Real.mul_rpow hn h3] at h4
      calc _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (2 * e.psi f u ^ (2 / 3 : ℝ)) := by gcongr
        _ ≤ _ := by linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hi'.const_mul _).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hU]
  have h7 : ∫ u in Ioc a U, e.psi f u ≤ 1 := by
    rw [← e.setIntegral_slice measurableSet_Ioc, ← law_real hf (e.measurableSet_slice measurableSet_Ioc)]
    have : IsProbabilityMeasure (law f) := hf.prob
    exact measureReal_le_one
  have h8 := mul_le_mul_of_nonneg_left h7 hn
  rw [smul_eq_mul]; linarith

/-- **The family of a critical end.** -/
theorem end_fam : ∃ (Λ : ℝ) (M : ℕ → ℝ), 2 ≤ Λ ∧ (∀ i, 0 ≤ M i) ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (e : End)
    (a : ℝ) (m : ℕ), Density f → IsDomain f D → Bal f e a → a ≤ vv m 0 →
      ∫ u in Ioi (vv m 0), e.psi f u ≤ 1 / 2 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ T : ℝ,
        0 < T → T ≤ K * n → (n : ℝ) ^ (2 / 3 : ℝ) ≤ T →
        rowEnd (e.psi f) Λ (vv m 0) n ≤ min (1 / (2 * K)) (ε / (32 * Λ)) * T →
        (n : ℝ) ^ (2 / 3 : ℝ) * ∫ u in vv m 0..rowEnd (e.psi f) Λ (vv m 0) n, e.psi (rate f) u ≤ 2 * T →
        ∃ (G : Set (Fin n → ℝ)) (N : ℕ), (samples f n).real Gᶜ ≤ 3 / (n : ℝ) ^ 2 ∧
          Fam f D n M G (Shells e.z e.σ (jd e m) (kd e) 0 N) (ε * T)
            (ε * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2) (ε * T) (1 / (n : ℝ) ^ 2) ∧
          n * ∫ x in e.pt '' Ici (vv m N), f x ≤ 2 * ε * T := by
  obtain ⟨Λ, B, M, hΛ, hB, hM, H⟩ := arm_fam
  refine ⟨Λ, M, hΛ, hM, fun f D e a m hf hD h hm hI ε K hε hK => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have hK0 : 0 < K := by linarith
  filter_upwards [H (kd e) (jd e m) f D e.z e.σ e.dir hf hD (h.slow hm) (h.sub hm hD)
    ((arm_law hf e m).trans hI) (h.lam_anti hm) ε (16 * K) hε (by positivity),
    exists_row h hm hΛ B, eventually_gt_atTop 0] with n H hrow hn T hT hTn hTK hU hsum
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨N, r1, r2, r3, r4, r5, r6⟩ := hrow
  set U := rowEnd (e.psi f) Λ (vv m 0) n with hUdef
  have hKT : T ≤ K * T := le_mul_of_one_le_left hT.le hK
  have u1 : U ≤ 1 / (2 * K) * T := hU.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le)
  have u2 : U ≤ ε / (32 * Λ) * T := hU.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le)
  have u3 : 2 * K * U ≤ T := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at u1; linarith
  have u4 : 32 * Λ * U ≤ ε * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at u2; linarith
  have hU0 : 0 ≤ U := by linarith [h.big, vv_zero_le m N]
  have hUT : 2 * U ≤ T := by nlinarith
  have hNn : N ≤ n := by
    have : 2 * U ≤ n := by
      have : K * (2 * U) ≤ K * n := by linarith
      exact le_of_mul_le_mul_left this hK0
    exact_mod_cast r5.trans this
  have hcr : ContinuousOn (e.psi (rate f)) (Ici a) := h.crit.cont
  have hsum' : ∑ j ∈ Finset.range N, lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) ^ (2 / 3 : ℝ) ≤
      16 * K * T := by
    refine (h.row_sum hm n N).trans ?_
    have h1 : ∫ u in vv m 0..vv m N, e.psi (rate f) u ≤ ∫ u in vv m 0..U, e.psi (rate f) u := by
      refine intervalIntegral.integral_mono_interval le_rfl (vv_zero_le m N) r2 ?_ ?_
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_)
        exact h.crit.nonneg (hm.trans hu.1.le)
      · exact (hcr.mono fun x hx => by
          rw [uIcc_of_le ((vv_zero_le m N).trans r2)] at hx
          exact hm.trans hx.1).intervalIntegrable
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
    nlinarith
  obtain ⟨G, N₂, g1, g2, g3, g4⟩ := H N T r1 (by nlinarith) hNn hT (by nlinarith) (by nlinarith)
    (fun j hj => r4.trans ((mul_le_mul_of_nonneg_left (h.crit.antitone
      (hm.trans (vv_zero_le m _)) (hm.trans (vv_zero_le m _)) (vv_mono (Nat.succ_le_of_lt hj))) hn0.le).trans
        (h.lam_place hm n j).1))
    (fun hk => lt_of_lt_of_le (by linarith) (h.pole_mass hm hf hk r1 (hΛ.trans r4))) hsum'
  refine ⟨G, N₂, g1, g3, ?_⟩
  have hint (S : Set ℝ) (hS : MeasurableSet S) := integrableOn_psi hf.integrable e hS
  have t1 := h.tail_mass (Λ := Λ) hm hf n N r2 r3 ((h.from hm).stop_lt hΛ0 n).le
  have t2 : n * ∫ u in Ioo (vv m N₂) (vv m N), e.psi f u ≤ ε * T := by
    refine le_trans ?_ g4
    have : IsProbabilityMeasure (law f) := hf.prob
    rw [← e.setIntegral_slice measurableSet_Ioo, ← law_real hf (e.measurableSet_slice measurableSet_Ioo)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono sub_shells (measure_ne_top _ _)) hn0.le
  rw [e.setIntegral_slice measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    ← Ioc_union_Ioi_eq_Ioi (vv_mono g2), setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint _ measurableSet_Ioc) (hint _ measurableSet_Ioi), integral_Ioc_eq_integral_Ioo, mul_add]
  linarith [mul_pos hε hT]

end TameBins.Sure
