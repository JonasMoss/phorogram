module

public import Halving.Gain
public import Halving.Chi
import Mathlib.Tactic

/-! # The profile of the halving oracle is not constant

The mean gain is bounded on two intervals, with h³ = 16 and h³ = 48, by a computation in natural
numbers that the kernel of Lean runs (`cert_lo`, `cert_up`). Beyond, a halving is worth it except
with a small probability (`risk_step`). So the periodic limit profile P has P ≤ 0.7214 at one phase
and P ≥ 0.7227 at another (`profile_gap`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Halving
open HaarRisk

/-! ### The computation -/

set_option maxRecDepth 100000 in
theorem cert_lo : 5156*(512*M^7) ≤ 10000*fin 512 FL (next 64 FL (next 8 FL [1])) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert_up : 10000*fin 1536 FU (next 192 FU (next 24 FU (next 3 FU [0, 1]))) ≤
    23731*(512*M^15) := by decide +kernel

/-! ### The laws -/

/-- The log length of an interval with h³/16 = A. -/
def wid (A : ℝ) : ℝ := Real.log (16*A)/3

theorem wid_exp {A : ℝ} (hA : 0 < A) : Real.exp (3*wid A) = 16*A := by
  rw [wid, mul_div_cancel₀ _ (by norm_num), Real.exp_log (by positivity)]

theorem wid_half {A : ℝ} (hA : 0 < A) : wid A - Real.log 2 = wid (A/8) := by
  rw [wid, wid, show 16*(A/8) = (16*A)/2^3 by ring, Real.log_div (by positivity) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem law_step {A : ℝ} (hA : 0 < A) : law (wid A) = stepLaw A (law (wid (A/8))) := by
  rw [gain_law, wid_half hA, wid_exp hA, mul_div_cancel_left₀ _ (by norm_num)]; rfl

theorem law_wid {A : ℝ} (hA : 0 < A) : Supp (law (wid A)) (4*A/3) := by
  have h := law_supp (wid A)
  rw [wid_exp hA] at h
  filter_upwards [h] with g hg
  exact ⟨hg.1, by linarith [hg.2]⟩

/-- The mean gain. -/
def mg (A : ℝ) : ℝ := ∫ g, g ∂law (wid A)

theorem mg_lo : 0.5156 ≤ mg 1 := by
  have hd : (0:ℝ) < 1/512 := by norm_num
  have s0 := law_wid (A := 1/512) (by norm_num)
  have s1 := law_wid (A := 1/64) (by norm_num)
  have s2 := law_wid (A := 1/8) (by norm_num)
  have s3 := law_wid (A := 1) (by norm_num)
  have e1 : law (wid (1/64)) = stepLaw ((8:ℕ)*(1/512)) (law (wid (1/512))) := by
    rw [law_step (by norm_num)]; norm_num
  have e2 : law (wid (1/8)) = stepLaw ((64:ℕ)*(1/512)) (law (wid (1/64))) := by
    rw [law_step (by norm_num)]; norm_num
  have e3 : law (wid 1) = stepLaw ((512:ℕ)*(1/512)) (law (wid (1/8))) := by
    rw [law_step (by norm_num)]; norm_num
  have f1 : 8 + 2*(([1]:List ℕ).length-1) ≤ FL.length := by rw [FL_length]; simp
  have l1 : (next 8 FL [1]).length = 9 := next_length f1
  have t1 : total (next 8 FL [1]) = M := by rw [next_total FL_tab f1]; simp [total]
  have f2 : 64 + 2*((next 8 FL [1]).length-1) ≤ FL.length := by rw [FL_length, l1]; norm_num
  have l2 : (next 64 FL (next 8 FL [1])).length = 81 := by rw [next_length f2, l1]
  have t2 : total (next 64 FL (next 8 FL [1])) = M^3 := by rw [next_total FL_tab f2, t1]; ring
  have f3 : 512 + 2*((next 64 FL (next 8 FL [1])).length-1) ≤ FL.length := by
    rw [FL_length, l2]; norm_num
  have c1 := (lo_start s0 (1/512)).step s0 hd FL_tab f1 FL_le (e1 ▸ s1)
  rw [← e1] at c1
  have c2 := c1.step s1 hd FL_tab f2 FL_le (e2 ▸ s2)
  rw [← e2] at c2
  have h := fin_lo c2 s2 hd f3 FL_le (e3 ▸ s3)
  rw [← e3, t2] at h
  have hc : (5156*(512*M^7) : ℝ) ≤ 10000*fin 512 FL (next 64 FL (next 8 FL [1])) := by
    exact_mod_cast cert_lo
  have hM := pow_pos M_pos 7
  push_cast at h
  rw [show ((M:ℝ)^3*(M:ℝ)^3*M) = (M:ℝ)^7 by ring] at h
  change _ ≤ (M:ℝ)^7*mg 1 at h
  refine le_of_mul_le_mul_left ?_ hM
  linarith

theorem mg_up : mg 3 ≤ 2.3731 := by
  have hd : (0:ℝ) < 1/512 := by norm_num
  have s0 := law_wid (A := 3/4096) (by norm_num)
  have s4 := law_wid (A := 3) (by norm_num)
  have e1 : law (wid (3/512)) = stepLaw ((3:ℕ)*(1/512)) (law (wid (3/4096))) := by
    rw [law_step (by norm_num)]; norm_num
  have e2 : law (wid (3/64)) = stepLaw ((24:ℕ)*(1/512)) (law (wid (3/512))) := by
    rw [law_step (by norm_num)]; norm_num
  have e3 : law (wid (3/8)) = stepLaw ((192:ℕ)*(1/512)) (law (wid (3/64))) := by
    rw [law_step (by norm_num)]; norm_num
  have e4 : law (wid 3) = stepLaw ((1536:ℕ)*(1/512)) (law (wid (3/8))) := by
    rw [law_step (by norm_num)]; norm_num
  have f1 : 3 + 2*(([0, 1]:List ℕ).length-1) ≤ FU.length := by rw [FU_length]; simp
  set u1 := next 3 FU [0, 1] with hu1
  have l1 : u1.length = 6 := next_length f1
  have t1 : total u1 = M := by rw [hu1, next_total FU_tab f1]; simp [total]
  have f2 : 24 + 2*(u1.length-1) ≤ FU.length := by rw [FU_length, l1]; norm_num
  set u2 := next 24 FU u1 with hu2
  have l2 : u2.length = 35 := by rw [hu2, next_length f2, l1]
  have t2 : total u2 = M^3 := by rw [hu2, next_total FU_tab f2, t1]; ring
  have f3 : 192 + 2*(u2.length-1) ≤ FU.length := by rw [FU_length, l2]; norm_num
  set u3 := next 192 FU u2 with hu3
  have l3 : u3.length = 261 := by rw [hu3, next_length f3, l2]
  have t3 : total u3 = M^7 := by rw [hu3, next_total FU_tab f3, t2]; ring
  have f4 : 1536 + 2*(u3.length-1) ≤ FU.length := by rw [FU_length, l3]; norm_num
  obtain ⟨s1, c1⟩ := (up_start s0 (by norm_num : _ ≤ (1/512:ℝ))).step s0 (by norm_num) hd FU_tab f1 FU_ge
  rw [← e1, ← hu1] at s1 c1
  obtain ⟨s2, c2⟩ := c1.step s1 le_rfl hd FU_tab f2 FU_ge
  rw [← e2, ← hu2] at s2 c2
  obtain ⟨s3, c3⟩ := c2.step s2 le_rfl hd FU_tab f3 FU_ge
  rw [← e3, ← hu3] at s3 c3
  have h := fin_up c3 s3 hd f4 FU_ge (e4 ▸ s4)
  rw [← e4, t3] at h
  have hc : (10000*fin 1536 FU u3 : ℝ) ≤ 23731*(512*M^15) := by exact_mod_cast cert_up
  have hM := pow_pos M_pos 15
  push_cast at h
  rw [show ((M:ℝ)^7*(M:ℝ)^7*M) = (M:ℝ)^15 by ring] at h
  change (M:ℝ)^15*mg 3 ≤ _ at h
  refine le_of_mul_le_mul_left ?_ hM
  linarith

/-! ### Longer intervals -/

/-- The mean of (Y² - A)⁺. -/
def ex (A : ℝ) : ℝ := ∫ y, max 0 (y^2 - A) ∂gaussianReal 0 1

theorem sq_int : Integrable (fun y : ℝ => y^2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

theorem sq_mean : ∫ y, y^2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

theorem ex_int {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun y : ℝ => max 0 (y^2 - A)) (gaussianReal 0 1) := by
  refine sq_int.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (sq_nonneg _) (by linarith)

theorem ex_anti {A B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) : ex B ≤ ex A :=
  integral_mono (ex_int (hA.trans h)) (ex_int hA) fun y => max_le_max le_rfl (by linarith)

theorem ex_nonneg (A : ℝ) : 0 ≤ ex A := integral_nonneg fun _ => le_max_left _ _

theorem psi_bounds {A t : ℝ} (hA : 0 ≤ A) (ht : A ≤ t) : t - 1 ≤ psi t ∧ psi t ≤ t - 1 + ex A := by
  have i1 : Integrable (fun y : ℝ => t - y^2) (gaussianReal 0 1) := (integrable_const t).sub sq_int
  have e : ∫ y, (t - y^2) ∂gaussianReal 0 1 = t - 1 := by
    rw [integral_sub (integrable_const t) sq_int, sq_mean]; simp
  constructor
  · rw [← e]; exact integral_mono i1 (psi_int t) fun y => le_max_right _ _
  · rw [← e, ex, ← integral_add i1 (ex_int hA)]
    refine integral_mono (psi_int t) (i1.add (ex_int hA)) fun y => max_le ?_ ?_
    · change 0 ≤ t - y^2 + max 0 (y^2 - A); linarith [le_max_right 0 (y^2-A)]
    · change _ ≤ t - y^2 + max 0 (y^2 - A); linarith [le_max_left 0 (y^2-A)]

theorem mg_step {A : ℝ} (hA : 0 < A) :
    A - 1 + 2*mg (A/8) ≤ mg A ∧ mg A ≤ A - 1 + 2*mg (A/8) + ex A := by
  have s := law_wid (A := A/8) (by positivity)
  have i1 : Integrable (fun g : ℝ => g) (law (wid (A/8))) := s.int monotone_id
  have i2 : Integrable (fun q : ℝ × ℝ => q.1+q.2) ((law (wid (A/8))).prod (law (wid (A/8)))) :=
    s.int2 monotone_id
  have e : ∫ q : ℝ × ℝ, (q.1+q.2) ∂(law (wid (A/8))).prod (law (wid (A/8))) = 2*mg (A/8) := by
    rw [integral_prod _ i2]
    have (g : ℝ) : ∫ u, (g+u) ∂law (wid (A/8)) = g + mg (A/8) := by
      rw [integral_add (integrable_const _) i1]; simp [mg]
    simp only [this]
    rw [integral_add i1 (integrable_const _)]; simp [mg]; ring
  have ip : Integrable (fun q : ℝ × ℝ => psi (A+(q.1+q.2)))
      ((law (wid (A/8))).prod (law (wid (A/8)))) := s.int2 (shift_mono psi_mono A)
  have hm : mg A = ∫ q : ℝ × ℝ, psi (A+(q.1+q.2)) ∂(law (wid (A/8))).prod (law (wid (A/8))) := by
    rw [mg, law_step hA]; exact step_mean (law_step hA ▸ law_wid hA)
  have il (r : ℝ) : ∫ q : ℝ × ℝ, (r + (q.1+q.2)) ∂(law (wid (A/8))).prod (law (wid (A/8))) =
      r + 2*mg (A/8) := by rw [integral_add (integrable_const _) i2, e]; simp
  constructor
  · rw [hm, ← il]
    refine integral_mono_ae ((integrable_const _).add i2) ip ?_
    filter_upwards [s.prod] with q hq
    linarith [(psi_bounds (t := A+(q.1+q.2)) hA.le (by linarith [hq.1])).1]
  · rw [hm, show A - 1 + 2*mg (A/8) + ex A = (A - 1 + ex A) + 2*mg (A/8) by ring, ← il]
    refine integral_mono_ae ip ((integrable_const _).add i2) ?_
    filter_upwards [s.prod] with q hq
    linarith [(psi_bounds (t := A+(q.1+q.2)) hA.le (by linarith [hq.1])).2]

/-- The mean cost of an interval of length h is h³/12 + 1 less the mean gain. -/
theorem risk_mg {A : ℝ} (hA : 0 < A) :
    Real.exp (wid A) * field.risk (wid A) = 4*A/3 + 1 - mg A := by
  rw [risk_gain, wid_exp hA, mg]; ring

theorem risk_step {A : ℝ} (hA : 0 < A) :
    field.risk (wid (8*A)) ≤ field.risk (wid A) ∧
    field.risk (wid A) - ex (8*A)/(2*Real.exp (wid A)) ≤ field.risk (wid (8*A)) := by
  have h8 : 8*A/8 = A := by ring
  have e : Real.exp (wid (8*A)) = 2*Real.exp (wid A) := by
    have := wid_half (A := 8*A) (by positivity)
    rw [h8] at this
    rw [← this, Real.exp_sub, Real.exp_log two_pos]; ring
  have h1 := risk_mg (A := 8*A) (by positivity)
  have h2 := risk_mg hA
  obtain ⟨h3, h4⟩ := mg_step (A := 8*A) (by positivity)
  rw [h8] at h3 h4
  rw [e] at h1
  have hp := Real.exp_pos (wid A)
  constructor
  · refine le_of_mul_le_mul_left ?_ hp; linarith
  · refine le_of_mul_le_mul_left ?_ hp
    have : Real.exp (wid A) * (field.risk (wid A) - ex (8*A)/(2*Real.exp (wid A))) =
        Real.exp (wid A) * field.risk (wid A) - ex (8*A)/2 := by field_simp
    rw [this]; linarith

theorem risk_far {A : ℝ} (hA : 0 < A) (n : ℕ) :
    field.risk (wid A + n*Real.log 2) ≤ field.risk (wid A) ∧
    field.risk (wid A) - ex (8*A)/Real.exp (wid A)*(1-(1/2)^n) ≤
      field.risk (wid A + n*Real.log 2) := by
  have e (n : ℕ) : wid A + n*Real.log 2 = wid (8^n*A) := by
    rw [wid, wid, show 16*(8^n*A) = (16*A)*(2^(3*n)) by rw [pow_mul]; norm_num; ring,
      Real.log_mul (x := 16*A) (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [e] at ih ⊢
    obtain ⟨h1, h2⟩ := risk_step (A := 8^n*A) (by positivity)
    rw [show 8*(8^n*A) = 8^(n+1)*A by ring] at h1 h2
    refine ⟨h1.trans ih.1, ?_⟩
    have h3 : ex (8^(n+1)*A) ≤ ex (8*A) := ex_anti (by positivity) (by
      have : (8:ℝ) ≤ 8^(n+1) := by rw [pow_succ]; linarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 8)]
      nlinarith)
    have h4 : Real.exp (wid (8^n*A)) = 2^n*Real.exp (wid A) := by
      rw [← e, Real.exp_add, mul_comm, Real.exp_natCast_mul, Real.exp_log two_pos]
    have hp := Real.exp_pos (wid A)
    have h5 : ex (8^(n+1)*A)/(2*Real.exp (wid (8^n*A))) ≤
        ex (8*A)/Real.exp (wid A)*((1/2)^n*(1/2)) := by
      rw [h4]
      calc _ ≤ ex (8*A)/(2*(2^n*Real.exp (wid A))) := by gcongr
        _ = _ := by rw [one_div, inv_pow]; field_simp
    have h6 := ih.2
    rw [pow_succ]
    nlinarith

theorem log_two_mem : Real.log 2 ∈ AddSubgroup.closure (logSteps half) :=
  AddSubgroup.subset_closure ⟨1/2, Finset.mem_singleton_self _, .inl (by
    rw [one_div, Real.log_inv, neg_neg])⟩

/-- The profile is close to the risk of a single interval. -/
theorem profile_near {P : ℝ → ℝ} (hP : FieldProfile field P) {A : ℝ} (hA : 0 < A) :
    P (wid A) ≤ field.risk (wid A) ∧
    field.risk (wid A) - ex (8*A)/Real.exp (wid A) ≤ P (wid A) := by
  have per (n : ℕ) : P (wid A + n*Real.log 2) = P (wid A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hP.periods _ log_two_mem (wid A + n*Real.log 2)]
      congr 1; push_cast; ring
  have ht : Tendsto (fun n : ℕ => wid A + n*Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (Real.log_pos one_lt_two))
  have l := (hP.limit.comp ht).add_const (P (wid A))
  simp only [Function.comp_def, per, sub_add_cancel, zero_add] at l
  refine ⟨le_of_tendsto' l fun n => (risk_far hA n).1, ge_of_tendsto' l fun n => ?_⟩
  refine le_trans ?_ (risk_far hA n).2
  have : 0 ≤ ex (8*A)/Real.exp (wid A) := div_nonneg (ex_nonneg _) (Real.exp_pos _).le
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]

/-! ### The gap -/

theorem exp_sq : Integrable (fun z : ℝ => Real.exp (3*z^2/8)) (gaussianReal 0 1) ∧
    ∫ z, Real.exp (3*z^2/8) ∂gaussianReal 0 1 = 2 := by
  have e (z : ℝ) : gaussianPDFReal 0 1 z * Real.exp (3*z^2/8) =
      (√(2*Real.pi))⁻¹ * Real.exp (-(1/8)*z^2) := by
    rw [pdf_eq, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1 : Integrable fun z : ℝ => Real.exp (-(1/8)*z^2) := integrable_exp_neg_mul_sq (by norm_num)
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
        (ae_of_all _ fun x => gaussianPDF_lt_top)]
    refine (h1.const_mul (√(2*Real.pi))⁻¹).congr (ae_of_all _ fun z => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
    exact (e z).symm
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have := Real.pi_pos
    rw [show (2*Real.pi)⁻¹*(Real.pi/(1/8)) = 2^2 by field_simp; norm_num,
      Real.sqrt_sq (by norm_num)]

theorem ex_24 : ex 24 ≤ 0.00025 := by
  obtain ⟨i, e⟩ := exp_sq
  have h1 : ex 24 ≤ ∫ y, (8/3*Real.exp (-10))*Real.exp (3*y^2/8) ∂gaussianReal 0 1 := by
    refine integral_mono (ex_int (by norm_num)) (i.const_mul _) fun y => ?_
    change _ ≤ (8/3*Real.exp (-10))*Real.exp (3*y^2/8)
    rw [mul_assoc, ← Real.exp_add]
    refine max_le (by positivity) ?_
    linarith [Real.add_one_le_exp (-10 + 3*y^2/8)]
  rw [integral_const_mul, e] at h1
  have h2 : (22000:ℝ) ≤ Real.exp 10 := by
    have h3 := pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le) 10
    rw [← Real.exp_natCast_mul] at h3
    refine le_trans (by norm_num) (h3.trans (by norm_num))
  have h3 : Real.exp (-10) ≤ 1/22000 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- **The profile of the halving oracle is not constant.** -/
theorem profile_gap {P : ℝ → ℝ} (hP : FieldProfile field P) :
    P (Real.log 16/3) ≤ 0.7214 ∧ 0.7227 ≤ P (Real.log 48/3) := by
  have w1 : wid 1 = Real.log 16/3 := by rw [wid]; norm_num
  have w3 : wid 3 = Real.log 48/3 := by rw [wid]; norm_num
  have cube {A : ℝ} (hA : 0 < A) : Real.exp (wid A)^3 = 16*A := by
    rw [← wid_exp hA, ← Real.exp_natCast_mul]; norm_num
  have c1 := cube one_pos
  have c3 := cube (A := 3) (by norm_num)
  have h1 : 2.5198 ≤ Real.exp (wid 1) := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (Real.exp_pos _).le three_ne_zero
    norm_num at this c1; linarith
  have h3 : Real.exp (wid 3) ≤ 3.6343 := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (by norm_num) three_ne_zero
    norm_num at this c3; linarith
  rw [← w1, ← w3]
  constructor
  · refine (profile_near hP one_pos).1.trans (le_of_mul_le_mul_left ?_ (Real.exp_pos (wid 1)))
    rw [risk_mg one_pos]
    have := mg_lo; norm_num at this h1 ⊢; linarith
  · refine le_trans ?_ (profile_near hP (by norm_num : (0:ℝ) < 3)).2
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (wid 3))
    rw [mul_sub, risk_mg (by norm_num), mul_div_cancel₀ _ (Real.exp_pos _).ne']
    have := mg_up; have h24 := ex_24; norm_num at this h24 h3 ⊢; linarith

end OracleCount.Halving
