module
public import Penalised.FastResponseProfile
import Mathlib.Tactic

/-! The finite experiment from response-interlace.md. The boundary
and active-tuple estimates are hypotheses. Prices are real and both
experiments use the same integer horizon. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse

open Filter Topology Real

def commonHorizon (p : ℝ) : ℝ := (⌈p * log p⌉₊ : ℝ)

theorem commonHorizon_bounds {p : ℝ} (hp : 2 ≤ p) :
    p * log p ≤ commonHorizon p ∧ commonHorizon p ≤ 2 * p^2 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have hp' : 0 < p := by linarith
  have hl := log_pos (show 1 < p by linarith)
  refine (Nat.ceil_lt_add_one (show 0 ≤ p * log p by positivity)).le.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (log_le_self hp'.le) hp'.le]

theorem commonHorizon_ratio :
    Tendsto (fun p => commonHorizon p / (p * log p)) atTop (𝓝 1) := by
  have htop : Tendsto (fun p => p * log p) atTop atTop :=
    tendsto_atTop_mono' _ (f₁ := id) (by
      filter_upwards [eventually_ge_atTop (0:ℝ), tendsto_log_atTop.eventually
        (eventually_ge_atTop 1)] with p hp hl
      simpa using mul_le_mul_of_nonneg_left hl hp) tendsto_id
  have hu := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop htop)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [htop.eventually (eventually_gt_atTop 0)] with p hp
    exact (le_div_iff₀ hp).mpr (by simpa [commonHorizon] using (Nat.le_ceil (p*log p)))
  · filter_upwards [htop.eventually (eventually_gt_atTop 0)] with p hp
    unfold commonHorizon
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    exact (Nat.ceil_lt_add_one hp.le).le

def invRoot (p : ℝ) := 1 / √p

theorem invRoot_step {p : ℝ} (hp : 0 < p) :
    p * |invRoot p - invRoot (p+1)| ≤ 1 / √p := by
  have h₀ : 0 < √p := by positivity
  have h₁ : 0 < √(p+1) := by positivity
  have hm := sqrt_le_sqrt (show p ≤ p+1 by linarith)
  have hd : (√(p+1)-√p)*(√(p+1)+√p) = 1 := by
    nlinarith [sq_sqrt hp.le, sq_sqrt (show 0 ≤ p+1 by linarith)]
  unfold invRoot
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le h₀ hm))]
  field_simp
  have hb : √p*(√(p+1)-√p) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (show √p ≤ √(p+1)+√p by linarith)
      (sub_nonneg.mpr hm)).trans (by linarith)
  have he := mul_le_mul_of_nonneg_left hb h₀.le
  nlinarith [congrArg (fun x : ℝ => x * (√(p+1)-√p)) (sq_sqrt hp.le)]

/-- C m p denotes the expected count at noise amplitude p⁻¹ᐟ².
N and j are the active count density and pressure slope at that amplitude. -/
structure CountInputs (C : ℝ → ℝ → ℝ) (N F j : ℝ → ℝ) (K c : ℝ) : Prop where
  hK : 0 ≤ K
  hc : 0 < c
  boundary : ∀ᶠ p in atTop, ∀ m ≥ p, |C m p / m - N p| ≤ K/m + K*m*exp (-c*p)
  active : ∀ᶠ p in atTop, ∃ B Q : ℝ,
    F (invRoot p) = B + N p + invRoot p*j p + (invRoot p)^2*Q ∧
    |2*B-N p+invRoot p*j p/2+2*(invRoot p)^2*Q| ≤ K*exp (-c*p)
  slope : ∀ᶠ p in atTop, |j p| ≤ K
  lip : ∀ᶠ p in atTop, |F (invRoot p)-F (invRoot (p+1))| ≤ K*|invRoot p-invRoot (p+1)|

variable {C : ℝ → ℝ → ℝ} {N F j : ℝ → ℝ} {K c : ℝ}

theorem CountInputs.center (h : CountInputs C N F j K c) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    Tendsto (fun p => p * (C (commonHorizon p) (p+a) / commonHorizon p -
       (2/3*F (invRoot (p+a)) - invRoot (p+a)*j (p+a)/2))) atTop (𝓝 0) := by
  have hk := h.hK
  have hc := h.hc
  have hq := tendsto_atTop_add_const_right atTop a (tendsto_id (α := ℝ))
  have ht : Tendsto (fun p : ℝ => p^3 * exp (-c*p)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) c hc
  have hu := ((tendsto_const_nhds (x := K)).div_atTop tendsto_log_atTop).add
    (ht.const_mul (3*K))
  rw [mul_zero, zero_add] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [hq.eventually h.boundary, hq.eventually h.active,
    eventually_ge_atTop (2:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with p hb hact hp hl
  simp only [id_eq] at hb hact
  obtain ⟨B,Q,he,hd⟩ := hact
  change F (invRoot (p+a)) = _ at he
  have hr := count_residual he
  have hd' : |N (p+a) - (2/3*F (invRoot (p+a)) - invRoot (p+a)*j (p+a)/2)| ≤
      K*exp (-c*(p+a)) := by
    rw [hr, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hd
  have H := commonHorizon_bounds hp
  have hm : p+a ≤ commonHorizon p := by
    rcases ha with rfl|rfl <;> nlinarith [H.1]
  have hp' : 0 < p := by linarith
  have hlog : 0 < log p := by linarith
  have hz : 0 < commonHorizon p := lt_of_lt_of_le (by positivity) H.1
  have ha' : 0 ≤ a := by rcases ha with rfl|rfl <;> norm_num
  have hex : exp (-c*(p+a)) ≤ exp (-c*p) := exp_le_exp.mpr (by nlinarith)
  rw [Function.comp_apply, abs_mul, abs_of_pos hp']
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ (N (p+a)) _).trans
    (add_le_add (hb _ hm) hd')) hp'.le).trans ?_
  rw [add_assoc, mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    exact (div_le_div_iff₀ hz hlog).mpr (by nlinarith [mul_le_mul_of_nonneg_left H.1 hk])
  · calc
      _ ≤ p * (K*(2*p^2)*exp (-c*p) + K*exp (-c*p)) := by gcongr; exact H.2
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ p^3 - p by
                         nlinarith [mul_nonneg (show 0 ≤ p^2 - 1 by nlinarith) hp'.le])
                         (show 0 ≤ K*exp (-c*p) by positivity)]

theorem CountInputs.expansion (h : CountInputs C N F j K c) :
    Tendsto (fun p => p / commonHorizon p * (C (commonHorizon p) p - C (commonHorizon p) (p+1))
      - √p * (j (p+1) - j p) / 2) atTop (𝓝 0) := by
  have hz := h.center (a := 0) (Or.inl rfl)
  simp only [add_zero] at hz
  have hd := h.center (a := 1) (Or.inr rfl)
  have hr : Tendsto (fun p => p * (2/3 * (F (invRoot p) - F (invRoot (p+1))) -
      (invRoot p - invRoot (p+1))*j (p+1)/2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      ((tendsto_const_nhds (x := 2*K)).div_atTop tendsto_sqrt_atTop)
    filter_upwards [h.lip, (tendsto_atTop_add_const_right atTop 1
      (tendsto_id (α := ℝ))).eventually h.slope, eventually_gt_atTop (0:ℝ)]
      with p hl hj hp
    simp only [id_eq] at hj
    rw [Function.comp_apply, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2/3), abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hm := mul_le_mul_of_nonneg_left (invRoot_step hp) h.hK
    rw [← mul_div_assoc, mul_one] at hm
    have hm' := mul_le_mul_of_nonneg_left hl hp.le
    have hm'' := mul_le_mul_of_nonneg_left hj
      (mul_nonneg hp.le (abs_nonneg (invRoot p-invRoot (p+1))))
    rw [mul_div_assoc 2 K (√p)]
    linarith [show 0 ≤ K / √p from div_nonneg h.hK (sqrt_nonneg _)]
  have ht := (hz.sub hd).add hr
  rw [sub_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  have he : √p = p * invRoot p := by
    unfold invRoot
    rw [← mul_div_assoc, mul_one, eq_div_iff (by positivity), ← sq, sq_sqrt hp.le]
  rw [he]
  ring

/-- The o(log p) criterion with both counts on exactly ⌈p log p⌉ units
of horizon length. No differentiability of the finite values is required. -/
theorem CountInputs.criterion (h : CountInputs C N F j K c) :
    Tendsto (fun p => (C (commonHorizon p) p - C (commonHorizon p) (p+1)) / log p)
      atTop (𝓝 0) ↔
    Tendsto (fun p => √p * (j (p+1) - j p)) atTop (𝓝 0) := by
  constructor
  · intro ht
    have hl := ((ht.div commonHorizon_ratio one_ne_zero).sub h.expansion).const_mul 2
    rw [zero_div, sub_zero, mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp
    have hp' : 0 < p := by linarith
    have hlog := log_pos hp
    have hm : 0 < commonHorizon p := lt_of_lt_of_le
      (show 0 < p*log p by positivity) (Nat.le_ceil _)
    simp only [Pi.div_apply]
    field_simp
    ring
  · intro ht
    have hl := (h.expansion.add (ht.div_const 2)).mul commonHorizon_ratio
    rw [zero_div, add_zero, zero_mul] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp
    have hp' : 0 < p := by linarith
    have hlog := log_pos hp
    have hm : 0 < commonHorizon p := lt_of_lt_of_le
      (show 0 < p*log p by positivity) (Nat.le_ceil _)
    rw [sub_add_cancel]
    field_simp

end OracleCount.Penalised.Extreme.Fast.LongResponse
