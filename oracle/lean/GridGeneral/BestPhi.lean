module

public import GridGeneral.GridConstant

/-! # The cost per unit length with r knots per unit

`phi r` is the grid constant for slope 1 and density 1 on a mesh of width 1/r.

* `phi_finer`, `phi_wider`: φ(r') ≤ (r'/r) φ(r) for r' ≥ r, and φ(r') ≤ (r/r')² φ(r) for r' ≤ r.
* `phi_le_two`: φ(r') ≤ 2 φ(r) for r' ≥ r. It is not known whether φ is monotone.
* `phi_cont`: φ is continuous on (0,∞).
* `phi_ge`, `phi_le`: 1/(12 r²) ≤ φ(r) ≤ r + 1/(12 r²).
* `sharpC_le_phi`, `phi_near`: the infimum of φ is `sharpC`.
* `gridC_phi`: the grid constant for slope a and density b in terms of φ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

/-- Least cost per unit length with r knots per unit. -/
def phi (r : ℝ) : ℝ := gridC 1 1 (1/r)

theorem phi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phi r :=
  gridC_nonneg 1 zero_le_one (by positivity)

/-- Scaling: cells wider by a factor at most q. -/
theorem gridC_widen {d d' q : ℝ} (hd : 0 < d) (hd' : 0 < d') (hq : 1 ≤ q) (h : d' ≤ q * d) :
    d' * gridC 1 1 d' ≤ q^3 * (d * gridC 1 1 d) := by
  have h1 := (gridC_tendsto 1 zero_le_one hd').const_mul d'
  have h2 := ((gridC_tendsto 1 zero_le_one hd).const_mul d).const_mul (q^3)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e (x : ℝ) (hx : 0 < x) :
      x * (modelRisk 1 1 x m / (m*x)) = modelRisk 1 1 x m / m := by field_simp
  rw [e d' hd', e d hd, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (modelRisk_widen hd'.le hq h m) hm'.le

theorem phi_finer {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : phi r' ≤ r'/r * phi r := by
  have hr' := hr.trans_le h
  have h1 := gridC_widen (one_div_pos.2 hr) (one_div_pos.2 hr') le_rfl
    (by rw [one_mul]; exact one_div_le_one_div_of_le hr h)
  have h2 := mul_le_mul_of_nonneg_left h1 hr'.le
  unfold phi
  calc _ = r' * (1/r' * gridC 1 1 (1/r')) := by field_simp
    _ ≤ _ := h2
    _ = _ := by ring

theorem phi_wider {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) : phi r' ≤ (r/r')^2 * phi r := by
  have hr := hr'.trans_le h
  have h1 := gridC_widen (one_div_pos.2 hr) (one_div_pos.2 hr') ((one_le_div hr').2 h)
    (by field_simp; exact le_rfl)
  have h2 := mul_le_mul_of_nonneg_left h1 hr'.le
  unfold phi
  calc _ = r' * (1/r' * gridC 1 1 (1/r')) := by field_simp
    _ ≤ _ := h2
    _ = _ := by field_simp

/-- Dividing every cell into k cells does not raise the cost. -/
theorem phi_refine {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) : phi (k*r) ≤ phi r := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd := one_div_pos.2 (mul_pos hk' hr)
  refine ge_of_tendsto (gridC_tendsto 1 zero_le_one (one_div_pos.2 hr)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : (k:ℝ) * (1/(k*r)) = 1/r := by field_simp
  have h1 := modelRisk_refine hd.le hk m
  rw [e] at h1
  refine (gridC_le 1 zero_le_one hd.le (Nat.mul_pos hk hm)).trans ?_
  have e2 : ((k*m:ℕ):ℝ) * (1/(k*r)) = m * (1/r) := by push_cast; field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem phi_le_two {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : phi r' ≤ 2 * phi r := by
  have h1 : 1 ≤ r'/r := (one_le_div hr).2 h
  have hk : 0 < ⌊r'/r⌋₊ := Nat.floor_pos.2 h1
  have hk1 : (1:ℝ) ≤ ⌊r'/r⌋₊ := by exact_mod_cast hk
  have h2 : (⌊r'/r⌋₊:ℝ) * r ≤ r' := (le_div_iff₀ hr).1 (Nat.floor_le (by positivity))
  have h3 : r' < ((⌊r'/r⌋₊:ℝ) + 1) * r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one _)
  have h0 : 0 < (⌊r'/r⌋₊:ℝ) * r := by positivity
  refine (phi_finer h0 h2).trans (mul_le_mul ?_ (phi_refine hr hk) (phi_nonneg h0) two_pos.le)
  rw [div_le_iff₀ h0]; nlinarith

/-- Both scaling bounds in one. -/
theorem phi_ratio {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    phi r' ≤ (max (r/r') (r'/r))^2 * phi r := by
  have h0 := phi_nonneg hr
  rcases le_total r r' with h | h
  · refine (phi_finer hr h).trans (mul_le_mul_of_nonneg_right ?_ h0)
    have h1 : 1 ≤ r'/r := (one_le_div hr).2 h
    have h2 : r'/r ≤ max (r/r') (r'/r) := le_max_right _ _
    nlinarith
  · refine (phi_wider hr' h).trans (mul_le_mul_of_nonneg_right ?_ h0)
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2

/-- **φ is continuous.** -/
theorem phi_cont : ContinuousOn phi (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun r hr => ?_
  have hr : 0 < r := hr
  have hq : Tendsto (fun s : ℝ => (max (r/s) (s/r))^2) (𝓝 r) (𝓝 1) := by
    have h1 : ContinuousAt (fun s : ℝ => (max (r/s) (s/r))^2) r :=
      ((continuousAt_const.div continuousAt_id hr.ne').max
        (continuousAt_id.div_const r)).pow 2
    have h2 : (max (r/r) (r/r))^2 = 1 := by rw [max_self, div_self hr.ne', one_pow]
    simpa only [ContinuousAt, h2] using h1
  have hlo : Tendsto (fun s : ℝ => phi r / (max (r/s) (s/r))^2) (𝓝 r) (𝓝 (phi r)) := by
    have h1 := (tendsto_const_nhds (x := phi r)).div hq one_ne_zero
    rw [div_one] at h1
    exact h1
  have hhi : Tendsto (fun s : ℝ => (max (r/s) (s/r))^2 * phi r) (𝓝 r) (𝓝 (phi r)) := by
    simpa only [one_mul] using hq.mul_const (phi r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [Ioi_mem_nhds hr] with s hs
  · have hs : 0 < s := hs
    have h1 : 0 < max (r/s) (s/r) := lt_max_of_lt_left (by positivity)
    rw [div_le_iff₀' (by positivity), max_comm]
    exact phi_ratio hs hr
  · exact phi_ratio hr hs

/-! ### Bounds -/

/-- Every cell costs at least δ³/12. -/
theorem opt_ge_cells {δ : ℝ} (hδ : 0 ≤ δ) (g : ℕ → ℝ) (m : ℕ) :
    m * (δ^3/12) ≤ opt (modelCost 1 1 δ g) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    obtain ⟨i, hi, he⟩ := opt_eq (modelCost 1 1 δ g) hm
    have h1 : (1:ℝ) ≤ (m:ℝ) - i := by
      have : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
      linarith
    have h2 : (m:ℝ) - i ≤ ((m:ℝ) - i)^3 := le_self_pow₀ h1 (by norm_num)
    have h3 : 0 ≤ δ^3/12 := by positivity
    have h4 : ((m:ℝ) - i) * (δ^3/12) ≤ modelCost 1 1 δ g i m := by
      have h5 : 0 ≤ 1 * (∑ l ∈ Finset.Ico i m, g l)^2 / ((m:ℝ) - i) := by positivity
      have h6 := mul_le_mul_of_nonneg_right h2 h3
      unfold modelCost
      rw [mul_pow]; linarith
    rw [he]; linarith [ih i hi]

theorem phi_ge {r : ℝ} (hr : 0 < r) : 1/(12*r^2) ≤ phi r := by
  have hd := one_div_pos.2 hr
  refine ge_of_tendsto (gridC_tendsto 1 zero_le_one hd) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (m:ℝ) * ((1/r)^3/12) ≤ modelRisk 1 1 (1/r) m := by
    have h2 := integral_mono (μ := gaussLaw) (integrable_const ((m:ℝ) * ((1/r)^3/12)))
      (modelOpt_integrable 1 1 (1/r) m) fun g => opt_ge_cells hd.le g m
    rwa [integral_const, probReal_univ, one_smul] at h2
  rw [le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ h1
  field_simp

theorem phi_le {r : ℝ} (hr : 0 < r) : phi r ≤ r + 1/(12*r^2) := by
  have hd := one_div_pos.2 hr
  refine (gridC_le 1 zero_le_one hd.le one_pos).trans
    ((unit_cost_le 1 zero_le_one hd one_pos).trans_eq ?_)
  field_simp; ring

theorem sharpC_le_phi {r : ℝ} (hr : 0 < r) : sharpC ≤ phi r := by
  have hd := one_div_pos.2 hr
  refine ge_of_tendsto (gridC_tendsto 1 zero_le_one hd) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  exact sharpC_mul_le hd hm

theorem phi_near {ε : ℝ} (hε : 0 < ε) : ∃ r, 0 < r ∧ phi r ≤ sharpC + ε := by
  obtain ⟨m, δ, hm, hδ, h⟩ := SharpRisk.exists_near hε
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨1/δ, one_div_pos.2 hδ, ?_⟩
  rw [phi, one_div_one_div]
  refine (gridC_le 1 zero_le_one hδ.le hm).trans ?_
  rwa [div_le_iff₀ (by positivity)]

/-! ### Slope a and density b -/

/-- The unit (a²/b)^(1/3) of knots per length. It is 0 if a = 0 or b = 0. -/
def unitOf (a b : ℝ) : ℝ := (a^2/b)^(1/3:ℝ)

theorem unitOf_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < unitOf a b := by
  unfold unitOf; positivity

theorem unitOf_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : unitOf a b * b = (a*b)^(2/3:ℝ) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_scale ha hb
  have h3 : unitOf a b = t := by
    rw [unitOf, ← h1, mul_div_cancel_left₀ _ hb.ne', ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  rw [h3, mul_comm, h2]

theorem gridC_phi {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    gridC a b (1/(unitOf a b * r)) = unitOf a b * (b * phi r) := by
  have hu := unitOf_pos ha hb
  rw [gridC_scale ha hb (by positivity), ← unitOf_mul ha hb, phi, mul_assoc]
  congr 3
  change 1/(unitOf a b * r) * unitOf a b = 1/r
  field_simp

end OracleCount.GridGeneral
