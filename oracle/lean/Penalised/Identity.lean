module

public import Penalised.Local
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Pathwise identities in the local experiment. With Y(x) = W(x) + θx²/2,
the fit on [a,b] is the increment of Y divided by b-a. Its integrated squared
error against x ↦ θx is exactly the derivative of the additive tilted cost. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def observation (W : Path) (θ : ℝ) (x : ℝ) := W x + θ*x^2/2

def fitted (W : Path) (θ : ℝ) (e : Bin) :=
  (observation W θ e.2 - observation W θ e.1) / (e.2-e.1)

def integratedLoss (W : Path) (θ : ℝ) (e : Bin) :=
  ∫ x in e.1..e.2, (fitted W θ e - θ*x)^2

def score (W : Path) (θ p : ℝ) (e : Bin) :=
  (observation W θ e.2 - observation W θ e.1)^2 / (e.2-e.1) - p

def baseline (W : Path) (θ a b : ℝ) :=
  θ^2 * (b^3-a^3) / 3 + 2*θ * (b*W b - a*W a - ∫ x in a..b, W x)

def surrogate (W : Path) (θ p q : ℝ) (e : Bin) :=
  bias θ e / (1-q) - (1-q) * noise W e + 2 * cross W θ e + p

theorem total_tilt (W : Path) (θ p q : ℝ) (l : List Bin) :
    total (cost W θ p q) l = total (cost W θ p 0) l + q * total (risk W θ) l := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    change cost _ _ _ _ _ + total _ _ = cost _ _ _ _ _ + total _ _ + q * (risk _ _ _ + total _ _)
    rw [ih]
    unfold cost risk
    ring

private theorem loss_on_bin (a b k θ : ℝ) :
    (∫ x in a..b, (k - θ*x)^2) =
    k^2*(b-a) - k*θ*(b^2-a^2) + θ^2*(b^3-a^3)/3 := by
  let F := fun x : ℝ => k^2*x - k*θ*x^2 + θ^2*x^3/3
  have hd (x : ℝ) : HasDerivAt F ((k - θ*x)^2) x := by
    have hx := hasDerivAt_id' x
    convert ((hx.const_mul (k^2)).sub ((hx.pow 2).const_mul (k*θ))).add
      (((hx.pow 3).const_mul (θ^2)).div_const 3) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  ring

theorem bin_integratedLoss (W : Path) (θ : ℝ) {a b : ℝ} (hab : a < b) :
    integratedLoss W θ (a,b) = risk W θ (a,b) := by
  have hn := sub_ne_zero.mpr hab.ne'
  simp only [integratedLoss, fitted, observation, loss_on_bin, risk, bias, noise]
  field_simp
  ring

theorem Tiles.integratedLoss_eq {a b : ℝ} {l : List Bin} (h : Tiles a b l) (W : Path) (θ : ℝ) :
    total (integratedLoss W θ) l = total (risk W θ) l := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [bin_integratedLoss W θ (by linarith), ih]

theorem bin_cost_score (W : Path) (θ p : ℝ) {a b : ℝ} (hab : a < b) :
    cost W θ p 0 (a,b) + score W θ p (a,b) = baseline W θ a b := by
  have hn := sub_ne_zero.mpr hab.ne'
  simp only [cost, score, observation, bias, noise, cross, baseline]
  field_simp
  ring

theorem baseline_add (W : Path) (θ a b c : ℝ) :
    baseline W θ a b + baseline W θ b c = baseline W θ a c := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (W.continuous.intervalIntegrable a b) (W.continuous.intervalIntegrable b c)
  unfold baseline
  rw [← h]
  ring

/-- Hence minimising the cost is equivalent to maximising the penalised score. -/
theorem Tiles.cost_score {a b : ℝ} {l : List Bin} (h : Tiles a b l) (W : Path) (θ p : ℝ) :
    total (cost W θ p 0) l + total (score W θ p) l = baseline W θ a b := by
  induction h with
  | nil => simp [total, baseline]
  | @cons a b c l hab _ ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_add_add_comm, ih, bin_cost_score W θ p (by linarith), baseline_add]

/-- The surrogate changes the tilted objective only to second order in q. -/
theorem total_surrogate (W : Path) (θ p : ℝ) {q : ℝ} (hq : q ≠ 1) (l : List Bin) :
    total (surrogate W θ p q) l = total (cost W θ p q) l + q^2 * total (bias θ) l / (1-q) := by
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold surrogate cost
    field_simp
    ring

theorem total_surrogate_scale (W : Path) (θ p : ℝ) {q : ℝ} (hq : q ≠ 1) (l : List Bin) :
    total (surrogate W θ p q) l = (1-q) * total (cost W (θ/(1-q)) (p/(1-q)) 0) l := by
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    unfold surrogate cost bias cross
    field_simp
    ring

theorem Tiles.surrogate_score {a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (W : Path) (θ p : ℝ) {q : ℝ} (hq : q ≠ 1) :
    total (surrogate W θ p q) l =
      (1-q) * (baseline W (θ/(1-q)) a b - total (score W (θ/(1-q)) (p/(1-q))) l) := by
  rw [total_surrogate_scale W θ p hq, ← h.cost_score W (θ/(1-q)) (p/(1-q)), add_sub_cancel_right]

theorem Tiles.surrogate_le_iff {a b : ℝ} {l l' : List Bin} (h : Tiles a b l) (h' : Tiles a b l')
    (W : Path) (θ p : ℝ) {q : ℝ} (hq : q < 1) :
    total (surrogate W θ p q) l ≤ total (surrogate W θ p q) l' ↔
      total (score W (θ/(1-q)) (p/(1-q))) l' ≤ total (score W (θ/(1-q)) (p/(1-q))) l := by
  rw [h.surrogate_score W θ p hq.ne, h'.surrogate_score W θ p hq.ne,
    mul_le_mul_iff_right₀ (sub_pos.mpr hq), sub_le_sub_iff_left]


theorem continuous_bin_cost (θ p q : ℝ) (e : Bin) :
    Continuous (fun W : Path => cost W θ p q e) := by
  have hi : Continuous (fun W : Path => ∫ x in e.1..e.2, W x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (W : Path) x => W x) (by exact continuous_eval) _ _
  unfold cost cross noise
  fun_prop

theorem Tiles.continuous_cost {a b : ℝ} {l : List Bin} (h : Tiles a b l) (θ p q : ℝ) :
    Continuous (fun W : Path => total (cost W θ p q) l) := by
  induction h with
  | nil => simpa [total] using (continuous_const (X := Path) (y := (0:ℝ)))
  | cons hab _ ih => exact (continuous_bin_cost θ p q _).add ih

theorem total_surrogate_hasDerivAt (W : Path) (θ p : ℝ) (l : List Bin) :
    HasDerivAt (fun q => total (surrogate W θ p q) l) (total (risk W θ) l) 0 := by
  let g := fun q : ℝ => total (cost W θ p 0) l + q * total (risk W θ) l +
    q^2 * total (bias θ) l / (1-q)
  have hid := hasDerivAt_id' (0:ℝ)
  have hg : HasDerivAt g (total (risk W θ) l) 0 := by
    convert ((hid.mul_const (total (risk W θ) l)).const_add (total (cost W θ p 0) l)).add
      (((hid.pow 2).mul_const (total (bias θ) l)).div (hid.const_sub 1) (by norm_num)) using 1
    norm_num
  apply hg.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with q hq
  rw [total_surrogate W θ p (ne_of_lt hq), total_tilt]

/-- Recentring by an affine path changes the score by a common constant. -/
theorem Tiles.affine_score {a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (W : Path) (θ p m d : ℝ) :
    total (score ⟨fun x => W x + m*x + d, by fun_prop⟩ θ p) l =
      total (score W θ p) l +
      (2*m*(observation W θ b - observation W θ a) + m^2*(b-a)) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have hn : b-a ≠ 0 := by linarith
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [score, observation, ContinuousMap.coe_mk]
    field_simp
    ring

end OracleCount.Penalised.Local
