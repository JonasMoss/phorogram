module
public import Penalised.FastRareRate
public import Penalised.FastResponseProfile
import Mathlib.Tactic

/-! Argmin stability for the doubled-score profile.
A linear barrier off any neighbourhood avoids assuming bounded offsets.
The comparison with a perturbed risk is conditional on a relative error bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open Filter Topology Real

def offsetStar (A b : ℝ) : ℝ := 2 * log (A / (2*b))

theorem offset_balance {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    A * exp (-offsetStar A b / 2) = 2*b := by
  rw [show -offsetStar A b / 2 = -log (A / (2*b)) by unfold offsetStar; ring,
    exp_neg, exp_log (by positivity)]
  field_simp

theorem offset_support {A b : ℝ} (ha : 0 < A) (u s : ℝ) :
    offsetRisk A b u + (b - A * exp (-u/2) / 2) * (s-u) ≤ offsetRisk A b s := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((u-s)/2))
    (show 0 ≤ A * exp (-u/2) by positivity)
  rw [mul_assoc A _ (exp _), ← exp_add, show -u/2+(u-s)/2 = -s/2 by ring] at h
  unfold offsetRisk
  linarith

/-- For fixed ε the excess is bounded below by a positive multiple
of one plus the distance whenever the distance is at least ε. -/
theorem offset_barrier {A b ε : ℝ} (ha : 0 < A) (hb : 0 < b) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, ε ≤ |s - offsetStar A b| →
      c * (1 + |s - offsetStar A b|) ≤
      offsetRisk A b s - offsetRisk A b (offsetStar A b) := by
  let t := offsetStar A b
  let d := fun u : ℝ => b - A * exp (-u/2) / 2
  have hz : d t = 0 := by unfold d t; rw [offset_balance ha hb]; ring
  have hm : StrictMono d := by
    intro x y hxy
    have h : A * exp (-y/2) < A * exp (-x/2) :=
      mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) ha
    unfold d
    linarith
  let u := t + ε/2
  let v := t - ε/2
  have hu : t < u := by unfold u; linarith
  have hv : v < t := by unfold v; linarith
  let r := min (d u) (-d v)
  have hr : 0 < r := lt_min (by linarith [hm hu]) (by linarith [hm hv])
  refine ⟨r * (ε/(2*(1+ε))), by positivity, ?_⟩
  intro s hs
  change ε ≤ |s-t| at hs
  have hbase : ε/(2*(1+ε)) * (1+|s-t|) ≤ |s-t| - ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hbase hr.le).trans ?_
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs ⊢
    rw [show s-t-ε/2 = s-u by unfold u; ring]
    have hsu : 0 ≤ s-u := by unfold u; linarith
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hsu).trans ?_
    have hu' : offsetRisk A b t < offsetRisk A b u := offset_min ha hb hu.ne'
    have hl : offsetRisk A b u + d u * (s-u) ≤ offsetRisk A b s := offset_support ha u s
    change _ ≤ _ - offsetRisk A b t
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs ⊢
    rw [show -(s-t)-ε/2 = v-s by unfold v; ring]
    have hsv : 0 ≤ v-s := by unfold v; linarith
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hsv).trans ?_
    have hv' : offsetRisk A b t < offsetRisk A b v := offset_min ha hb hv.ne
    have hl : offsetRisk A b v + d v * (s-v) ≤ offsetRisk A b s := offset_support ha v s
    change _ ≤ _ - offsetRisk A b t
    linarith

/-- An upper comparison against the minimum suffices to force convergence
even if the relative error grows with the distance to the optimum. -/
theorem offset_forced {A b : ℝ} {s : ℕ → ℝ} (ha : 0 < A) (hb : 0 < b)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
      offsetRisk A b (s n) - offsetRisk A b (offsetStar A b) <
        c * (1 + |s n - offsetStar A b|)) :
    Tendsto s atTop (𝓝 (offsetStar A b)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨c,hc,hbnd⟩ := offset_barrier ha hb he
  filter_upwards [h c hc] with n hn
  rw [Real.dist_eq]
  exact lt_of_not_ge fun hbad => (not_lt_of_ge (hbnd _ hbad)) hn

/-- Perturbed profile comparison. R is a scaled difference of risks against
the risk at the predicted price. The approximation is needed along the
sequence being tested and may have an error of order o(1 + distance). -/
theorem offset_limit {A b : ℝ} {s R : ℕ → ℝ} (ha : 0 < A) (hb : 0 < b)
    (herr : Tendsto (fun n => (offsetRisk A b (s n) -
      offsetRisk A b (offsetStar A b) - R n) /
      (1 + |s n - offsetStar A b|)) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 (offsetStar A b)) := by
  constructor
  · intro hr
    apply offset_forced ha hb
    intro c hc
    filter_upwards [herr.eventually (gt_mem_nhds (show 0 < c/2 by positivity)),
      hr.eventually (gt_mem_nhds (show 0 < c/2 by positivity))] with n he hn
    have ht := (div_lt_iff₀ (show 0 < 1 + |s n - offsetStar A b| by positivity)).mp he
    nlinarith [mul_nonneg hc.le (abs_nonneg (s n - offsetStar A b))]
  · intro hs
    have hd : Tendsto (fun n => 1 + |s n - offsetStar A b|) atTop (𝓝 1) := by
      simpa using (((hs.sub_const (offsetStar A b)).abs).const_add 1)
    have ht := herr.mul hd
    have he : Tendsto (fun n => offsetRisk A b (s n) -
        offsetRisk A b (offsetStar A b) - R n) atTop (𝓝 0) := by
      rw [zero_mul] at ht
      exact ht.congr fun n => div_mul_cancel₀ _ (by positivity)
    have hcont : Continuous (offsetRisk A b) := by unfold offsetRisk; fun_prop
    have hres := (((hcont.tendsto _).comp hs).sub_const
      (offsetRisk A b (offsetStar A b))).sub he
    simpa [Function.comp_def] using hres

/-- Exact characterisation of the o(1/L) near minimisers of the surrogate
for every positive scale sequence. No boundedness assumption on s. -/
theorem price_limit {A b : ℝ} {s L : ℕ → ℝ}
    (ha : 0 < A) (hb : 0 < b) (hL : ∀ᶠ n in atTop, 0 < L n) :
    Tendsto (fun n => L n * (
      priceRisk (L n) A b (L n + 11/3 * log (L n) + s n) -
      priceRisk (L n) A b (L n + 11/3 * log (L n) + 2 * log (A / (2*b)))))
      atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 (2 * log (A / (2*b)))) := by
  refine offset_limit (s := s) ha hb ?_
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [hL] with n hn
  rw [mul_sub, priceRisk_center hn, priceRisk_center hn]
  unfold offsetStar
  ring

/-- On any price window above L/4, unit increments at infinity control
the correction in the relative norm required by offset_limit. -/
theorem unit_correction {j : ℝ → ℝ} {L P s : ℕ → ℝ} (t : ℝ)
    (hj : Monotone j)
    (hinc : Tendsto (fun p => √p * (j (p+1) - j p)) atTop (𝓝 0))
    (hl : Tendsto L atTop atTop)
    (hw : ∀ᶠ n in atTop, L n / 4 ≤ P n + s n ∧ L n / 4 ≤ P n + t) :
    Tendsto (fun n => √(L n) * (j (P n + s n) - j (P n + t)) /
      (1 + |s n - t|)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M,hm⟩ := eventually_atTop.1
    (hinc.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  filter_upwards [hw, hl.eventually (eventually_ge_atTop (4*M))] with n hn hM
  let f := fun u => √(L n) * j (P n + u)
  have hf : Monotone f := fun _ _ hu => mul_le_mul_of_nonneg_left
    (hj (by linarith)) (sqrt_nonneg _)
  have hloc (x y : ℝ) (hx : L n/4 ≤ P n + x) (hxy : x ≤ y) :
      f y - f x ≤ (1+(y-x))*(ε/2) := by
    refine LongResponse.unit_control hf hxy (by positivity) ?_
    intro z hz
    have hM' : M ≤ P n + z := by linarith [hz.1]
    have hs : √(L n) ≤ 2 * √(P n + z) := by
      have h : L n ≤ 4 * (P n + z) := by linarith [hz.1]
      simpa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by norm_num]
        using Real.sqrt_le_sqrt h
    have hm' := hm (P n + z) hM'
    dsimp only [f]
    rw [← add_assoc, ← mul_sub]
    have hn' : 0 ≤ j (P n + z + 1) - j (P n + z) := sub_nonneg.mpr (hj (by linarith))
    linarith [mul_le_mul_of_nonneg_right hs hn']
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < 1 + |s n - t|),
    div_lt_iff₀ (by positivity), mul_sub]
  change |f (s n) - f t| < _
  rcases le_total (s n) t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hf h)), abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [hloc _ _ hn.1 h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf h)), abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [hloc _ _ hn.2 h]

/-- Risk profile corrected by the supporting slope, up to an additive constant. -/
def correctedCost (j : ℝ → ℝ) (A b T L P s : ℝ) : ℝ :=
  b*s + A * exp (-s/2) - T/2 * √L * j (P+s)

/-- The unit increment condition suffices for stability of the corrected
profile, on a price window containing the reference and candidate offsets. -/
theorem corrected_limit {j : ℝ → ℝ} {L P s : ℕ → ℝ} {A b : ℝ} (T : ℝ)
    (ha : 0 < A) (hb : 0 < b) (hj : Monotone j)
    (hinc : Tendsto (fun p => √p * (j (p+1) - j p)) atTop (𝓝 0))
    (hl : Tendsto L atTop atTop)
    (hw : ∀ᶠ n in atTop, L n / 4 ≤ P n + s n ∧ L n / 4 ≤ P n + offsetStar A b) :
    Tendsto (fun n => correctedCost j A b T (L n) (P n) (s n) -
      correctedCost j A b T (L n) (P n) (offsetStar A b)) atTop (𝓝 0) ↔
      Tendsto s atTop (𝓝 (offsetStar A b)) := by
  refine offset_limit ha hb ?_
  have h := (unit_correction _ hj hinc hl hw).const_mul (T/2)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold correctedCost offsetRisk
  ring

end OracleCount.Penalised.Extreme.Fast.CurveAudit
