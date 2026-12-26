module

public import RegularSecond.Aggregate.Selection

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {n : ℕ}

def regret (f : ℝ → ℝ) (s : (Fin n → ℝ) → ℕ) (X : Fin n → ℝ) :=
  lossAt f (s X) X - least f X

theorem measurable_regret (hf : UnitH1 f f') {s : (Fin n → ℝ) → ℕ}
    (hs : Measurable s) (hp : ∀ X, 0 < s X) : Measurable (regret f s) := by
  have h : Measurable (fun z : (Fin n → ℝ) × ℕ => lossAt f (max 1 z.2) z.1) := by
    apply measurable_from_prod_countable_left
    intro j
    exact measurable_loss (h := 1 / (max 1 j : ℕ)) (by positivity) hf.memLp n
  have h1 := h.comp (measurable_id.prodMk hs)
  have he (X) : max 1 (s X) = s X := max_eq_right (hp X)
  simp only [Function.comp_def, he, id_eq] at h1
  exact h1.sub (measurable_least hf n)

private theorem balance {x : ℝ} (hx : 1 ≤ x) {A B y z u : ℝ} (ha : 0 ≤ A)
    (hy : y ≤ A * x^(-(2/3) : ℝ)) (hz : y - z ≤ A * x^(-(3/4) : ℝ))
    (hu : u ≤ B * x^(-(3/4) : ℝ)) :
    (1 + 4*x^(-(1/24) : ℝ))*y + 4/x^(-(1/24) : ℝ)*u - z ≤
      (5*A + 4*B) * x^(-(17/24) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*x^(-(1/24):ℝ))
  have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4/x^(-(1/24):ℝ))
  have e : x^(-(1/24):ℝ) * x^(-(2/3):ℝ) = x^(-(17/24):ℝ) := by
    rw [← rpow_add hx0]; norm_num
  have e' : x^(-(3/4):ℝ) / x^(-(1/24):ℝ) = x^(-(17/24):ℝ) := by
    rw [← rpow_sub hx0]; norm_num
  have h3 := hz.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx
    (by norm_num : -(3/4:ℝ) ≤ -(17/24))) ha)
  rw [div_eq_mul_inv] at e' h2
  rw [div_eq_mul_inv (4:ℝ)]
  linarith only [h1,h2,h3,congrArg (fun t => A*t) e,congrArg (fun t => B*t) e']

/-- Expected regret against all positive integer counts, uniformly over
measurable tie breaks of the empirical criterion. -/
theorem expected_regret (hf : UnitDensity f f') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : (Fin n → ℝ) → ℕ,
      Measurable s → (∀ X, Wins X (s X)) →
      Integrable (regret f s) (sampleLaw f n) ∧
      (∫ X, regret f s X ∂sampleLaw f n) ≤ C * (n:ℝ)^(-(17/24):ℝ) := by
  obtain ⟨Y, ⟨_, B, hb, hy⟩, hor⟩ := oracle_bound hf
  obtain ⟨A, ha, hk⟩ := benchmark hf
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨5*A + 4*B, by positivity, ?_⟩
  filter_upwards [hy,hor,hk,menu_pos,eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hy ho hk hp hn ht s hs hw
  obtain ⟨k, hkm, hk0, hk1, hk2⟩ := hk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let t := (n:ℝ)^(-(1/24):ℝ)
  have ht0 : 0 < t := by unfold t; positivity
  let U := fun X => (1+4*t)*lossAt f k X + 4/t*Y ⟨n,X⟩ - least f X
  have hI := integrable_lossAt hf.toUnitH1 hk0 hn
  have hL := integrable_least hf.toUnitH1 hn
  have hU : Integrable U (sampleLaw f n) :=
    ((hI.const_mul _).add (hy.1.const_mul _)).sub hL
  have hpos (X) := hp _ (hw X).1
  have hle : ∀ᵐ X ∂sampleLaw f n, regret f s X ≤ U X := by
    filter_upwards [hf.toUnitH1.ae_mem n] with X hx
    exact sub_le_sub (ho X hx _ (hw X) k hkm t ht0 ht.le) le_rfl
  have hR : Integrable (regret f s) (sampleLaw f n) := by
    refine hU.mono' (measurable_regret hf.toUnitH1 hs hpos).aestronglyMeasurable ?_
    filter_upwards [hle] with X hX
    rw [Real.norm_of_nonneg (show 0 ≤ regret f s X from sub_nonneg.mpr (least_le f (hpos X) X))]
    exact hX
  refine ⟨hR, (integral_mono_ae hR hU hle).trans ?_⟩
  unfold U
  erw [integral_sub ((hI.const_mul _).add (hy.1.const_mul _)) hL,
    integral_add (hI.const_mul _) (hy.1.const_mul _), integral_const_mul, integral_const_mul]
  exact balance hn1 ha hk1 hk2 hy.2

open Classical in
/-- Smallest count attaining the menu minimum. The fallback is irrelevant
once the menu is nonempty. -/
def pick (X : Fin n → ℝ) : ℕ :=
  if h : ∃ m, Wins X m then Nat.find h else 1

theorem pick_spec (hf : UnitDensity f f') :
    ∀ᶠ n : ℕ in atTop, Measurable (pick (n := n)) ∧
      ∀ X : Fin n → ℝ, Wins X (pick X) ∧ ∀ m, Wins X m → pick X ≤ m := by
  classical
  filter_upwards [measurable_winner hf] with n hn
  obtain ⟨s, hs, hw⟩ := hn
  have eq : pick (n := n) = s := by
    funext X
    have h : ∃ m, Wins X m := ⟨_, (hw X).1⟩
    rw [pick, dite_eq_left h]
    exact le_antisymm (Nat.find_min' h (hw X).1) ((hw X).2 _ (Nat.find_spec h))
  rw [eq]
  exact ⟨hs, hw⟩

/-- The expected loss above sample hindsight for the actual bounded rule. -/
theorem empirical_regret (hf : UnitDensity f f') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (regret f pick) (sampleLaw f n) ∧
      (∫ X, regret f pick X ∂sampleLaw f n) ≤ C * (n:ℝ)^(-(17/24):ℝ) := by
  obtain ⟨C, hc, h⟩ := expected_regret hf
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, pick_spec hf] with n h1 h2
  exact h1 _ h2.1 fun X => (h2.2 X).1

theorem first_order_regret (hf : UnitDensity f f') :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, regret f pick X ∂sampleLaw f n)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := empirical_regret hf
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun n : ℕ => C * (n:ℝ)^(-(1/24):ℝ)) atTop (𝓝 0)
    from by simpa using ht.const_mul C)
  · filter_upwards [pick_spec hf, menu_pos] with n hs hp
    exact mul_nonneg (by positivity) (integral_nonneg fun X =>
      sub_nonneg.mpr (least_le f (hp _ (hs.2 X).1.1) X))
  · filter_upwards [hc, eventually_gt_atTop 0] with n h hn
    refine (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq ?_
    rw [mul_left_comm, ← rpow_add (by positivity : (0:ℝ) < n)]
    norm_num

end OracleCount.RegularSecond.Aggregate
