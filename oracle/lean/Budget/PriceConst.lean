module

public import Budget.PriceOpt
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic

/-! # The constant with a price

`priceP` is concave, nondecreasing and continuous on [0,∞), and `priceP 0` is `sharpC`. For large
prices it is about (6s)^(2/3)/4, the cost without noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

/-- With price 0 the constant is the one of the oracle. -/
theorem priceP_zero : priceP 0 = SharpRisk.sharpC := by
  simp only [priceP, SharpRisk.sharpC, priceRisk_free]

variable {s : ℝ}

theorem priceRatio_nonneg (hs : 0 ≤ s) (p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2}) :
    0 ≤ priceRisk s 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2) :=
  div_nonneg (priceRisk_nonneg hs 1 zero_le_one p.2.2.le _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

theorem priceP_nonneg (hs : 0 ≤ s) : 0 ≤ priceP s := Real.iInf_nonneg (priceRatio_nonneg hs)

theorem priceP_bdd (hs : 0 ≤ s) : BddBelow (range fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2} =>
    priceRisk s 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)) :=
  ⟨0, forall_mem_range.2 (priceRatio_nonneg hs)⟩

instance : Nonempty {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2} := ⟨⟨(1, 1), one_pos, one_pos⟩⟩

/-- The infimum is a lower bound. -/
theorem priceP_mul_le (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    priceP s * (m*δ) ≤ priceRisk s 1 1 δ m := by
  have hp : (0:ℝ) < m * δ := by positivity
  rw [← le_div_iff₀ hp]
  exact ciInf_le (priceP_bdd hs) ⟨(m, δ), hm, hδ⟩

/-- Some grid comes close to the infimum. -/
theorem priceP_exists (s : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (δ : ℝ), 0 < m ∧ 0 < δ ∧
    priceRisk s 1 1 δ m ≤ (priceP s + ε) * (m*δ) := by
  obtain ⟨⟨⟨m, δ⟩, hm, hδ⟩, h⟩ := exists_lt_of_ciInf_lt (show priceP s < priceP s + ε by linarith)
  have hm' : 0 < m := hm
  have hδ' : 0 < δ := hδ
  exact ⟨m, δ, hm, hδ, ((div_lt_iff₀ (by positivity)).1 h).le⟩

/-! ### Concavity, monotonicity, continuity -/

theorem priceP_mono : MonotoneOn priceP (Ici 0) := by
  intro x hx y _ h
  refine le_ciInf fun p => (ciInf_le (priceP_bdd hx) p).trans ?_
  exact div_le_div_of_nonneg_right (priceRisk_mono h _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

theorem priceP_concave : ConcaveOn ℝ (Ici 0) priceP := by
  refine ⟨convex_Ici 0, fun x hx y hy p q hp hq h => le_ciInf fun r => ?_⟩
  have hr : 0 ≤ (r.1.1:ℝ) * r.1.2 := mul_nonneg (Nat.cast_nonneg _) r.2.2.le
  have h1 := mul_le_mul_of_nonneg_left (ciInf_le (priceP_bdd hx) r) hp
  have h2 := mul_le_mul_of_nonneg_left (ciInf_le (priceP_bdd hy) r) hq
  have h3 := div_le_div_of_nonneg_right
    (priceRisk_concave (x := x) (y := y) hp hq h 1 1 r.1.2 r.1.1) hr
  simp only [smul_eq_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc] at h3
  exact (add_le_add h1 h2).trans h3

/-- At 0 the function has no jump. -/
theorem priceP_near_zero {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ s, 0 ≤ s → s ≤ η →
    priceP s ≤ priceP 0 + ε := by
  obtain ⟨m, δ, hm, hδ, h⟩ := priceP_exists 0 (half_pos hε)
  refine ⟨ε/2*δ, by positivity, fun s hs hsη => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < m * δ := by positivity
  have h1 := (priceP_mul_le hs hδ hm).trans (priceRisk_le_add hs 1 1 δ m)
  rw [priceRisk_free] at h
  have h2 := mul_le_mul_of_nonneg_left hsη hm'.le
  refine le_of_mul_le_mul_right ?_ hp
  linarith

theorem priceP_cont : ContinuousOn priceP (Ici 0) := by
  intro x hx
  rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with rfl | h
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, h1⟩ := priceP_near_zero (half_pos hε)
    refine ⟨η, hη, fun {y} hy hd => ?_⟩
    have hy : (0:ℝ) ≤ y := hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy] at hd
    have h2 := h1 y hy hd.le
    have h3 := priceP_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : ContinuousOn priceP (Ioi 0) :=
      (priceP_concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
    exact (h1.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-- P(max s 0) is a measurable function on the line. -/
theorem priceP_measurable {E : Type*} [MeasurableSpace E] {μ : Measure E} {u : E → ℝ}
    (hu : AEMeasurable u μ) (h0 : ∀ x, 0 ≤ u x) : AEMeasurable (fun x => priceP (u x)) μ := by
  have h1 : Monotone fun s : ℝ => priceP (max s 0) := fun x y h =>
    priceP_mono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
      (max_le_max h le_rfl)
  refine (h1.measurable.comp_aemeasurable hu).congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp, max_eq_left (h0 x)]

/-! ### The cost without noise -/

theorem cube_step {u s x : ℝ} (hu : 0 ≤ u) (h : u^3 = 6*s) (hx : 0 ≤ x) :
    x*(u^2/4) ≤ x^3/12 + s := by
  have h1 : x^3/12 + s - x*(u^2/4) = (x-u)^2*(x+2*u)/12 := by
    rw [show s = u^3/6 by linarith]; ring
  have h2 : 0 ≤ (x-u)^2*(x+2*u)/12 := by positivity
  linarith

/-- The cube root of 6s, and its square. -/
theorem root_six (hs : 0 ≤ s) : ((6*s)^(1/3:ℝ))^3 = 6*s ∧
    ((6*s)^(1/3:ℝ))^2 = (6*s)^(2/3:ℝ) := by
  have h : 0 ≤ 6*s := by positivity
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num

/-- Lower bound by the bias alone. -/
theorem priceP_ge (hs : 0 ≤ s) : (6*s)^(2/3:ℝ)/4 ≤ priceP s := by
  obtain ⟨h1, h2⟩ := root_six hs
  set u := (6*s)^(1/3:ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  rw [← h2]
  refine le_ciInf fun ⟨⟨m, δ⟩, hm, hδ⟩ => ?_
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hδ' : 0 < δ := hδ
  rw [le_div_iff₀ (by positivity)]
  have h3 (g : ℕ → ℝ) : u^2/4*(m*δ) ≤ SharpRisk.opt (costP s 1 1 δ g) m := by
    have h4 := opt_ge_linear (c := costP s 1 1 δ g) (κ := u^2/4*δ) (fun i j hij => ?_) m
    · linarith
    · have hd : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
      have h5 := cube_step hu0 h1 (mul_nonneg hd hδ'.le)
      have h6 : 0 ≤ (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) := by positivity
      unfold costP modelCost
      rw [one_pow, one_mul, one_mul]
      linarith
  have h7 := integral_mono (integrable_const _) (optP_integrable s 1 1 δ m) h3
  simpa [priceRisk_def] using h7

/-- Upper bound by bins of equal length. -/
theorem priceP_le (hs : 0 < s) : priceP s ≤ (6*s)^(2/3:ℝ)/4 + (6*s)^(-(1/3):ℝ) := by
  obtain ⟨h1, h2⟩ := root_six hs.le
  rw [Real.rpow_neg (by positivity), ← h2]
  set u := (6*s)^(1/3:ℝ) with hu
  have hu0 : 0 < u := by positivity
  have h3 := (priceP_mul_le hs.le hu0 one_pos).trans (priceRisk_one s 1 1 u one_pos)
  rw [Nat.cast_one, one_mul, one_pow, one_mul, h1] at h3
  refine le_of_mul_le_mul_right (h3.trans_eq ?_) hu0
  have h4 : u^2/4*u = 6*s/4 := by rw [← h1]; ring
  rw [add_mul, h4, inv_mul_cancel₀ hu0.ne']
  ring

/-- Growth of order 2/3. -/
theorem priceP_growth (hs : 0 ≤ s) : priceP s ≤ 2 + s^(2/3:ℝ) := by
  have h6 : (6:ℝ)^(2/3:ℝ) ≤ 4 := by
    have h : (6:ℝ)^(2/3:ℝ) ≤ 8^(2/3:ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h ⊢
    exact h
  have key : ∀ y : ℝ, 1 ≤ y → priceP y ≤ 1 + y^(2/3:ℝ) := fun y hy => by
    refine (priceP_le (by linarith)).trans ?_
    have h7 : (6*y)^(-(1/3):ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h8 : 0 ≤ y^(2/3:ℝ) := by positivity
    nlinarith
  rcases le_total 1 s with h | h
  · linarith [key s h]
  · have h1 := priceP_mono (mem_Ici.2 hs) (mem_Ici.2 zero_le_one) h
    have h2 := key 1 le_rfl
    rw [Real.one_rpow] at h2
    have h3 : 0 ≤ s^(2/3:ℝ) := by positivity
    linarith

end OracleCount.Budget
