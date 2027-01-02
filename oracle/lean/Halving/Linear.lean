module

public import Halving.Profile
public import HaarRisk.EmpiricalUnconditional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # For linear densities the risk of the halving oracle has no limit

Let f be a density on [0,1] of the form α + c x with c ≠ 0. If the scaled risk of the oracle that
may only halve had a limit, the integral of P over the phases of f would be constant. Its
derivative gives β^(5/3) P(σ - log β/3) - α^(5/3) P(σ - log α/3) = const with β = α + c. As P is
bounded and α ≠ β, this forces P to be constant. The argument works for any period.
See oracle/notes/split-constants.md, §3, and oracle/notes/split-patterns.md, §4. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Halving
open HaarRisk GeneralPilot Information SharpRisk

variable {P : ℝ → ℝ} {α c C : ℝ}

/-- A bounded solution of this equation is constant. -/
theorem bounded_const {A B a b k : ℝ} (hB : 0 ≤ B) (hAB : B < A) (hC : ∀ x, |P x| ≤ C)
    (h : ∀ x, A*P (x-a) - B*P (x-b) = k) (x : ℝ) : P x = k/(A-B) := by
  have hA : 0 < A := hB.trans_lt hAB
  have hd : A - B ≠ 0 := (sub_pos.2 hAB).ne'
  set p := k/(A-B) with hp
  have hk : k = (A-B)*p := by rw [hp]; field_simp
  have key (n : ℕ) : ∀ x, |P x - p| ≤ (B/A)^n*(C+|p|) := by
    induction n with
    | zero => intro x; simpa using (abs_sub _ _).trans (add_le_add (hC x) le_rfl)
    | succ n ih =>
      intro x
      have h1 := h (x+a)
      rw [add_sub_cancel_right, hk] at h1
      have h2 : P x - p = B/A*(P (x+a-b) - p) := by field_simp; linarith
      rw [h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B/A), pow_succ']
      calc _ ≤ B/A*((B/A)^n*(C+|p|)) := mul_le_mul_of_nonneg_left (ih _) (by positivity)
        _ = _ := by ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ B/A)
    ((div_lt_one hA).2 hAB)).mul_const (C+|p|)
  rw [zero_mul] at ht
  have := ge_of_tendsto' ht fun n => key n x
  linarith [abs_nonpos_iff.1 this]

/-- The price of the density value u at scale one. -/
def W (P : ℝ → ℝ) (u : ℝ) : ℝ := |u|^(2/3:ℝ) * P (-Real.log u/3)

theorem W_cont (hP : Continuous P) (hC : ∀ x, |P x| ≤ C) : Continuous (W P) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hr : Continuous fun u : ℝ => |u|^(2/3:ℝ) :=
    continuous_abs.rpow_const fun _ => .inr (by norm_num)
  rcases eq_or_ne u 0 with rfl | hu
  · have h1 : Tendsto (fun u : ℝ => |u|^(2/3:ℝ)*C) (𝓝 0) (𝓝 0) := by
      have := (hr.tendsto 0).mul_const C
      simpa [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using this
    have h0 : W P 0 = 0 := by simp [W, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun u => ?_) h1
    rw [W, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · exact hr.continuousAt.mul (hP.continuousAt.comp
      ((Real.continuousAt_log hu).neg.div_const 3))

theorem W_mul {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    u*W P (s*u) = s^(2/3:ℝ)*(u^(5/3:ℝ)*P (-Real.log s/3 - Real.log u/3)) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]
  · rw [W, abs_of_pos (by positivity), Real.mul_rpow hs.le hu.le, Real.log_mul hs.ne' hu.ne',
      show (5/3:ℝ) = 1 + 2/3 by norm_num, Real.rpow_add hu, Real.rpow_one,
      show -(Real.log s + Real.log u)/3 = -Real.log s/3 - Real.log u/3 by ring]
    ring

/-- The integral over the phases of a linear density. -/
theorem phase_linear (hf : H1Density fun x => α + c*x) (hc : c ≠ 0) (θ : ℝ) :
    phaseIntegral P (fun x => α + c*x) (Real.exp θ) = |c|^(2/3:ℝ) *
      ((Real.exp (-3*θ)/c^2)^(-(2/3):ℝ) * ((Real.exp (-3*θ)/c^2*c)⁻¹ *
        ∫ u in (Real.exp (-3*θ)/c^2*α)..(Real.exp (-3*θ)/c^2*(α+c)), W P u)) := by
  set s := Real.exp (-3*θ)/c^2 with hsd
  have hs : 0 < s := by positivity
  have hs1 : s^(-(2/3):ℝ)*s^(2/3:ℝ) = 1 := by rw [← Real.rpow_add hs]; norm_num
  have h1 : ∀ x ∈ uIcc (0:ℝ) 1, NodalGrid.price P (Real.exp θ) (deriv (fun x => α + c*x) x)
      (densityAmp (fun x => α + c*x) x ^ 2) =
        |c|^(2/3:ℝ)*(s^(-(2/3):ℝ)*W P (s*α + s*c*x)) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h0 := hf.nonneg x hx
    have hd : deriv (fun x => α + c*x) x = c := by
      simp
    change 0 ≤ α + c*x at h0
    have e0 : s*α + s*c*x = s*(α+c*x) := by ring
    have e1 : densityAmp (fun x => α + c*x) x ^ 2 = α + c*x := by
      rw [densityAmp, ext_eq hx, Real.sq_sqrt h0]
    rw [hd, e1, NodalGrid.price, NodalGrid.weight, Real.log_exp, e0, W,
      abs_of_nonneg (mul_nonneg hs.le h0), Real.mul_rpow (abs_nonneg c) h0,
      Real.mul_rpow hs.le h0]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    · have e2 : θ + Real.log (c^2/(α+c*x))/3 = -Real.log (s*(α+c*x))/3 := by
        rw [hsd, Real.log_div (by positivity) h.ne', Real.log_mul (by positivity) h.ne',
          Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
        ring
      rw [e2]
      linear_combination -(|c|^(2/3:ℝ)*(α+c*x)^(2/3:ℝ)*P (-Real.log (s*(α+c*x))/3))*hs1
  rw [phaseIntegral, intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  congr 2
  rw [intervalIntegral.integral_comp_add_mul (fun u => W P u) (mul_ne_zero hs.ne' hc), smul_eq_mul]
  congr 2 <;> ring

/-- Sample sizes whose log widths approach θ modulo log b.
See oracle/notes/split-patterns.md, §4, Corollary 5b. -/
def phaseIndex (b θ : ℝ) (j : ℕ) : ℕ :=
  ⌊Real.exp (3*θ) * (b^3)^j⌋₊

/-- Every phase occurs along a sequence of sample sizes tending to infinity. -/
theorem phase_samples {b : ℝ} {f : ℝ → ℝ} (hb : 1 < b)
    (hc : Continuous fun θ => phaseIntegral P f (Real.exp θ))
    (hP : Function.Periodic P (Real.log b)) (θ : ℝ) :
    Tendsto (phaseIndex b θ) atTop atTop ∧
      Tendsto (fun j => phaseIntegral P f (widthScale (phaseIndex b θ j))) atTop
        (𝓝 (phaseIntegral P f (Real.exp θ))) := by
  have per (k : ℕ) (θ : ℝ) : phaseIntegral P f (Real.exp (θ + k*Real.log b)) =
      phaseIntegral P f (Real.exp θ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [NodalGrid.price, Real.log_exp]
    rw [add_right_comm θ,(hP.nat_mul k) _]
  have hb' : 0 < b := zero_lt_one.trans hb
  let r (k : ℕ) : ℝ := Real.exp (3*θ)*(b^3)^k
  have hr : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hb (by decide : 3 ≠ 0))).const_mul_atTop
      (Real.exp_pos _)
  let n := phaseIndex b θ
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hr
  have hq : Tendsto (fun k => (n k : ℝ)/r k) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hr
  have hl : Tendsto (fun k => θ + Real.log ((n k : ℝ)/r k)/3) atTop (𝓝 θ) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const 3 |>.const_add θ
    simpa using this
  refine ⟨hn,((hc.tendsto θ).comp hl).congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
  have hk' : (0:ℝ) < n k := Nat.cast_pos.2 hk
  have hrk : 0 < r k := by unfold r; positivity
  change phaseIntegral P f (Real.exp (θ + Real.log ((n k : ℝ)/r k)/3)) =
    phaseIntegral P f (widthScale (n k))
  rw [← per k]
  congr 1
  rw [widthScale, Real.rpow_def_of_pos hk']
  congr 1
  rw [Real.log_div hk'.ne' hrk.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- A limit of the risk makes the integral constant. -/
theorem phase_const {f : ℝ → ℝ} {l : ℝ} (hc : Continuous fun θ => phaseIntegral P f (Real.exp θ))
    (hP : ∀ x, P (x + Real.log 2) = P x)
    (h : Tendsto (fun n => phaseIntegral P f (widthScale n)) atTop (𝓝 l)) (θ : ℝ) :
    phaseIntegral P f (Real.exp θ) = l := by
  obtain ⟨hn,hs⟩ := phase_samples (by norm_num : (1:ℝ) < 2) hc hP θ
  exact tendsto_nhds_unique hs (h.comp hn)

/-- Averaging a continuous bounded profile against a nonuniform linear
density cannot make it constant. No period is needed for this step. -/
theorem linear_phases (hf : H1Density fun x => α + c*x) (hc : c ≠ 0)
    (cP : Continuous P) (hC : ∀ x, |P x| ≤ C) :
    Continuous (fun θ => phaseIntegral P (fun x => α + c*x) (Real.exp θ)) ∧
    (∀ l, (∀ θ, phaseIntegral P (fun x => α + c*x) (Real.exp θ) = l) →
      ∀ x y, P x = P y) := by
  have wc := W_cont cP hC
  have wi (u v : ℝ) : IntervalIntegrable (W P) volume u v := wc.intervalIntegrable u v
  -- the integral as a function of s
  let H (s : ℝ) : ℝ := ∫ u in (s*α)..(s*(α+c)), W P u
  have hH (s : ℝ) : HasDerivAt H ((α+c)*W P (s*(α+c)) - α*W P (s*α)) s := by
    have e : H = fun s => (∫ u in (0:ℝ)..(s*(α+c)), W P u) - ∫ u in (0:ℝ)..(s*α), W P u := by
      funext s; exact (intervalIntegral.integral_interval_sub_left (wi _ _) (wi _ _)).symm
    have d (z : ℝ) : HasDerivAt (fun s => ∫ u in (0:ℝ)..(s*z), W P u) (z*W P (s*z)) s := by
      have := (wc.integral_hasStrictDerivAt 0 (s*z)).hasDerivAt.comp s
        ((hasDerivAt_id s).mul_const z)
      exact this.congr_deriv (by rw [one_mul, mul_comm])
    rw [e]; exact (d _).sub (d _)
  have hform := phase_linear (P := P) hf hc
  have hcont : Continuous fun θ => phaseIntegral P (fun x => α + c*x) (Real.exp θ) := by
    simp only [hform]
    have hHc : Continuous H := continuous_iff_continuousAt.2 fun s => (hH s).continuousAt
    have hs : Continuous fun θ : ℝ => Real.exp (-3*θ)/c^2 := by fun_prop
    refine continuous_const.mul ((hs.rpow_const fun θ => .inl (by positivity)).mul
      (((hs.mul_const c).inv₀ fun θ => by positivity).mul (hHc.comp hs)))
  refine ⟨hcont,?_⟩
  intro l hconst
  -- so H is a power of s
  set k := l*c/|c|^(2/3:ℝ) with hkd
  have hpow (s : ℝ) (hs : 0 < s) : H s = k*s^(5/3:ℝ) := by
    have h1 := hconst (-Real.log (s*c^2)/3)
    rw [hform, show -3*(-Real.log (s*c^2)/3) = Real.log (s*c^2) by ring,
      Real.exp_log (by positivity), mul_div_cancel_right₀ _ (by positivity)] at h1
    change |c|^(2/3:ℝ)*(s^(-(2/3):ℝ)*((s*c)⁻¹*H s)) = l at h1
    have ha : 0 < |c|^(2/3:ℝ) := by positivity
    have hs2 : 0 < s^(2/3:ℝ) := by positivity
    rw [Real.rpow_neg hs.le] at h1
    rw [hkd, ← h1, show (5/3:ℝ) = 1+2/3 by norm_num, Real.rpow_add hs, Real.rpow_one]
    field_simp
  have hα : 0 ≤ α := by simpa using hf.nonneg 0 (by simp)
  have hβ : 0 ≤ α + c := by simpa using hf.nonneg 1 (by simp)
  have hode (σ : ℝ) : (α+c)^(5/3:ℝ)*P (σ - Real.log (α+c)/3) -
      α^(5/3:ℝ)*P (σ - Real.log α/3) = 5/3*k := by
    set s := Real.exp (-3*σ) with hsd
    have hs : 0 < s := Real.exp_pos _
    have hσ : -Real.log s/3 = σ := by rw [hsd, Real.log_exp]; ring
    have d1 : HasDerivAt (fun s : ℝ => k*s^(5/3:ℝ)) (k*(5/3*s^(5/3-1:ℝ))) s :=
      (Real.hasDerivAt_rpow_const (.inl hs.ne')).const_mul k
    have d2 := (hH s).unique (d1.congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun s hs => hpow s hs))
    rw [W_mul hs hβ, W_mul hs hα, hσ, show (5/3-1:ℝ) = 2/3 by norm_num] at d2
    have hs2 : 0 < s^(2/3:ℝ) := by positivity
    refine mul_left_cancel₀ hs2.ne' ?_
    linear_combination d2
  have hr : (0:ℝ) < 5/3 := by norm_num
  intro x y
  rcases lt_or_gt_of_ne hc with h | h
  · have hAB : (α+c)^(5/3:ℝ) < α^(5/3:ℝ) := Real.rpow_lt_rpow hβ (by linarith) hr
    have e (x) := bounded_const (a := Real.log α/3) (b := Real.log (α+c)/3) (k := -(5/3*k))
      (by positivity) hAB hC (fun x => by linarith [hode x]) x
    rw [e, e]
  · have hAB : α^(5/3:ℝ) < (α+c)^(5/3:ℝ) := Real.rpow_lt_rpow hα (by linarith) hr
    have e (x) := bounded_const (by positivity) hAB hC hode x
    rw [e, e]

/-- **No limit.** For a density α + c x on [0,1] with c ≠ 0, the scaled exact risk of the
recursive oracle that may only halve has no limit. -/
theorem linear_no_limit (hf : H1Density fun x => α + c*x) (hc : c ≠ 0) :
    ¬ ∃ l, Tendsto (empiricalRisk half fun x => α + c*x) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  obtain ⟨c₀, c₁, hc₀, hc₁, hk⟩ := exists_uniformKMT
  obtain ⟨P, cP, hP⟩ := white_profile half_mem half_ne
  have hper := hP.periods _ log_two_mem
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |P x| ≤ C := by
    obtain ⟨M, hM⟩ := (Function.Periodic.compact_of_continuous hper
      (Real.log_pos one_lt_two).ne' cP).exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨M, fun x => by simpa using hM (P x) (mem_range_self x)⟩
  obtain ⟨hcont,rigid⟩ := linear_phases hf hc cP hC
  have hlim : Tendsto (fun n => phaseIntegral P (fun x => α + c*x) (widthScale n)) atTop (𝓝 l) := by
    have h1 := (empirical_transfer hf (hk.approximation hc₀ hc₁ hf) half_ne half_mem).add
      ((gaussian_phase_limit hf cP hP).comp scale_top)
    simpa using hl.sub h1
  have hconst := phase_const hcont hper hlim
  obtain ⟨g1, g2⟩ := profile_gap hP
  have e := rigid l hconst (Real.log 16/3) (Real.log 48/3)
  norm_num at g1 g2
  linarith

/-- The linear densities on [0,1]. -/
theorem linear_density (h0 : 0 ≤ α) (h1 : 0 ≤ α + c) (hm : α + c/2 = 1) :
    H1Density fun x => α + c*x := by
  have hd (x : ℝ) : deriv (fun x => α + c*x) x = c := by simp
  refine ⟨ContDiffOn.absolutelyContinuousOnInterval (by fun_prop), ?_, fun x hx => ?_, ?_⟩
  · simp only [hd]; exact intervalIntegrable_const
  · nlinarith [hx.1, hx.2, mul_nonneg h0 (sub_nonneg.2 hx.2), mul_nonneg h1 hx.1]
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; linarith

/-- For example, f(x) = 1/2 + x. -/
theorem half_add_no_limit :
    ¬ ∃ l, Tendsto (empiricalRisk half fun x => 1/2 + 1*x) atTop (𝓝 l) :=
  linear_no_limit (linear_density (by norm_num) (by norm_num) (by norm_num)) one_ne_zero

end OracleCount.Halving
