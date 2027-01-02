module

public import RegularSecond.Aggregate.Empirical

public import GeneralPilot.PairMoment

/-! # Integrable envelopes for the empirical pilots -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- A nonnegative envelope with mean of order at most the spline pilot risk. -/
def Budget (f : ℝ → ℝ) (Y : Draw → ℝ) : Prop :=
  (∀ d, 0 ≤ Y d) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun X => Y ⟨n,X⟩) (sampleLaw f n) ∧
    ∫ X, Y ⟨n,X⟩ ∂sampleLaw f n ≤ C * (n:ℝ)^(-(3/4):ℝ)

variable {Y Z : Draw → ℝ}

theorem Budget.zero : Budget f (fun _ => 0) :=
  ⟨fun _ => le_rfl, 0, le_rfl, .of_forall fun _ => by simp⟩

theorem Budget.add (h : Budget f Y) (g : Budget f Z) : Budget f (fun d => Y d + Z d) := by
  obtain ⟨hy, A, ha, ha'⟩ := h
  obtain ⟨hz, B, hb, hb'⟩ := g
  refine ⟨fun d => add_nonneg (hy d) (hz d), A+B, add_nonneg ha hb, ?_⟩
  filter_upwards [ha', hb'] with n h1 h2
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1, add_mul]
  exact add_le_add h1.2 h2.2

theorem Budget.scale (h : Budget f Y) {c : ℝ} (hc : 0 ≤ c) :
    Budget f (fun d => c * Y d) := by
  obtain ⟨hy, A, ha, ha'⟩ := h
  refine ⟨fun d => mul_nonneg hc (hy d), c*A, mul_nonneg hc ha, ?_⟩
  filter_upwards [ha'] with n h1
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1.2 hc

def splineError (f : ℝ → ℝ) (c : ℝ) (d : Draw) :=
  sqDist (splinePilot (cells d.n c) d.X) f

theorem spline_budget (hf : UnitDensity f f') {c : ℝ} (hc : 0 < c) :
    Budget f (splineError f c) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  have hC := h.pos
  refine ⟨fun _ => sqDist_nonneg _ _, C * c⁻¹^3 + 4*(c+1), by positivity, ?_⟩
  filter_upwards [cells_ord hc, eventually_ge_atTop 1] with n ⟨hj, hu, hi⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨ha, hb⟩ := pilot_risk hf.toUnitH1 h hp hn hj
  refine ⟨ha, hb.trans ?_⟩
  rw [div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi.2 3) hC)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by norm_num : (0:ℝ) ≤ 4))
      hn'.le)).trans_eq ?_
  rw [mul_pow, ← rpow_mul_natCast hn'.le, div_eq_mul_inv (4 * _) (n:ℝ),
    ← rpow_neg_one (n:ℝ), mul_assoc 4, mul_assoc (c+1), ← rpow_add hn']
  norm_num
  ring

theorem inv_budget (hf : UnitH1 f f') : Budget f (fun d => 1 / N d) := by
  refine ⟨fun d => by unfold N; positivity, 1, one_pos.le, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := hf.isProbability_sample n
  simp only [N]
  refine ⟨integrable_const _, ?_⟩
  simp only [integral_const, probReal_univ, one_smul, one_div, one_mul, ← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem mean_budget (hf : UnitH1 f f') {h : ℝ → ℝ} (hh : Feature h) :
    Budget f (fun d => (emp d h - pop f h)^2) := by
  have : IsProbabilityMeasure (obs f) := hf.isProbability
  obtain ⟨B, hb⟩ := hh.bdd
  have hm : MemLp h 2 (obs f) := MemLp.of_bound hh.cont.aestronglyMeasurable B
    (.of_forall fun x => by simpa using hb x)
  let V := ∫ t, h t ^ 2 ∂obs f
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨fun _ => sq_nonneg _, V, hv, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h1, h2⟩ := devMean_sq_le hn hm
  refine ⟨h1, h2.trans ?_⟩
  rw [div_eq_mul_inv, ← rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by norm_num)) hv

/-- An event in this filter can fail only when an integrable envelope exceeds one,
or an observation lies outside the support. -/
def reliable (f : ℝ → ℝ) : Filter Draw where
  sets := {s | ∃ Y, Budget f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
    Y ⟨n,X⟩ < 1 → Draw.mk n X ∈ s}
  univ_sets := ⟨_, Budget.zero, .of_forall fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨Y, hy, he⟩ h
    exact ⟨Y, hy, he.mono fun n hn X hx h1 => h (hn X hx h1)⟩
  inter_sets := by
    rintro s t ⟨Y, hy, he⟩ ⟨Z, hz, hg⟩
    refine ⟨_, hy.add hz, ?_⟩
    filter_upwards [he,hg] with n hn gn X hx h1
    exact ⟨hn X hx (by linarith [hz.1 ⟨n,X⟩]), gn X hx (by linarith [hy.1 ⟨n,X⟩])⟩

theorem reliable_sizes (f : ℝ → ℝ) : Tendsto Draw.n (reliable f) atTop :=
  tendsto_atTop.2 fun k => ⟨_, Budget.zero,
    (eventually_ge_atTop k).mono fun _ h _ _ _ => h⟩

theorem reliable_grows (f : ℝ → ℝ) : Tendsto N (reliable f) atTop :=
  tendsto_natCast_atTop_atTop.comp (reliable_sizes f)

theorem Budget.small (h : Budget f Y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in reliable f, Y d < ε := by
  refine ⟨_, h.scale (inv_pos.mpr he).le, .of_forall fun n X _ hx => ?_⟩
  exact (inv_mul_lt_iff₀ he).mp hx |>.trans_eq (mul_one _)

theorem reliable_mean (hf : UnitH1 f f') {h : ℝ → ℝ} (hh : Feature h) :
    Tendsto (fun d => emp d h) (reliable f) (𝓝 (pop f h)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(mean_budget hf hh).small (pow_pos he 2)] with d hd
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

end OracleCount.RegularSecond.Aggregate
