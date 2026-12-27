module

public import HaarRisk.KnotForest

/-! # Subexponentially many preassigned trees

Both conclusions of (7), oracle/notes/knot-stein.md, "Choosing a tree
on the same data". The probability spaces may change with the horizon. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Many
open MeasureTheory Real Filter
open scoped Topology

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {L : ℕ → ℝ} {d : ℝ}

theorem many_trees (A : ∀ n, Selection (P n) (L n) d)
    (hd : 0 < d) (hd3 : d^3 = 6) (hL : Tendsto L atTop atTop)
    (hsize : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ((A n).size : ℝ) ≤ exp (c*L n))
    (hdef : ∀ a : ℝ, 0 < a →
      Tendsto (fun n => (P n).real {ω | a < (A n).e ω}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (P n).real {ω | (A n).R ω + ε < bound (rate d) ((A n).W ω)})
      atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, bound (rate d) (∫ ω, (A n).W ω ∂P n) ≤
      (∫ ω, (A n).R ω ∂P n) + ε := by
  refine optimize_many (rate_le_one hd hd3) (fun n => (A n).hw) (fun n => (A n).hx)
    (fun n => (A n).width_pos hd hd3) ?_ ε hε
  intro b hb hb'
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact Eventually.of_forall fun _ => hu.trans_le (integral_nonneg fun _ => le_max_left _ _)
  intro t ht
  let a := min 1 (t*b^3/8)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left ..
  have hat : a ≤ t*b^3/8 := min_le_right ..
  let c := (a/10000)^2/5
  have hc : 0 < c := by unfold c; positivity
  have he : Tendsto (fun n => (30002/a)*exp (-(c/2*L n))) atTop (𝓝 0) := by
    have hm := hL.const_mul_atTop (half_pos hc)
    have hn := tendsto_neg_atTop_atBot.comp hm
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_atBot.comp hn).const_mul (30002/a)
  have hi : Tendsto (fun n => 1/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    (hL.const_mul_atTop ha).eventually (eventually_ge_atTop 24000), hsize _ (half_pos hc),
    he.eventually_lt_const ha, (hdef a ha).eventually_lt_const ha, hi.eventually_lt_const ha]
      with n h1 hbig hs he' hp hi'
  have h := (A n).finite_bound hd hd3 hb hb' ha ha' h1 hbig
  have hsz : ((A n).size : ℝ)*((30002/a)*exp (-c*L n)) ≤ (30002/a)*exp (-(c/2*L n)) := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (30002/a)*exp (-c*L n))).trans_eq ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ b^3)
  unfold c at hsz he'
  unfold rate at h
  refine h.trans_lt ?_
  have h1 := hsz.trans_lt he'
  have h2 := add_lt_add (add_lt_add (add_lt_add_of_le_of_lt (le_refl (3*a)) h1)
    (mul_lt_mul_of_pos_left hp (by norm_num : (0:ℝ) < 2))) hi'
  exact h2.trans_le (by linarith only [hat,ha])

end OracleCount.Knot.Many
