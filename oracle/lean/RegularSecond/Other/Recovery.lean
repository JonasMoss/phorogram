module
public import RegularSecond.Spline.Probability
public import RegularSecond.Other.Main

/-! # Polynomial exact recovery for both spline criteria on [0,1]

The plain criterion separates all competing counts by a polynomial
margin. With the slightly coarser resolution of Theorem C this margin
absorbs the projection correction uniformly on the candidate menu. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open Spline

variable {f f' v : ℝ → ℝ} {C c q : ℝ} {n : ℕ}

/-- A unique menu minimizer for the score and the same unique loss
minimizer among all positive integer counts. -/
def Recovers (f : ℝ → ℝ) (X : Fin n → ℝ) (score : ℕ → ℝ) : Prop :=
  ∃ m ∈ menu n, 0 < m ∧ (∀ k ∈ menu n, k ≠ m → score m < score k) ∧
    ∀ k, 0 < k → k ≠ m → lossAt f m X < lossAt f k X

theorem Spline.margin_rate (hf : UnitDensity f f') (r : Resolution)
    (hq : 0 < q) (hq1 : q ≤ 1/200) :
    PolyLikely f fun n X => ∃ m ∈ menu n, 0 < m ∧
      (∀ k ∈ menu n, k ≠ m → splineCrit (r.count n) m X + slack q n < splineCrit (r.count n) k X) ∧
      ∀ k, 0 < k → k ≠ m → lossAt f m X + slack q n < lossAt f k X := by
  obtain ⟨v,C,h,hp⟩ := hf.slopeData
  obtain ⟨c₁,B₁,C₁,D,_,_,_,hT,hL⟩ := loss_everywhere (noise_facts f f' hf).1 hf
  exact (good_rate hf h r hq hq1 hT).mono (good_margin hf h hp r hq hq1 hL)

/-- Theorem B with a polynomial error probability, including arbitrary
deterministic resolutions with the stated spacing. -/
theorem spline_rate (hf : UnitDensity f f') {J : ℕ → ℕ} {α : ℝ}
    (hJ : Spacing J α) (ha : 0 ≤ α) (ha' : α ≤ 1/200) :
    PolyLikely f fun n X => Recovers f X (fun m => splineCrit (J n) m X) := by
  obtain ⟨r,rfl⟩ := hJ.resolution ha ha'
  refine (margin_rate hf r (by norm_num : (0:ℝ) < 1/200) le_rfl).mono ?_
  filter_upwards with n X hX
  obtain ⟨m,hm,h0,hs,hl⟩ := hX
  have hd : 0 ≤ slack (1/200) n := by unfold slack; positivity
  exact ⟨m,hm,h0,fun k hk hne => lt_of_le_of_lt (le_add_of_nonneg_right hd) (hs k hk hne),
    fun k hk hne => lt_of_le_of_lt (le_add_of_nonneg_right hd) (hl k hk hne)⟩

/-- The rate for exactly the rule in ExactChoiceUnit. -/
theorem exact_choice_unit_rate (hf : UnitDensity f f') (hc : 0 < c) :
    ∃ p > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ Recovers f X
      (fun m => splineCrit ⌈c * (n:ℝ)^(1/4:ℝ)⌉₊ m X)} ≤ ENNReal.ofReal ((n:ℝ)^(-p)) := by
  apply spline_rate (J := Spline.cells c) (α := 0) hf _ le_rfl (by norm_num)
  refine ⟨c,hc,c+1,by positivity,?_⟩
  filter_upwards [cells_ord hc] with n hn
  rw [sub_zero]
  exact ⟨Nat.le_ceil _,hn.2.1.2⟩

/-- Theorem C. Project the histogram itself onto the coarser spline
space. Every minimizer recovers the unique hindsight optimum. -/
theorem other_choice_unit (hf : UnitDensity f f') {J : ℕ → ℕ} {α : ℝ}
    (hJ : Spacing J α) (ha : 0 < α) (ha' : α ≤ 1/200) :
    ∃ p > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ Recovers f X
      (fun m => Other.crit (J n) m X)} ≤ ENNReal.ofReal ((n:ℝ)^(-p)) := by
  obtain ⟨r,rfl⟩ := hJ.resolution ha.le ha'
  obtain ⟨b,hb,B,hB,hJ⟩ := hJ
  have h : PolyLikely f fun n X => ∀ m ∈ menu n,
      |Other.crit (r.count n) m X - splineCrit (r.count n) m X| ≤ slack α n := by
    refine ⟨1/10,by norm_num,?_⟩
    filter_upwards [hJ,r.bounds,Other.correction hf.toUnitH1 ha ha' hB] with n hj hr ht
    simpa only [not_forall,not_le,slack,exists_prop] using ht (r.count n) hr.1 hj.2
  have hs := margin_rate hf r (half_pos ha) (by linarith)
  refine (hs.and h).mono ?_
  filter_upwards [ord_small 2 (a := -(5/6+α)) (b := -(5/6+α/2)) (by linarith) one_pos,
      eventually_ge_atTop 1] with n h2 hn X hx
  obtain ⟨⟨m,hm,h0,hc,hl⟩,he⟩ := hx
  have ht : 2 * slack α n ≤ slack (α/2) n := by
    unfold slack
    simpa using h2 _ ⟨by positivity,le_rfl⟩
  have hd : 0 ≤ slack (α/2) n := by unfold slack; positivity
  refine ⟨m,hm,h0,fun k hk hne => ?_,fun k hk hne =>
    lt_of_le_of_lt (le_add_of_nonneg_right hd) (hl k hk hne)⟩
  linarith only [(abs_le.mp (he m hm)).2,(abs_le.mp (he k hk)).1,hc k hk hne,ht]

end OracleCount.RegularSecond
