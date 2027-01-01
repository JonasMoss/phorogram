import PoleRisk.Near

/-! # Lower bounds on an interval, for every histogram at once

`Floor f n u v a`: the mean over the sample of the least loss on [u,v] is at least a. The least is over all partitions of
[0,1], so the bins that stick out of [u,v] have a height that is not controlled. Such bounds add up over adjacent
intervals (`Floor.join`), and on [0,1] they bound the loss of the best bins (`Floor.oracle`).

`two_ends`: a histogram either has no cut in the left part of [u,v], or none in the right part, or a cut in each. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {n : ℕ} {u v w a b s t p q : ℝ} {X : Fin n → ℝ} {B : Bins}

/-- The loss of a histogram on [u,v]. -/
abbrev part (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (u v : ℝ) : ℝ := ∫ x in u..v, (histogram X B x - f x)^2

theorem part_nonneg (huv : u ≤ v) : 0 ≤ part f X B u v :=
  intervalIntegral.integral_nonneg_of_forall huv fun _ => sq_nonneg _

theorem part_mono (h : SDens f) (hu : 0 ≤ u) (hup : u ≤ p) (hpq : p ≤ q) (hqv : q ≤ v) (hv : v ≤ 1) :
    part f X B p q ≤ part f X B u v :=
  intervalIntegral.integral_mono_interval hup hpq hqv (ae_of_all _ fun _ => sq_nonneg _)
    (h.hist_sq X B hu (hup.trans (hpq.trans hqv)) hv)

/-- **A lower bound for all histograms on [u,v]**, in the mean. -/
def Floor (f : ℝ → ℝ) (n : ℕ) (u v a : ℝ) : Prop := ∃ G : (Fin n → ℝ) → ℝ, Integrable G (iidLaw (densLaw f) n) ∧
  (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → G X ≤ part f X B u v) ∧ a ≤ ∫ X, G X ∂iidLaw (densLaw f) n

theorem Floor.zero (huv : u ≤ v) : Floor f n u v 0 :=
  ⟨0, integrable_zero _ _ _, ae_of_all _ fun _ _ _ => part_nonneg huv, by simp⟩

theorem Floor.mono (h : Floor f n u v a) (hb : b ≤ a) : Floor f n u v b := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, h1, h2, hb.trans h3⟩

theorem Floor.join (hf : SDens f) (h : Floor f n u v a) (h' : Floor f n v w b) (hu : 0 ≤ u) (huv : u ≤ v)
    (hvw : v ≤ w) (hw : w ≤ 1) : Floor f n u w (a+b) := by
  obtain ⟨G, h1, h2, h3⟩ := h
  obtain ⟨H, k1, k2, k3⟩ := h'
  refine ⟨G + H, h1.add k1, ?_, ?_⟩
  · filter_upwards [h2, k2] with X a1 a2 B hB
    have := intervalIntegral.integral_add_adjacent_intervals (hf.hist_sq X B hu huv (hvw.trans hw))
      (hf.hist_sq X B (hu.trans huv) hvw hw)
    change G X + H X ≤ part f X B u w
    rw [← show part f X B u v + part f X B v w = part f X B u w from this]
    exact add_le_add (a1 B hB) (a2 B hB)
  · simp only [Pi.add_apply]
    rw [integral_add h1 k1]; exact add_le_add h3 k3

theorem Floor.oracle (hf : SDens f) (h : Floor f n 0 1 a) : a ≤ ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n := by
  obtain ⟨G, h1, h2, h3⟩ := h
  refine h3.trans (integral_mono_ae h1 (oracle_integrable hf n) ?_)
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  filter_upwards [h2] with X hX
  exact le_ciInf fun B => hX B.1 B.2

/-- Without a cut inside, the loss is at least the bias. -/
theorem no_knot (h : SDens f) (hB : FreePartition B) (hu : 0 ≤ u) (hup : u ≤ p) (hpq : p < q) (hqv : q ≤ v)
    (hv : v ≤ 1) (hno : ∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) : bias f p q ≤ part f X B u v := by
  obtain ⟨c, hc⟩ := const_of_no_knot X hB (hu.trans hup) (hqv.trans hv) hno
  refine ((h.bias_le hpq c).trans_eq ?_).trans (part_mono h hu hup hpq.le hqv hv)
  rw [part, intervalIntegral.integral_of_le hpq.le, intervalIntegral.integral_of_le hpq.le,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hc x hx, sub_sq_comm c]

/-- Between two cuts the loss is at least the count error squared over the length. -/
theorem knots_mass (h : SDens f) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B) (hu : 0 ≤ u) (hus : u ≤ s) (hst : s < t)
    (htv : t ≤ v) (hv : v ≤ 1) (hs : SharpRisk.IsKnot B s) (ht : SharpRisk.IsKnot B t) :
    massErr f X s t ^ 2 / (v-u) ≤ part f X B u v := by
  have ms := hs.mem hB
  have mt := ht.mem hB
  have i1 := hist_int X hB ms.1 hst.le mt.2
  have e : ∫ x in s..t, (histogram X B x - f x) = massErr f X s t := by
    rw [intervalIntegral.integral_sub i1 (h.int _ _),
      ← intervalIntegral.integral_interval_sub_left (hist_int X hB le_rfl mt.1 mt.2)
        (hist_int X hB le_rfl ms.1 ms.2), hB.at_knot hX ms (hs.sep hB), hB.at_knot hX mt (ht.sep hB), massErr,
      sampleMass_eq X hst.le, h.prim_sub]
  have h1 := sq_integral_le (i1.sub (h.int _ _)) (h.hist_sq X B ms.1 hst.le mt.2) hst.le
  rw [e] at h1
  have h2 := part_mono (X := X) (B := B) h hu hus hst.le htv hv
  have h3 : 0 ≤ part f X B s t := part_nonneg hst.le
  rw [div_le_iff₀ (by linarith)]
  change _ ≤ (t-s) * part f X B s t at h1
  nlinarith

/-- Between two cuts without observations the histogram is 0. -/
theorem knots_empty (h : SDens f) (hB : FreePartition B) (hu : 0 ≤ u) (hus : u ≤ s) (hsp : s ≤ p) (hpq : p < q)
    (hqt : q ≤ t) (htv : t ≤ v) (hv : v ≤ 1) (hs : SharpRisk.IsKnot B s) (ht : SharpRisk.IsKnot B t) (h0 : ∀ i, X i ∉ Ico u v) :
    bias f p q ≤ part f X B u v := by
  have hz : ∀ x ∈ Ico p q, histogram X B x = 0 := fun x hx => by
    obtain ⟨e, he, hxe⟩ := hB.covers x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : s ≤ e.1 := not_lt.mp fun hlt => by linarith [hs.sep hB e he hlt, hxe.2, hx.1]
    have h2 : e.2 ≤ t := ht.sep hB e he (by linarith [hxe.1, hx.2])
    rw [hB.histogram_eq X he hxe, sampleHeight, sampleMass_card, Finset.card_eq_zero.mpr, Nat.cast_zero, zero_div,
      zero_div]
    refine Finset.filter_eq_empty_iff.mpr fun i _ hi => h0 i ⟨by linarith [hi.1], by linarith [hi.2]⟩
  refine ((h.bias_le hpq 0).trans_eq ?_).trans (part_mono h hu (hus.trans hsp) hpq.le (hqt.trans htv) hv)
  rw [part, intervalIntegral.integral_of_le hpq.le, intervalIntegral.integral_of_le hpq.le,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hz x hx, sub_zero, zero_sub, neg_sq]

/-- **The three cases.** Cuts in (u,p) and in (q,v), or a loss of at least the bias on one of these. -/
theorem two_ends (h : SDens f) (hB : FreePartition B) (hu : 0 ≤ u) (hup : u < p) (hpq : p ≤ q) (hqv : q < v)
    (hv : v ≤ 1) : min (bias f u p) (bias f q v) ≤ part f X B u v ∨
      ∃ s ∈ Ioo u p, ∃ t ∈ Ioo q v, SharpRisk.IsKnot B s ∧ SharpRisk.IsKnot B t := by
  by_cases h1 : ∃ s ∈ Ioo u p, SharpRisk.IsKnot B s
  · by_cases h2 : ∃ t ∈ Ioo q v, SharpRisk.IsKnot B t
    · obtain ⟨s, a1, a2⟩ := h1
      obtain ⟨t, b1, b2⟩ := h2
      exact Or.inr ⟨s, a1, t, b1, a2, b2⟩
    · push Not at h2
      exact Or.inl ((min_le_right _ _).trans (no_knot h hB hu (by linarith) hqv le_rfl hv h2))
  · push Not at h1
    exact Or.inl ((min_le_left _ _).trans (no_knot h hB hu le_rfl hup (by linarith) hv h1))

end OracleCount.TameRate
