import GeneralPilot.Basic
import Greedy.StuckSample
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Greedy splitting with random candidate cuts can stick

Section 5 of oracle/entries/greedy.md, and Proposition D of
oracle/notes/random-candidates-samples.md. Every bin gets M fresh uniform candidate cuts and takes
the best of them if it lowers the loss. If f = 1 on the middle half and each outer quarter has mass
1/4, then with probability at least 2^(-M) the first bin is never cut.
-/

open MeasureTheory Set Filter OracleCount OracleCount.GeneralPilot
open scoped Topology ENNReal
noncomputable section
namespace GreedyCandidates

variable {n M : ℕ} {f : ℝ → ℝ}

/-- The fraction of the observations in the bin (a,c]. -/
def mass (X : Fin n → ℝ) (a c : ℝ) : ℝ :=
  ((Finset.univ.filter fun i => a < X i ∧ X i ≤ c).card : ℝ) / n

/-- The integrated squared error on the bin (a,c], with the empirical height. -/
def cell (f : ℝ → ℝ) (X : Fin n → ℝ) (a c : ℝ) : ℝ :=
  ∫ x in a..c, (mass X a c/(c-a) - f x)^2

/-- The error after cutting (a,c] at u. -/
def after (f : ℝ → ℝ) (X : Fin n → ℝ) (a c u : ℝ) : ℝ := cell f X a u + cell f X u c

/-- One number in [0,1] for each node of the binary tree and each of its M candidates. -/
abbrev Cands (M : ℕ) := List Bool × Fin M → ℝ

/-- All candidate positions are independent and uniform. -/
def candLaw (M : ℕ) : Measure (Cands M) :=
  Measure.infinitePi fun _ => (volume.restrict (Icc (0:ℝ) 1))

/-- The place of candidate i in the bin (a,c] at node v. -/
def place (V : Cands M) (a c : ℝ) (v : List Bool) (i : Fin M) : ℝ := a + (c-a)*V (v,i)

/-- Candidate i lowers the loss and no other candidate lowers it more. -/
def Best (f : ℝ → ℝ) (X : Fin n → ℝ) (V : Cands M) (a c : ℝ) (v : List Bool) (i : Fin M) : Prop :=
  after f X a c (place V a c v i) < cell f X a c ∧
    ∀ j, after f X a c (place V a c v i) ≤ after f X a c (place V a c v j)

open Classical in
/-- The loss on (a,c] after d rounds of greedy splitting below the node v. A bin is cut at a best
candidate, and it is kept if no candidate lowers the loss. A fixed choice breaks ties. -/
def greedy (f : ℝ → ℝ) (X : Fin n → ℝ) (V : Cands M) : ℕ → ℝ → ℝ → List Bool → ℝ
  | 0, a, c, _ => cell f X a c
  | d+1, a, c, v =>
    if h : ∃ i, Best f X V a c v i then
      greedy f X V d a (place V a c v h.choose) (v ++ [false]) +
        greedy f X V d (place V a c v h.choose) c (v ++ [true])
    else cell f X a c

/-- More rounds never raise the loss. -/
theorem greedy_succ (f : ℝ → ℝ) (X : Fin n → ℝ) (V : Cands M) (d : ℕ) :
    ∀ a c v, greedy f X V (d+1) a c v ≤ greedy f X V d a c v := by
  induction d with
  | zero =>
    intro a c v
    simp only [greedy]
    split_ifs with h
    · exact h.choose_spec.1.le
    · exact le_rfl
  | succ d ih =>
    intro a c v
    rw [greedy, greedy]
    split_ifs with h
    · exact add_le_add (ih _ _ _) (ih _ _ _)
    · exact le_rfl

theorem greedy_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) {V : Cands M} (hV : ∀ p, V p ∈ Icc (0:ℝ) 1)
    (d : ℕ) : ∀ a c v, a ≤ c → 0 ≤ greedy f X V d a c v := by
  have cell0 (a c : ℝ) (h : a ≤ c) : 0 ≤ cell f X a c :=
    intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _
  induction d with
  | zero => intro a c v h; exact cell0 a c h
  | succ d ih =>
    intro a c v hac
    rw [greedy]
    split_ifs with h
    · have h0 := (hV (v, h.choose)).1
      have h1 := (hV (v, h.choose)).2
      have hw := sub_nonneg.mpr hac
      refine add_nonneg (ih _ _ _ ?_) (ih _ _ _ ?_)
      · exact le_add_of_nonneg_right (mul_nonneg hw h0)
      · unfold place; nlinarith
    · exact cell0 a c hac

/-- The loss of greedy splitting from the single bin (0,1]. It falls with the number of rounds and
stays nonnegative, so this is its limit (`finalLoss_tendsto`). -/
def finalLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (V : Cands M) : ℝ := ⨅ d, greedy f X V d 0 1 []

theorem finalLoss_tendsto (f : ℝ → ℝ) (X : Fin n → ℝ) {V : Cands M}
    (hV : ∀ p, V p ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => greedy f X V d 0 1 []) atTop (𝓝 (finalLoss f X V)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun d => greedy_succ f X V d 0 1 [])
    ⟨0, by rintro _ ⟨d, rfl⟩; exact greedy_nonneg f X hV d 0 1 [] zero_le_one⟩

instance : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
instance : IsProbabilityMeasure (candLaw M) := by unfold candLaw; infer_instance

theorem mass_add (X : Fin n → ℝ) {a u c : ℝ} (h1 : a ≤ u) (h2 : u ≤ c) :
    mass X a u + mass X u c = mass X a c := by
  classical
  unfold mass
  rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 3
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      exacts [⟨h.1, h.2.trans h2⟩, ⟨h1.trans_lt h.1, h.2⟩]
    · intro h
      rcases le_or_gt (X i) u with h' | h'
      exacts [Or.inl ⟨h.1, h'⟩, Or.inr ⟨h', h.2⟩]
  · rw [Finset.disjoint_filter]
    intro i _ h h'
    linarith [h.2, h'.1]

theorem cell_eq (X : Fin n → ℝ) {a c : ℝ} (hac : a < c) (hf : ContinuousOn f (Icc a c)) :
    cell f X a c = (∫ x in a..c, f x ^ 2) + mass X a c^2/(c-a)
      - 2*(mass X a c/(c-a)) * ∫ x in a..c, f x := by
  rw [← uIcc_of_le hac.le] at hf
  have h := (sub_pos.mpr hac).ne'
  rw [cell, GreedyStuck.bin_eq hf.intervalIntegrable (hf.pow 2).intervalIntegrable]
  field_simp

/-- If f has mass u left of u, then a cut at u does not lower the loss, for any sample. -/
theorem useless (hf : ContinuousOn f (Icc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1) {u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hm : ∫ x in (0:ℝ)..u, f x = u) (X : Fin n → ℝ) :
    cell f X 0 1 ≤ after f X 0 1 u := by
  have c1 := hf.mono (Icc_subset_Icc le_rfl hu.2.le)
  have c2 := hf.mono (Icc_subset_Icc hu.1.le le_rfl)
  rw [after, cell_eq X one_pos hf, cell_eq X hu.1 c1, cell_eq X hu.2 c2,
    ← mass_add X hu.1.le hu.2.le]
  rw [← uIcc_of_le hu.1.le] at c1
  rw [← uIcc_of_le hu.2.le] at c2
  have e1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    c1.intervalIntegrable c2.intervalIntegrable
  have e2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c1.pow 2).intervalIntegrable (c2.pow 2).intervalIntegrable
  simp only [Pi.pow_apply] at e2
  have e3 : ∫ x in u..1, f x = 1-u := by linarith
  rw [hm, e3, h1, ← e2]
  generalize mass X 0 u = p
  generalize mass X u 1 = q
  have p1 := hu.1
  have p2 := sub_pos.mpr hu.2
  have key : (p+q)^2 ≤ p^2/u + q^2/(1-u) := by
    rw [div_add_div _ _ p1.ne' p2.ne', le_div_iff₀ (mul_pos p1 p2)]
    nlinarith [sq_nonneg (p*(1-u) - q*u)]
  have s1 : 2*(p/(u-0))*u = 2*p := by rw [sub_zero]; field_simp
  have s2 : 2*(q/(1-u))*(1-u) = 2*q := by field_simp
  rw [s1, s2, sub_zero, sub_zero, div_one, div_one]
  linarith

/-- One bin has at least the error of the constant 1. -/
theorem one_bin (hf : ContinuousOn f (Icc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (X : Fin n → ℝ) :
    ∫ x in (0:ℝ)..1, (1 - f x)^2 ≤ cell f X 0 1 := by
  rw [← uIcc_of_le zero_le_one] at hf
  rw [cell, GreedyStuck.bin_eq hf.intervalIntegrable (hf.pow 2).intervalIntegrable,
    GreedyStuck.bin_eq hf.intervalIntegrable (hf.pow 2).intervalIntegrable, h1]
  nlinarith [sq_nonneg (mass X 0 1/(1-0) - 1)]

theorem middle_mass (hf : ContinuousOn f (Icc 0 1)) (hl : ∫ x in (0:ℝ)..1/4, f x = 1/4)
    (hm : ∀ x ∈ Icc (1/4:ℝ) (3/4), f x = 1) {u : ℝ} (hu : u ∈ Icc (1/4:ℝ) (3/4)) :
    ∫ x in (0:ℝ)..u, f x = u := by
  have i1 : IntervalIntegrable f volume 0 (1/4) := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (by norm_num)]; exact hf.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have i2 : IntervalIntegrable f volume (1/4) u := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hu.1]; exact hf.mono (Icc_subset_Icc (by norm_num) (by linarith [hu.2])))
  have : ∫ x in (1/4:ℝ)..u, f x = u - 1/4 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le hu.1] at hx
      exact hm x ⟨hx.1, hx.2.trans hu.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, hl, this]; ring

/-- All candidates of the first bin lie in the middle half. -/
def Middle (M : ℕ) : Set (Cands M) :=
  Set.pi ((Finset.univ : Finset (Fin M)).image fun i => (([] : List Bool), i))
    fun _ => Icc (1/4) (3/4)

theorem middle_meas : MeasurableSet (Middle M) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Icc

theorem middle_prob : candLaw M (Middle M) = 2⁻¹^M := by
  classical
  unfold candLaw Middle
  rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Icc, Finset.prod_const,
    Finset.card_image_of_injective _ (Prod.mk_right_injective _), Finset.card_univ,
    Fintype.card_fin, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num)), Real.volume_Icc]
  congr 1
  rw [show (3/4-1/4:ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The target of Proposition D: f is a continuous density on [0,1], equal to one on the middle
half and not everywhere, and each outer quarter has mass 1/4. -/
structure FlatMiddle (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  left : ∫ x in (0:ℝ)..1/4, f x = 1/4
  middle : ∀ x ∈ Icc (1/4:ℝ) (3/4), f x = 1
  right : ∫ x in (3/4:ℝ)..1, f x = 1/4
  uneven : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1

theorem FlatMiddle.total (h : FlatMiddle f) : ∫ x in (0:ℝ)..1, f x = 1 := by
  have hc := h.cont
  have hs := middle_mass hc h.left h.middle (u := 3/4) ⟨by norm_num, le_rfl⟩
  have i1 : IntervalIntegrable f volume 0 (3/4) := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (by norm_num)]; exact hc.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have i2 : IntervalIntegrable f volume (3/4) 1 := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (by norm_num)]; exact hc.mono (Icc_subset_Icc (by norm_num) le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, hs, h.right]; norm_num

/-- If the first candidates all lie in the middle half, the bin [0,1] is never cut. -/
theorem stuck (h : FlatMiddle f) {V : Cands M} (hV : V ∈ Middle M) (X : Fin n → ℝ) (d : ℕ) :
    greedy f X V d 0 1 [] = cell f X 0 1 := by
  cases d with
  | zero => rfl
  | succ d =>
    refine dite_eq_right ?_
    rintro ⟨i, hi, -⟩
    have hp : place V 0 1 [] i ∈ Icc (1/4:ℝ) (3/4) := by
      have := hV ([], i) (by simp)
      simpa [place] using this
    exact absurd hi (not_lt.mpr (useless h.cont h.total ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (middle_mass h.cont h.left h.middle hp) X))

theorem sample_prob (h : FlatMiddle f) (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
  have : IsProbabilityMeasure (densLaw f) := ⟨by
    have hs : ContinuousOn f (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact h.cont
    have hi := hs.intervalIntegrable (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
    rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun x hx => h.nonneg x ⟨hx.1.le, hx.2⟩)),
      ← intervalIntegral.integral_of_le zero_le_one, h.total, ENNReal.ofReal_one]⟩
  infer_instance

theorem FlatMiddle.gap (h : FlatMiddle f) : 0 < ∫ x in (0:ℝ)..1, (1 - f x)^2 := by
  obtain ⟨y, hy, hne⟩ := h.uneven
  exact intervalIntegral.integral_pos one_pos ((continuousOn_const.sub h.cont).pow 2)
    (fun x _ => sq_nonneg _) ⟨y, hy, by have := sub_ne_zero.mpr (Ne.symm hne); positivity⟩

/-- **With M random candidates greedy splitting can stick** (Proposition D of
oracle/notes/random-candidates-samples.md). For every sample size, with probability at least
2^(-M), greedy splitting from one bin stops at once whatever the sample is. So n^(2/3) times its
mean loss tends to infinity. The mean is a lower integral, so no measurability is needed. -/
theorem flat_middle_sticks (h : FlatMiddle f) (M : ℕ) :
    2⁻¹^M ≤ candLaw M {V | ∀ (n : ℕ) (X : Fin n → ℝ) (d : ℕ),
      greedy f X V d 0 1 [] = cell f X 0 1} ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ p, ENNReal.ofReal (finalLoss f p.1 p.2) ∂(sampleLaw f n).prod (candLaw M)) atTop (𝓝 ∞) := by
  refine ⟨middle_prob.symm.trans_le (measure_mono fun V hV n X d => stuck h hV X d), ?_⟩
  set D := ∫ x in (0:ℝ)..1, (1 - f x)^2
  have hD : 0 < D := h.gap
  have low (n : ℕ) : ENNReal.ofReal D * 2⁻¹^M ≤
      ∫⁻ p, ENNReal.ofReal (finalLoss f p.1 p.2) ∂(sampleLaw f n).prod (candLaw M) := by
    have := sample_prob h n
    have hS : MeasurableSet ((univ : Set (Fin n → ℝ)) ×ˢ Middle M) :=
      MeasurableSet.univ.prod middle_meas
    calc _ = ∫⁻ p, ((univ : Set (Fin n → ℝ)) ×ˢ Middle M).indicator (fun _ => ENNReal.ofReal D) p
          ∂(sampleLaw f n).prod (candLaw M) := by
          rw [lintegral_indicator hS, setLIntegral_const, Measure.prod_prod, measure_univ, one_mul,
            middle_prob]
      _ ≤ _ := lintegral_mono fun p => by
          by_cases hp : p ∈ (univ : Set (Fin n → ℝ)) ×ˢ Middle M
          swap
          · rw [indicator_of_notMem hp]; exact zero_le
          rw [indicator_of_mem hp]
          refine ENNReal.ofReal_le_ofReal ?_
          have : finalLoss f p.1 p.2 = cell f p.1 0 1 := by
            unfold finalLoss
            simp only [stuck h hp.2]
            exact ciInf_const
          rw [this]
          exact one_bin h.cont h.total p.1
  have hc : ENNReal.ofReal D * 2⁻¹^M ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_pos.mpr hD).ne' (pow_ne_zero _ ?_)
    simp
  have grow : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hlim := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal D * 2⁻¹^M) grow (Or.inl (by simp))
  rw [ENNReal.top_mul hc] at hlim
  exact tendsto_nhds_top_mono' hlim fun n => mul_le_mul_right (low n) _

end GreedyCandidates
