module

public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! # Pinned block values with a price per bin

The pinned value of a block is the least cost of a partition of the block, where each bin has the
extra price t. The block ends are knots. The value depends on the observations in the block only,
and on the regular event it is at most (4+t) times the bound of `concentrate`. So the sum of the
values is close to a number. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {f g : ℝ → ℝ} {t a b v q y : ℝ} {n : ℕ} {w : Batch} {P : Bins}

/-- The pinned value of [a,b): the least cost of a partition with the price t for each bin. -/
def pinVal (f : ℝ → ℝ) (n : ℕ) (t a b : ℝ) (w : Batch) : ℝ :=
  ⨅ P : {P : Bins // PartOn a b P}, ∑ e ∈ P.1, (binCost f n w e + t)

/-- The pinned value of the block J at sample size n. -/
def pinBlock (f : ℝ → ℝ) (t : ℝ) (n J : ℕ) (w : Batch) : ℝ :=
  pinVal (ext f) n t (ends n J) (ends n (J+1)) w

theorem pin_sum_nonneg (f : ℝ → ℝ) (n : ℕ) (ht : 0 ≤ t) (w : Batch) (hP : PartOn a b P) :
    0 ≤ ∑ e ∈ P, (binCost f n w e + t) :=
  Finset.sum_nonneg fun e he => add_nonneg (binCost_nonneg f n w (hP.proper e he).2.1.le) ht

theorem pinVal_bdd (f : ℝ → ℝ) (n : ℕ) (ht : 0 ≤ t) (a b : ℝ) (w : Batch) :
    BddBelow (range fun P : {P : Bins // PartOn a b P} => ∑ e ∈ P.1, (binCost f n w e + t)) :=
  ⟨0, by rintro _ ⟨P, rfl⟩; exact pin_sum_nonneg f n ht w P.2⟩

theorem pinVal_nonneg (f : ℝ → ℝ) (n : ℕ) (ht : 0 ≤ t) (hab : a < b) (w : Batch) :
    0 ≤ pinVal f n t a b w := by
  have : Nonempty {P : Bins // PartOn a b P} := ⟨⟨_, .single hab⟩⟩
  exact le_ciInf fun P => pin_sum_nonneg f n ht w P.2

theorem pinVal_le (f : ℝ → ℝ) (n : ℕ) (ht : 0 ≤ t) (w : Batch) (hP : PartOn a b P) :
    pinVal f n t a b w ≤ ∑ e ∈ P, (binCost f n w e + t) :=
  ciInf_le (pinVal_bdd f n ht a b w) ⟨P, hP⟩

/-! ### Measurability -/

/-- A partition can be moved to the left. Its cost changes little. -/
theorem pin_shift (hf : Continuous f) (hn : 0 < n) (hab : a < b) (hP : PartOn a b P)
    (hy : ∑ e ∈ P, (binCost f n w e + t) < y) : ∀ᶠ G : ℕ in atTop,
      PartOn a b (move (ratShift a b G) P) ∧
        ∑ e ∈ move (ratShift a b G) P, (binCost f n w e + t) < y := by
  classical
  have h := ratShift_left a b
  have hle (x : ℝ) : ∀ᶠ G : ℕ in atTop, ratShift a b G x ≤ x := h.le.mono fun i hi => hi x
  let S : Finset ℝ := insert a (insert b (knotSet P))
  have ma : a ∈ (S : Set ℝ) := by simp [S]
  have mb : b ∈ (S : Set ℝ) := by simp [S]
  have mk : ∀ x ∈ knotSet P, x ∈ (S : Set ℝ) := fun x hx => by simp [S, hx]
  have hcost : Tendsto (fun G : ℕ => ∑ e ∈ P,
      (binCost f n w (ratShift a b G e.1, ratShift a b G e.2) + t)) atTop
      (𝓝 (∑ e ∈ P, (binCost f n w e + t))) := by
    refine tendsto_finsetSum _ fun e he => Tendsto.add_const _ ?_
    have hlt := (hP.proper e he).2.1
    exact binCost_tendsto hf hn w (h.lim _) (h.lim _) (hle _) (hle _)
      (((h.lim e.1).eventually_lt (h.lim e.2) hlt).mono fun i hi => hi.le) hlt
  filter_upwards [h.mono_on S, hcost.eventually_lt_const hy] with G h1 h2
  refine ⟨?_, ?_⟩
  · have := hP.move hab.le h1 ma mb mk
    rwa [h.left, h.right] at this
  · rw [move, Finset.sum_image (move_inj (h1.mono mk))]
    exact h2

/-- Partitions with knots in a countable set. -/
def pinRatBins (a b : ℝ) : Set Bins :=
  open Classical in
  range fun p : Finset (ratKnots a b × ratKnots a b) => p.image fun e => ((e.1:ℝ), (e.2:ℝ))

theorem pinRatBins_countable (a b : ℝ) : (pinRatBins a b).Countable := by
  have := (ratKnots_countable a b).to_subtype
  exact countable_range _

theorem move_mem (a b : ℝ) (G : ℕ) (P : Bins) : move (ratShift a b G) P ∈ pinRatBins a b := by
  classical
  let ρ (x : ℝ) : ratKnots a b := ⟨ratShift a b G x, ratShift_mem a b G x⟩
  refine ⟨P.image fun e => (ρ e.1, ρ e.2), ?_⟩
  simp only [move, Finset.image_image, ρ]
  rfl

/-- Countably many partitions are enough. -/
theorem pinVal_lt (hf : Continuous f) (hn : 0 < n) (ht : 0 ≤ t) (hab : a < b) :
    pinVal f n t a b w < y ↔
      ∃ P ∈ pinRatBins a b, PartOn a b P ∧ ∑ e ∈ P, (binCost f n w e + t) < y := by
  constructor
  · intro h
    have : Nonempty {P : Bins // PartOn a b P} := ⟨⟨_, .single hab⟩⟩
    obtain ⟨⟨P, hP⟩, h1⟩ := (ciInf_lt_iff (pinVal_bdd f n ht a b w)).mp h
    obtain ⟨G, h2⟩ := (pin_shift hf hn hab hP h1).exists
    exact ⟨_, move_mem a b G P, h2⟩
  · rintro ⟨P, -, hP, h⟩
    exact (pinVal_le f n ht w hP).trans_lt h

/-- **Step 1.** The pinned value is a function of the observations in the block. -/
theorem pinVal_measurable (hf : Continuous f) (hn : 0 < n) (ht : 0 ≤ t) (hab : a < b) :
    Measurable[AlmostSure.regionField a b] (pinVal f n t a b) := by
  let _ : MeasurableSpace Batch := AlmostSure.regionField a b
  refine measurable_of_Iio fun y => ?_
  have h : pinVal f n t a b ⁻¹' Iio y = ⋃ P ∈ pinRatBins a b,
      {w | PartOn a b P ∧ ∑ e ∈ P, (binCost f n w e + t) < y} := by
    ext w
    simp only [mem_preimage, mem_Iio, pinVal_lt hf hn ht hab, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [h]
  refine .biUnion (pinRatBins_countable a b) fun P _ => ?_
  by_cases hP : PartOn a b P
  · simp only [hP, true_and]
    refine measurableSet_lt (Finset.measurable_sum _ fun e he => ?_) measurable_const
    exact (binCost_measurable (W := id) (fun l r hl hr => cnt_region hl hr) f n
      (hP.proper e he).1 (hP.proper e he).2.2).add_const t
  · simp only [hP, false_and]
    exact .empty

/-- Step 1 for the blocks, in the form of `concentrate`. -/
theorem pinBlock_measurable (h : H1Density f) (ht : 0 ≤ t) : ∀ᶠ n in atTop, ∀ J < blockNum n,
    Measurable[AlmostSure.regionField (ends n J) (ends n (J+1))] (pinBlock f t n J) := by
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn J hJ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact pinVal_measurable h.dens.cont hn ht (hz.lt (by positivity) hJ)

/-! ### The bound -/

/-- A bin of length between v and 2v costs little on the regular event. -/
theorem pin_short_cost (h : Dens f g) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w) (ha : 0 ≤ a)
    (hb : b ≤ 1) (h1 : v ≤ b - a) (h2 : b - a ≤ 2*v) :
    binCost f n w (a,b) ≤ q + 4*n*v^2 * ∫ x in a..b, g x ^ 2 := by
  have hab : a ≤ b := by linarith
  have h3 := binCost_le h.cont hn hv hR ha hb h1
  have h4 := freeCost_le h n hab
  have h5 : 0 ≤ ∫ x in a..b, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun x => sq_nonneg (g x)
  have h6 : (b-a)^2 ≤ (2*v)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hab) h2 2
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 h5) (n.cast_nonneg (α := ℝ))
  linarith

/-- **Step 2** for one interval. -/
theorem pinVal_bound (h : Dens f g) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : v ≤ b - a) :
    pinVal f n t a b w ≤ (q+t) * ((b-a)/v) + 4*n*v^2 * ∫ x in a..b, g x ^ 2 := by
  have hq := hR.nonneg hn (by linarith)
  obtain ⟨P, p1, p2, p3⟩ := exists_regular hv hab
  refine (pinVal_le f n ht w p1).trans ?_
  have h1 : ∀ e ∈ P, binCost f n w e + t ≤ (q+t) + 4*n*v^2 * ∫ x in e.1..e.2, g x ^ 2 := by
    intro e he
    have hp := p1.proper e he
    linarith [pin_short_cost h hn hv hR (ha.trans hp.1) (hp.2.2.trans hb) (p2 e he).1 (p2 e he).2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_comm (q+t),
    p1.sum_integral (by linarith) (h.sq a b)]
  exact add_le_add (mul_le_mul_of_nonneg_right p3 (by linarith)) le_rfl

/-- Step 2 for the blocks, in the form of `concentrate`. -/
theorem pinBlock_sure (h : H1Density f) (ht : 0 ≤ t) : Sure f fun n X => ∀ J < blockNum n,
    |pinBlock f t n J (draw n X)| ≤ (4+t) * AlmostSure.blockBound f n J := by
  refine (reg_sample h).mono ?_
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X hR J hJ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  have hv4 : 0 < 4 * (n:ℝ)^(-(1/3):ℝ) := by positivity
  rw [pinBlock, abs_of_nonneg (pinVal_nonneg _ n ht (hz.lt hv4 hJ) _)]
  refine (pinVal_bound h.dens hn hv (RegAt.ext hv.le hR) ht (ends_nonneg n J) (ends_le_one hJ)
    (by linarith [hz.gap J hJ])).trans ?_
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast hz.pos
  have h3 : (∫ x in ends n J..ends n (J+1), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) =
      blockEnergy f n J := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (ends_mono n J.le_succ)] at hx
    rw [indicator_of_mem (⟨(ends_nonneg n J).trans_lt hx.1, hx.2.trans (ends_le_one hJ)⟩ :
      x ∈ Ioc (0:ℝ) 1)]
  have h4 : (ends n (J+1) - ends n J) / (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(1/3:ℝ) / blockNum n := by
    rw [Real.rpow_neg hn'.le]; simp only [ends]; push_cast; field_simp; ring
  rw [h3, h4, mul_assoc 4, mul_sq_third hn]
  have h5 : 0 ≤ (n:ℝ)^(1/3:ℝ) / blockNum n := by positivity
  have h6 : 1 ≤ (n:ℝ)^(1/75:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h7 : 0 ≤ t * (n:ℝ)^(1/3:ℝ) * blockEnergy f n J :=
    mul_nonneg (by positivity) (blockEnergy_nonneg f n J)
  have h8 : (n:ℝ)^(1/75:ℝ) + t ≤ (4+t) * (n:ℝ)^(1/75:ℝ) := by nlinarith
  calc _ ≤ (4+t) * (n:ℝ)^(1/75:ℝ) * ((n:ℝ)^(1/3:ℝ) / blockNum n) +
        (4+t) * (n:ℝ)^(1/3:ℝ) * blockEnergy f n J := by
        linarith [mul_le_mul_of_nonneg_right h8 h5]
    _ = _ := by unfold AlmostSure.blockBound blockEnergy; ring

/-- **Step 3.** The sum of the pinned values is close to a number. -/
theorem pin_concentrate (h : H1Density f) (ht : 0 ≤ t) : ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
    Sure f fun n X => |∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X) - c n| ≤
      ε * (n:ℝ)^(1/3:ℝ) :=
  concentrate h (pinBlock_measurable h ht) (pinBlock_sure h ht)

end OracleCount.Threshold
