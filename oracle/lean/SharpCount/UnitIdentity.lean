module

public import SharpCount.Basic
public import H1Counts.Few

/-! Lemma 5, step 1. The number of up-crossings of a curve is squeezed between two sums of
sign tests, one run forward and one run backward in time. The error is the time that the path
spends very close to the curve. Everything here is deterministic. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε θ κ b : ℝ} {s : Finset ℝ} {D : Set ℝ} {u v v' : ℝ → ℝ}

/-- The up-crossings with weight D as a finite set. -/
theorem unitUps_eq (ε β : ℝ) (s : Finset ℝ) (u : ℝ → ℝ) (D : Set ℝ) :
    unitUps ε β s u D = (s.filter fun t => t ∈ D ∧ preState ε s t - u t ∈ Ioc (-ε) 0 ∧
      (β = 0 ∨ (preState ε s t - u t < -β*ε ∧ β*ε < preState ε s t + ε - u t))).card := by
  rw [unitUps, ← Set.ncard_coe_finset]
  congr 1
  ext t; simp

theorem sum_ind (s : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (∑ t ∈ s, if p t then (1:ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [Finset.sum_boole]

/-- Few margins, many crossings. -/
theorem unitUps_anti {β β' : ℝ} (h : β ≤ β') (hβ : 0 < β') (he : 0 ≤ ε) :
    unitUps ε β' s u D ≤ unitUps ε β s u D := by
  rw [unitUps_eq, unitUps_eq]
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter] at ht ⊢
  obtain ⟨h1, h2, h3, h4⟩ := ht
  refine ⟨h1, h2, h3, Or.inr ?_⟩
  have h5 := mul_le_mul_of_nonneg_right h he
  rcases h4 with h4 | ⟨h4, h6⟩
  · exact absurd h4 hβ.ne'
  · constructor <;> linarith

/-- The compensated sum of 1 - A - A', where A and A' are the sign tests with shift b
before the jump, run forward and backward in time. -/
def edge (ε : ℝ) (s : Finset ℝ) (D : Set ℝ) (b : ℝ) (v v' : ℝ → ℝ) : ℝ :=
  realization ε s (ind D) -
    realization ε s (fun t => ind D t * if b < preState ε s t - v t then 1 else 0) -
    realization ε (reflect s) (fun t => ind D (1-t) *
      if b < preState ε (reflect s) t - v' t then 1 else 0)

/-- The integrand of the compensated sum, in forward time. -/
def edgeFun (ε : ℝ) (s : Finset ℝ) (b : ℝ) (v v' : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - (if b < preState ε s t - v t then 1 else 0) -
    (if b < preState ε s 1 - postState ε s t - v' (1-t) then 1 else 0)

theorem edge_eq (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hD : Weight (ind D))
    (hi : IntervalIntegrable (fun t => if b < preState ε s t - v t then (1:ℝ) else 0) volume 0 1)
    (hi' : IntervalIntegrable (fun t => if b < preState ε (reflect s) t - v' t
      then (1:ℝ) else 0) volume 0 1) :
    edge ε s D b v v' = realization ε s (fun t => ind D t * edgeFun ε s b v v' t) := by
  let A (t : ℝ) : ℝ := if b < preState ε s t - v t then 1 else 0
  let A' (t : ℝ) : ℝ := if b < preState ε (reflect s) (1-t) - v' (1-t) then 1 else 0
  have hA' : realization ε (reflect s) (fun t => ind D (1-t) *
        if b < preState ε (reflect s) t - v' t then 1 else 0) =
      realization ε s (fun t => ind D t * A' t) := by
    rw [← realization_reflect s]
    simp [A']
  have hiA' : IntervalIntegrable A' volume 0 1 := by
    have := hi'.comp_sub_left 1
    simpa [A'] using this.symm
  have hi1 : IntervalIntegrable (ind D) volume 0 1 := by
    simpa using hD.integrable (H := fun _ => 1) intervalIntegrable_const
  unfold edge
  rw [hA']
  change realization ε s (ind D) - realization ε s (fun t => ind D t * A t) - _ = _
  rw [← realization_sub hi1 (hD.integrable hi),
    ← realization_sub (hi1.sub (hD.integrable hi)) (hD.integrable hiA')]
  congr 1; funext t
  simp only [A', edgeFun, preState_reflect hs t]
  ring

/-- Between jumps the integrand vanishes unless the path is near the curve. -/
theorem edgeFun_time {r : ℝ}
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ κ)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ κ)
    (h1 : κ + b ≤ r) (h2 : κ - b ≤ r)
    (hi : IntervalIntegrable (fun t => ind D t * edgeFun ε s b v v' t) volume 0 1)
    (hu : HasEnergyOn u 0 1 1) :
    |∫ t in (0:ℝ)..1, ind D t * edgeFun ε s b v v' t| ≤
      volume.real (timeTubeSet (preState ε s) u r) := by
  rw [← (tubeTime_integral hu ε r s).2]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi.abs
    (tubeTime_integral hu ε r s).1 ?_
  have hn : ∀ᵐ t ∂volume, t ∉ (s : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet s).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hn] with t ht hts
  have hp : postState ε s t = preState ε s t := by
    rw [postState_eq, ite_eq_right (by simpa using hts), add_zero]
  have k1 := abs_le.mp (hv t ht)
  have k2 := abs_le.mp (hv' (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [show 1 - (1-t) = t by ring] at k2
  have hw : |edgeFun ε s b v v' t| ≤ if |preState ε s t - u t| ≤ r then 1 else 0 := by
    unfold edgeFun
    rw [hp]
    split_ifs with h3 h4 h5 h5 h4 h5 h5 <;> norm_num <;> refine absurd ?_ h5 <;>
      rw [abs_le] <;> constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  rw [abs_mul, abs_of_nonneg (ind_nonneg D t)]
  by_cases h : t ∈ D
  · simpa [ind, h] using hw
  · simp only [ind, indicator_of_notMem h, zero_mul]; split <;> norm_num

/-- A lower shift counts at most the robust up-crossings. -/
theorem edge_sum_le (he : 0 < ε) (hθ : 0 < θ) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ κ)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ κ)
    (hb : b + κ < -θ*ε) :
    (∑ t ∈ s, ind D t * edgeFun ε s b v v' t) ≤ unitUps ε θ s u D := by
  rw [unitUps_eq, ← sum_ind]
  refine Finset.sum_le_sum fun t ht => ?_
  have hm := Ico_subset_Icc_self (hs t ht)
  have k1 := abs_le.mp (hv t hm)
  have k2 := abs_le.mp (hv' (1-t) ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  rw [show 1 - (1-t) = t by ring] at k2
  have h0 : 0 < θ*ε := by positivity
  by_cases h : t ∈ D
  · simp only [ind, indicator_of_mem h, Pi.one_apply, one_mul, edgeFun, h, true_and]
    rw [postState_eq, ite_eq_left ht]
    split_ifs with h3 h4 h5 h5 h4 h5 h5 <;> norm_num
    refine absurd ⟨⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩ h5 <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · simp [ind, h]

/-- An upper shift counts at least all up-crossings. -/
theorem le_edge_sum (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ κ)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ κ)
    (he : 0 < ε) (hb : κ ≤ b) :
    (unitUps ε 0 s u D : ℝ) ≤ ∑ t ∈ s, ind D t * edgeFun ε s b v v' t := by
  rw [unitUps_eq, ← sum_ind]
  refine Finset.sum_le_sum fun t ht => ?_
  have hm := Ico_subset_Icc_self (hs t ht)
  have k1 := abs_le.mp (hv t hm)
  have k2 := abs_le.mp (hv' (1-t) ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  rw [show 1 - (1-t) = t by ring] at k2
  by_cases h : t ∈ D
  · simp only [ind, indicator_of_mem h, Pi.one_apply, one_mul, edgeFun, h, true_and]
    rw [postState_eq, ite_eq_left ht]
    split_ifs with h3 h4 h5 h5 h4 h5 h5 <;> norm_num <;>
      first
      | exact absurd h3.1.1 (by linarith [k1.1, k1.2, k2.1, k2.2])
      | exact absurd h3.1.2 (by linarith [k1.1, k1.2, k2.1, k2.2])
      | linarith [k1.1, k1.2, k2.1, k2.2]
  · simp [ind, h]

/-- The two-sided comparison (3.2) with rounding. The shifts are θε/4 and -2θε. -/
theorem ups_sandwich (he : 0 < ε) (hθ : 0 < θ) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hD : Weight (ind D)) (hu : HasEnergyOn u 0 1 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ θ*ε/4)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ θ*ε/4)
    (hi : ∀ b, IntervalIntegrable (fun t => if b < preState ε s t - v t then (1:ℝ) else 0)
      volume 0 1)
    (hi' : ∀ b, IntervalIntegrable (fun t => if b < preState ε (reflect s) t - v' t
      then (1:ℝ) else 0) volume 0 1) :
    edge ε s D (-(2*θ*ε)) v v' - volume.real (timeTubeSet (preState ε s) u (3*θ*ε)) / ε ≤
        ε * unitUps ε θ s u D ∧
      ε * unitUps ε 0 s u D ≤ edge ε s D (θ*ε/4) v v' +
        volume.real (timeTubeSet (preState ε s) u (3*θ*ε)) / ε := by
  have h0 : 0 < θ*ε := by positivity
  have hii (b : ℝ) : IntervalIntegrable (fun t => ind D t * edgeFun ε s b v v' t) volume 0 1 := by
    refine hD.integrable ((intervalIntegrable_const.sub (hi b)).sub ?_)
    have := ((hi' b).comp_sub_left 1).symm
    simpa [preState_reflect hs] using this
  have key (b : ℝ) (h1 : θ*ε/4 + b ≤ 3*θ*ε) (h2 : θ*ε/4 - b ≤ 3*θ*ε) :
      |ε * (∑ t ∈ s, ind D t * edgeFun ε s b v v' t) - edge ε s D b v v'| ≤
        volume.real (timeTubeSet (preState ε s) u (3*θ*ε)) / ε := by
    rw [edge_eq hs hD (hi b) (hi' b), realization, sub_sub_cancel, abs_div, abs_of_pos he]
    exact div_le_div_of_nonneg_right (edgeFun_time hv hv' h1 h2 (hii b) hu) he.le
  constructor
  · have h1 := abs_le.mp (key (-(2*θ*ε)) (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left (edge_sum_le (D := D) (b := -(2*θ*ε)) he hθ hs hv hv'
      (by linarith)) he.le
    linarith [h1.2]
  · have h1 := abs_le.mp (key (θ*ε/4) (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left (le_edge_sum (D := D) hs hv hv' he
      (le_refl (θ*ε/4))) he.le
    linarith [h1.1]

end OracleCount.SharpCount
