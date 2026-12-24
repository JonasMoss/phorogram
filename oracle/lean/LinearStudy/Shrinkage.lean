import LinearStudy.PilotChoice

/-! # A reversal entirely on the grid

A fixed reference histogram has right probability 9/16. Mixing it
with empirical counts gives an ordinary linear shrinkage estimator.
The tuning that minimizes MISE differs from one that recovers the
samplewise histogram oracle. -/
open MeasureTheory Set OracleCount OracleCount.GeneralPilot
noncomputable section
namespace LinearStudy.Shrinkage
open PilotChoice

def contrast (t d : ℝ) := (1-t)/8 + t*d

def pick (t d : ℝ) :=
  if (d - contrast t d)^2 < (0 - contrast t d)^2 then d else 0

theorem valid {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : Sample) :
    |contrast t (D X)| ≤ 1 := by
  unfold contrast
  have h := abs_le.mp (D_bounds X)
  exact abs_le.mpr ⟨by nlinarith [ht.1,ht.2,h.1], by nlinarith [ht.1,ht.2,h.2]⟩

theorem step_distance (a b : ℝ) : sqDist (step a) (step b) = (a-b)^2 := by
  have e (x : ℝ) : (step a x - step b x)^2 = (a-b)^2 := by
    unfold step side
    split <;> ring
  simp [sqDist, e]

theorem fit (t d : ℝ) :
    sqDist (step (pick t d)) (step (contrast t d)) =
      min (sqDist (step d) (step (contrast t d))) (sqDist (step 0) (step (contrast t d))) := by
  simp only [step_distance, pick]
  split
  · rename_i h; exact (min_eq_left h.le).symm
  · rename_i h; exact (min_eq_right (le_of_not_gt h)).symm

/-- The t = 1/3 decision agrees with the true oracle for every possible count. -/
theorem oracle (d : ℝ) :
    sqDist (step (pick (1/3) d)) f = min (sqDist (step d) f) (sqDist (step 0) f) := by
  unfold pick
  split
  · rename_i h; unfold contrast at h; simp only [step_loss]; exact (min_eq_left (by linarith)).symm
  · rename_i h; unfold contrast at h; simp only [step_loss]; exact (min_eq_right (by linarith)).symm

theorem pilot_mise (t : ℝ) :
    risk (fun X => step (contrast t (D X))) = 25/768 + (t-1/4)^2 / 16 := by
  let a := (1-t)/8
  have e (X : Sample) : sqDist (step (contrast t (D X))) f =
      (1/12-a/2+a^2)+(2*a*t-t/2)*D X+t^2*(D X)^2 := by
    rw [step_loss]
    unfold a contrast
    ring
  unfold risk
  simp_rw [e]
  rw [(quadratic _ _ _).2]
  unfold a
  ring

theorem pilot_min {t : ℝ} (ht : t ≠ 1/4) :
    risk (fun X => step (contrast (1/4) (D X))) < risk (fun X => step (contrast t (D X))) := by
  rw [pilot_mise, pilot_mise]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht)]

def right (X : Sample) := Finset.univ.filter fun i => 1/2 < X i

theorem right_prob : (densLaw f).real (Ioi (1/2)) = 5/8 := by
  have := density.prob
  let A := Ioi (1/2:ℝ)
  have he : side = fun x => A.indicator (fun _ => (2:ℝ)) x - 1 := by
    ext x
    simp only [A, side, Set.indicator, mem_Ioi]
    split_ifs <;> linarith
  have h := side_mean
  rw [he, integral_sub ((integrable_const _).indicator measurableSet_Ioi) (integrable_const _),
    integral_indicator_const _ measurableSet_Ioi, integral_const, probReal_univ, smul_eq_mul,
    one_smul] at h
  linarith

theorem binomial (k : ℕ) : MeasurableSet {X | (right X).card = k} ∧
    μ.real {X | (right X).card = k} = (Nat.choose 20 k:ℝ)*(5/8)^k*(3/8)^(20-k) := by
  have := density.prob
  let A := Ioi (1/2:ℝ)
  let C (s : Finset (Fin 20)) (i : Fin 20) := if i ∈ s then A else Aᶜ
  let R (s : Finset (Fin 20)) := Set.univ.pi (C s)
  let S := Finset.univ.powersetCard (α := Fin 20) k
  have eq (X : Sample) (s) : X ∈ R s ↔ right X = s := by
    simp only [R, mem_univ_pi, right, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ s <;> simp [C, h, A]
  have union : {X | (right X).card = k} = ⋃ s ∈ S, R s := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, eq, S, Finset.mem_powersetCard]
    constructor
    · exact fun h => ⟨right X, ⟨Finset.subset_univ _,h⟩, rfl⟩
    · rintro ⟨s,hs,e⟩
      exact e.symm ▸ hs.2
  have hm (s) : MeasurableSet (R s) := by
    refine MeasurableSet.univ_pi fun i => ?_
    unfold C A
    split
    · exact measurableSet_Ioi
    · exact measurableSet_Ioi.compl
  have hd : Set.PairwiseDisjoint (↑S) R := by
    intro s _ u _ h
    rw [Function.onFun, disjoint_left]
    exact fun X hs hu => h (((eq X s).mp hs).symm.trans ((eq X u).mp hu))
  have hl : (densLaw f).real Aᶜ = 3/8 := by
    rw [measureReal_compl measurableSet_Ioi, probReal_univ, right_prob]
    norm_num
  have hp (s) (hs : s ∈ S) : μ.real (R s) = (5/8)^k*(3/8)^(20-k) := by
    unfold R
    rw [measureReal_def, μ, sampleLaw, iidLaw, Measure.pi_pi, ENNReal.toReal_prod,
      ← Finset.prod_mul_prod_compl s]
    have hr (i) (hi : i ∈ s) : (densLaw f (C s i)).toReal = 5/8 := by
      unfold C; rw [ite_eq_left hi]; exact right_prob
    have hc (i) (hi : i ∈ sᶜ) : (densLaw f (C s i)).toReal = 3/8 := by
      unfold C; rw [ite_eq_right (Finset.mem_compl.mp hi)]; exact hl
    rw [Finset.prod_congr rfl hr, Finset.prod_congr rfl hc, Finset.prod_const,
      Finset.prod_const, Finset.card_compl, (Finset.mem_powersetCard.mp hs).2, Fintype.card_fin]
  rw [union, measureReal_biUnion_finset hd (fun s _ => hm s), Finset.sum_congr rfl hp,
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    mul_assoc]
  exact ⟨MeasurableSet.biUnion S.countable_toSet fun s _ => hm s, rfl⟩

def histRisk (t : ℝ) := risk (fun X => step (pick t (D X)))

def excess (t : ℝ) (k : ℕ) : ℝ :=
  let a := pick t (2*k/20-1)
  a^2 - a/2

theorem histogram_mise (t : ℝ) : histRisk t = 1/12 +
    ∑ k ∈ Finset.range 21, (Nat.choose 20 k:ℝ)*(5/8)^k*(3/8)^(20-k)*excess t k := by
  have := density.prob
  let v (k : ℕ) := {X | (right X).card = k}.indicator (fun _ => excess t k)
  have hi (k) : Integrable (v k) μ :=
    (integrable_const _).indicator (binomial k).1
  have hv (k) : (∫ X, v k X ∂μ) = (Nat.choose 20 k:ℝ)*(5/8)^k*(3/8)^(20-k)*excess t k := by
    unfold v
    rw [integral_indicator_const _ (binomial k).1, smul_eq_mul, (binomial k).2]
  have he (X : Sample) : sqDist (step (pick t (D X))) f =
      1/12 + ∑ k ∈ Finset.range 21, v k X := by
    have hx : (right X).card ∈ Finset.range 21 := by
      have h : (right X).card ≤ 20 := by simpa using (right X).card_le_univ
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem _ hx, step_loss]
    · unfold v
      rw [Set.indicator_of_mem (show X ∈ {Y | (right Y).card = (right X).card} from rfl)]
      rw [D_count]
      unfold excess right
      ring
    · intro k _ h
      exact Set.indicator_of_notMem (fun e => h (Eq.symm e)) _
  unfold histRisk risk
  simp_rw [he]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hi k),
    integral_finsetSum _ fun k _ => hi k, integral_const, probReal_univ, one_smul]
  simp_rw [hv]

set_option maxHeartbeats 1000000 in
theorem reversal :
    histRisk (1/4) = 195287596141946119/3458764513820540928 ∧
    histRisk (1/3) = 174592254345071119/3458764513820540928 ∧
    (1118/1000) * histRisk (1/3) < histRisk (1/4) := by
  have ha : Nat.choose 20 11 = 167960 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  have hb : Nat.choose 20 12 = 125970 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  have hc : Nat.choose 20 13 = 77520 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  have hd : Nat.choose 20 14 = 38760 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  rw [histogram_mise,histogram_mise]
  norm_num [Finset.sum_range_succ, excess, pick, contrast, ha,hb,hc,hd]

end LinearStudy.Shrinkage
