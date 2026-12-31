module

public import WeakTrend.ShapeLimit
public import GridGeneral.GridChain
import Mathlib.Tactic

/-! # On a coarse grid the oracle uses one bin

Cuts may only be placed at multiples of 1/G, and n divides G. If |b|KG ≤ 4, then no histogram on this
grid is closer to 1 + b h than the constant 1, for any sample (`grid_one`). So the oracle has the
loss b²∫h², and knowing h is worth nothing (`grid_risk`). -/

open MeasureTheory Set Finset OracleCount.GeneralPilot OracleCount.SharpRisk
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n G : ℕ} {b K : ℝ} {h : ℝ → ℝ} {X : Fin n → ℝ} {B : Bins}

/-- Two disjoint bins cannot pay for a unit of mass moved from one to the other. -/
theorem pair_price (hh : Shape K h) {c : ℝ} (hc : |c| * K ≤ 4) {l r l' r' : ℝ} (h0 : 0 ≤ l)
    (h1 : l < r) (h2 : r ≤ l') (h3 : l' < r') (h4 : r' ≤ 1) :
    2*|c * (avg h l' r' - avg h l r)| ≤ 1/(r-l) + 1/(r'-l') := by
  have a1 := avg_lip hh.cont hh.lip h1 h3 h2
  rw [abs_sub_comm] at a1
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h3
  have a2 : 2*|c * (avg h l' r' - avg h l r)| ≤ 8*((l'+r')/2 - (l+r)/2) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left a1 (abs_nonneg c)
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (l'+r')/2 - (l+r)/2 by linarith)
    linarith
  refine a2.trans ?_
  have a3 : (l'+r')/2 - (l+r)/2 ≤ 1 - ((r-l)+(r'-l'))/2 := by linarith
  have a4 : 8*(1 - ((r-l)+(r'-l'))/2) ≤ 1/(r-l) + 1/(r'-l') := by
    set u := r-l
    set v := r'-l'
    rw [div_add_div _ _ p1.ne' p2.ne', le_div_iff₀ (mul_pos p1 p2)]
    have h5 : 4*(u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg (u-v)]
    have h6 : 8*(1-(u+v)/2)*(u+v) ≤ 4 := by nlinarith [sq_nonneg (u+v-1)]
    rcases le_total (1-(u+v)/2) 0 with h7 | h7
    · have := mul_nonneg (neg_nonneg.mpr h7) (mul_pos p1 p2).le
      linarith
    · have h8 := mul_le_mul_of_nonneg_left h5 h7
      have h9 := mul_le_mul_of_nonneg_right h6 (add_pos p1 p2).le
      nlinarith
  linarith

/-- Units of mass j_e with sum zero: the gain is never positive. -/
theorem no_gain {ι : Type*} (s : Finset ι) (j : ι → ℤ) (a w : ι → ℝ) (hw : ∀ e ∈ s, 0 < w e)
    (h0 : ∑ e ∈ s, (j e:ℝ) = 0)
    (hp : ∀ e ∈ s, ∀ d ∈ s, e ≠ d → 2*|a e - a d| ≤ 1/w e + 1/w d) :
    2*∑ e ∈ s, j e * a e ≤ ∑ e ∈ s, (j e:ℝ)^2/w e := by
  let p (e : ι) : ℝ := max (j e:ℝ) 0
  let q (e : ι) : ℝ := max (-(j e:ℝ)) 0
  have hpq (e : ι) : (j e:ℝ) = p e - q e := by
    simp only [p, q]
    rcases le_total (j e:ℝ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have p0 (e : ι) : 0 ≤ p e := le_max_right _ _
  have q0 (e : ι) : 0 ≤ q e := le_max_right _ _
  have hself (e : ι) : p e * q e = 0 := by
    simp only [p, q]
    rcases le_total (j e:ℝ) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (show -(j e:ℝ) ≤ 0 by linarith), mul_zero]
  have hsq (e : ι) : p e + q e ≤ (j e:ℝ)^2 := by
    have h1 : p e + q e = |(j e:ℝ)| := by
      simp only [p, q]
      rcases le_total (j e:ℝ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    rw [h1, ← Int.cast_abs, ← sq_abs (j e:ℝ), ← Int.cast_abs]
    have h2 : |j e| ≤ |j e|^2 := by
      rcases eq_or_ne (j e) 0 with h | h
      · simp [h]
      · have := Int.one_le_abs h; nlinarith
    exact_mod_cast h2
  set N := ∑ e ∈ s, p e with hN
  have hNq : ∑ e ∈ s, q e = N := by
    have h1 : ∑ e ∈ s, (j e:ℝ) = N - ∑ e ∈ s, q e := by
      rw [hN, ← sum_sub_distrib]; exact sum_congr rfl fun e _ => hpq e
    linarith
  have hN0 : 0 ≤ N := sum_nonneg fun e _ => p0 e
  have key : 0 ≤ ∑ e ∈ s, ∑ d ∈ s, p e * q d * (1/w e + 1/w d - 2*(a e - a d)) := by
    refine sum_nonneg fun e he => sum_nonneg fun d hd => ?_
    rcases eq_or_ne e d with rfl | hne
    · rw [hself, zero_mul]
    · refine mul_nonneg (mul_nonneg (p0 e) (q0 d)) ?_
      linarith [hp e he d hd hne, le_abs_self (a e - a d)]
  have e1 : ∑ e ∈ s, ∑ d ∈ s, p e * q d * (1/w e + 1/w d - 2*(a e - a d)) =
      N * (∑ e ∈ s, (p e + q e)/w e - 2*∑ e ∈ s, j e * a e) := by
    have e2 : ∀ e ∈ s, ∑ d ∈ s, p e * q d * (1/w e + 1/w d - 2*(a e - a d)) =
        N * (p e * (1/w e - 2*a e)) + p e * ∑ d ∈ s, q d * (1/w d + 2*a d) := by
      intro e _
      rw [← hNq, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [sum_congr rfl e2, sum_add_distrib, ← mul_sum, ← sum_mul, ← hN, ← mul_add,
      ← sum_add_distrib, mul_sum (a := (2:ℝ)), ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun e _ => by rw [hpq e]; ring
  rw [e1] at key
  rcases hN0.eq_or_lt with h | h
  · have hp' := (sum_eq_zero_iff_of_nonneg fun e _ => p0 e).mp h.symm
    have hq' := (sum_eq_zero_iff_of_nonneg fun e _ => q0 e).mp (hNq.trans h.symm)
    have hj : ∀ e ∈ s, (j e:ℝ) = 0 := fun e he => by rw [hpq e, hp' e he, hq' e he, sub_zero]
    rw [sum_eq_zero fun e he => by rw [hj e he, zero_mul], mul_zero]
    exact sum_nonneg fun e he => div_nonneg (sq_nonneg _) (hw e he).le
  · have h1 := nonneg_of_mul_nonneg_right key h
    have h2 : ∑ e ∈ s, (p e + q e)/w e ≤ ∑ e ∈ s, (j e:ℝ)^2/w e :=
      sum_le_sum fun e he => div_le_div_of_nonneg_right (hsq e) (hw e he).le
    linarith

/-- The masses of the bins add up to one. -/
theorem mass_sum {allowed : ℝ → Prop} (hB : PartitionOn allowed B) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) : ∑ e ∈ B, sampleMass X e.1 e.2 = 1 := by
  have h1 : ∀ i, ∑ e ∈ B, (if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0) = 1 := by
    intro i
    obtain ⟨d, hd, h2⟩ := hB.covers (X i) (Set.Ioo_subset_Ico_self (hX i))
    rw [sum_eq_single d, ite_eq_left (show d.1 ≤ X i ∧ X i < d.2 from h2)]
    · intro e he hne
      refine ite_eq_right fun h3 => ?_
      rcases hB.sep e he d hd with h | h | h
      · exact hne h
      · linarith [h3.2, h2.1]
      · linarith [h3.1, h2.2]
    · exact fun h => absurd hd h
  simp only [sampleMass]
  rw [← sum_div, sum_comm, sum_congr rfl fun i _ => h1 i]
  have : (n:ℝ) ≠ 0 := by positivity
  simp [this]

/-- **On a coarse grid no histogram beats one bin.** This holds for every sample. -/
theorem grid_one (hh : Shape K h) (hn : 0 < n) (hG : 0 < G) (hd : n ∣ G) (hc : |b| * K * G ≤ 4)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) (hB : PartitionOn (OnGrid G) B) :
    b^2 * power h ≤ histLoss (tilt h b) X B := by
  have hG0 : (0:ℝ) < G := by exact_mod_cast hG
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : Continuous fun x => h x^2 := hh.cont.pow 2
  -- G times the excess mass of a bin is an integer
  have hj (e : ℝ × ℝ) : ∃ k : ℤ, e ∈ B → (k:ℝ) = G*(sampleMass X e.1 e.2 - (e.2-e.1)) := by
    by_cases he : e ∈ B
    · obtain ⟨⟨u, _, hu⟩, v, _, hv⟩ := hB.knots e he
      obtain ⟨m, hm⟩ := hd
      refine ⟨(m:ℤ)*(univ.filter fun i => X i ∈ Set.Ico e.1 e.2).card - ((v:ℤ)-u), fun _ => ?_⟩
      have hm' : (G:ℝ) = n*m := by exact_mod_cast hm
      rw [sampleMass_card, hu, hv]
      push_cast
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hG0.ne', mul_div_cancel₀ _ hG0.ne', hm']
      field_simp
    · exact ⟨0, fun h => absurd h he⟩
  choose j hj using hj
  have hlen (e) (he : e ∈ B) : 0 < e.2 - e.1 := sub_pos.mpr (hB.proper e he).2.1
  have tot1 : ∑ e ∈ B, (e.2-e.1) = 1 := by
    have h1 := pieces_int hB (g := fun _ => (1:ℝ)) continuous_const le_rfl zero_lt_one le_rfl
    rw [← sum_pieces hB] at h1
    simpa using h1.symm
  have tot2 : ∑ e ∈ B, ∫ x in e.1..e.2, h x^2 = power h := by
    rw [power, pieces_int hB h2 le_rfl zero_lt_one le_rfl, ← sum_pieces hB]
  have hs : ∑ e ∈ B, (j e:ℝ) = 0 := by
    rw [sum_congr rfl fun e he => hj e he, ← mul_sum, sum_sub_distrib, mass_sum hB hn hX, tot1,
      sub_self, mul_zero]
  have key := no_gain B j (fun e => b*G*avg h e.1 e.2) (fun e => e.2-e.1) hlen hs
    fun e he d hd hne => by
      have p := hB.proper e he
      have p' := hB.proper d hd
      have hc' : |b*G| * K ≤ 4 := by rw [abs_mul, Nat.abs_cast]; linarith
      have e1 : b*G*avg h e.1 e.2 - b*G*avg h d.1 d.2 = b*G*(avg h e.1 e.2 - avg h d.1 d.2) := by ring
      simp only [e1]
      rcases hB.sep e he d hd with h3 | h3 | h3
      · exact absurd h3 hne
      · rw [abs_mul, abs_sub_comm, ← abs_mul]
        exact pair_price hh hc' p.1 p.2.1 h3 p'.2.1 p'.2.2
      · rw [add_comm]; exact pair_price hh hc' p'.1 p'.2.1 h3 p.2.1 p.2.2
  have hbin (e) (he : e ∈ B) : binLossOf (tilt h b) X e.1 e.2 = b^2*(∫ x in e.1..e.2, h x^2) +
      ((j e:ℝ)^2/(e.2-e.1) - 2*(j e*(b*G*avg h e.1 e.2)))/(G:ℝ)^2 := by
    have p := (hB.proper e he).2.1
    have p0 := (hlen e he).ne'
    have e3 : tcdf h b e.2 - tcdf h b e.1 = (e.2-e.1) + b * ∫ x in e.1..e.2, h x := by
      rw [← tilt_int hh]
      unfold tilt
      rw [intervalIntegral.integral_add (by simp)
        (by have := hh.cont; apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul]
      simp
    rw [tilt_bin hh p, spread_formula hh.cont p, hj e he, avg, e3]
    field_simp; ring
  rw [hB.histLoss_cont X (tilt_cont hh b), lossOf, sum_congr rfl hbin, sum_add_distrib, ← mul_sum,
    tot2, ← sum_div, sum_sub_distrib, ← mul_sum]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr key) (sq_nonneg _))

/-- The loss of the grid oracle is the loss of one bin. -/
theorem gridLoss_one_bin (hh : Shape K h) (hn : 0 < n) (hG : 0 < G) (hd : n ∣ G)
    (hc : |b| * K * G ≤ 4) (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) :
    gridLoss (tilt h b) X G = b^2 * power h := by
  have hP := unit_partition hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr hP⟩⟩
  refine le_antisymm ((gridLoss_le _ X hP).trans_eq ?_)
    (le_ciInf fun C => grid_one hh hn hG hd hc hX (mem_gridPartitions.mp C.2))
  rw [hP.histLoss_cont X (tilt_cont hh b), lossOf, sum_singleton, binLossOf, sampleHeight,
    sampleMass_unit X hn hX, ← tilt_sq h b]
  norm_num

/-- **The grid oracle has the risk of one bin.** So knowing the density is worth nothing. -/
theorem grid_risk (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (hG : 0 < G) (hd : n ∣ G)
    (hc : |b| * K * G ≤ 4) :
    ∫ X, gridLoss (tilt h b) X G ∂sampleLaw (tilt h b) n = b^2 * power h := by
  have := (tilt_h1 hh hb).prob
  rw [integral_congr_ae (g := fun _ => b^2 * power h)]
  · simp
  · filter_upwards [h1_inside (tilt_h1 hh hb) n] with X hX
    exact gridLoss_one_bin hh hn hG hd hc hX

end OracleCount.WeakTrend
