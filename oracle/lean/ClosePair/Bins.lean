import ClosePair.Moments
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic

/-! A bound for the score of every histogram with three bins at once. -/
open MeasureTheory Set Filter Finset
noncomputable section
namespace OracleCount.ClosePair
open GeneralPilot FactorFour Penalised
variable {n : ℕ} {f : ℝ → ℝ} {w l r c : ℝ} {X : Fin n → ℝ}

/-- Twice the number of pairs closer than 4 w. -/
def pairs (w : ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, near (4*w) (X i - X j)
def triples (X : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ m ∈ (univ.erase i).erase j, h n (X i - X j) * h n (X i - X m)
/-- Sums over observations and over pairs near the point c. -/
def edge (c : ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, h n (c - X i)
def edges (c : ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, h n (c - X i) * h n (c - X j)

theorem pairs_nonneg (w : ℝ) (X : Fin n → ℝ) : 0 ≤ pairs w X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => near_nonneg _ _
theorem triples_nonneg (X : Fin n → ℝ) : 0 ≤ triples X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (h_nonneg _) (h_nonneg _)
theorem edge_nonneg (c : ℝ) (X : Fin n → ℝ) : 0 ≤ edge c X := sum_nonneg fun _ _ => h_nonneg _
theorem edges_nonneg (c : ℝ) (X : Fin n → ℝ) : 0 ≤ edges c X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h_nonneg _) (h_nonneg _)

/-- The observations in [l,r). -/
def inside (X : Fin n → ℝ) (l r : ℝ) : Finset (Fin n) := univ.filter fun i => X i ∈ Set.Ico l r

theorem h_lower {d ℓ : ℝ} (hd : d ≠ 0) (h1 : |d| ≤ ℓ) (h2 : ℓ ≤ 1/n) : 1/√ℓ ≤ h n d := by
  have h0 := abs_pos.mpr hd
  rw [h, ite_eq_left (h1.trans h2), Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ← one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h0) (Real.sqrt_le_sqrt h1)

theorem h_two {d e ℓ : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (h1 : |d| ≤ ℓ) (h1' : |e| ≤ ℓ)
    (h2 : ℓ ≤ 1/n) : 1/ℓ ≤ h n d * h n e := by
  have hl : 0 < ℓ := (abs_pos.mpr hd).trans_le h1
  have := mul_le_mul (h_lower hd h1 h2) (h_lower he h1' h2) (by positivity) (h_nonneg _)
  rwa [one_div_mul_one_div, Real.mul_self_sqrt hl.le] at this

theorem pair_sum {s : Finset (Fin n)} {g : Fin n → Fin n → ℝ} {b : ℝ} (h0 : ∀ i j, 0 ≤ g i j)
    (hb : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → b ≤ g i j) :
    (#s:ℝ) * ((#s:ℝ)-1) * b ≤ ∑ i, ∑ j ∈ univ.erase i, g i j := by
  have h1 (i) (hi : i ∈ s) : ((#s:ℝ)-1) * b ≤ ∑ j ∈ univ.erase i, g i j := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ s))
      fun j _ _ => h0 i j)
    have := card_nsmul_le_sum (s.erase i) (g i) b fun j hj =>
      hb i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
    rwa [nsmul_eq_mul, cast_card_erase_of_mem hi] at this
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => sum_nonneg fun j _ => h0 i j)
  have := card_nsmul_le_sum s _ _ h1
  rwa [nsmul_eq_mul, ← mul_assoc] at this

theorem triple_sum {s : Finset (Fin n)} {g : Fin n → Fin n → Fin n → ℝ} {b : ℝ}
    (h0 : ∀ i j m, 0 ≤ g i j m)
    (hb : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ s, j ≠ i → m ≠ i → b ≤ g i j m) :
    (#s:ℝ) * ((#s:ℝ)-1) * (((#s:ℝ)-2) * b) ≤
      ∑ i, ∑ j ∈ univ.erase i, ∑ m ∈ (univ.erase i).erase j, g i j m := by
  refine pair_sum (fun i j => sum_nonneg fun m _ => h0 i j m) fun i hi j hj hij => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (erase_subset_erase j (erase_subset_erase i (subset_univ s))) fun m _ _ => h0 i j m)
  have := card_nsmul_le_sum ((s.erase i).erase j) (g i j) b fun m hm =>
    hb i hi j hj m (mem_of_mem_erase (mem_of_mem_erase hm)) hij
      (ne_of_mem_erase (mem_of_mem_erase hm))
  rw [nsmul_eq_mul, cast_card_erase_of_mem (mem_erase.mpr ⟨hij, hj⟩),
    cast_card_erase_of_mem hi] at this
  linarith

theorem inside_dist {i j : Fin n} (hi : i ∈ inside X l r) (hj : j ∈ inside X l r) :
    |X i - X j| < r - l := by
  simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi hj
  rw [abs_lt]; constructor <;> linarith

theorem mass_inside (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r = (#(inside X l r):ℝ)/n :=
  sampleMass_card X l r

/-- Any bin of width at most 1/n. -/
theorem short_bin (hn : 0 < n) (hw : 0 < w) (hX : Function.Injective X) (h1 : w ≤ r-l)
    (h2 : r-l ≤ 1/n) :
    sampleMass X l r^2/(r-l) ≤
      1/(n^2*w) + 3/2*(1/(n^2*w))*pairs w X + 3/2*(1/n^2)*triples X := by
  have hl : 0 < r-l := hw.trans_le h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hA : 0 < 1/((n:ℝ)^2*w) := by positivity
  have hP := mul_nonneg (show 0 ≤ 3/2*(1/((n:ℝ)^2*w)) by positivity) (pairs_nonneg w X)
  have hT := mul_nonneg (show 0 ≤ 3/2*(1/(n:ℝ)^2) by positivity) (triples_nonneg X)
  rw [mass_inside]
  set s := inside X l r with hs
  have e (N : ℝ) : (N/n)^2/(r-l) = N^2*(1/(n^2*(r-l))) := by field_simp
  have hq : 1/((n:ℝ)^2*(r-l)) ≤ 1/(n^2*w) := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hne {i j : Fin n} (h : j ≠ i) : X i - X j ≠ 0 := sub_ne_zero.mpr (hX.ne h.symm)
  rw [e]
  obtain h | h | h | h : #s = 0 ∨ #s = 1 ∨ #s = 2 ∨ 3 ≤ #s := by omega
  · rw [h]; push_cast; linarith
  · rw [h]; push_cast; linarith
  · rw [h]
    rcases lt_or_ge (r-l) (4*w) with h4 | h4
    · have hp : (2:ℝ) ≤ pairs w X := by
        have := pair_sum (s := s) (g := fun i j => near (4*w) (X i - X j)) (b := 1)
          (fun _ _ => near_nonneg _ _) fun i hi j hj _ => by
            rw [near, ite_eq_left ((inside_dist hi hj).trans h4)]
        rw [h] at this
        push_cast at this
        unfold pairs
        linarith
      have := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3/2*(1/((n:ℝ)^2*w)) by positivity)
      push_cast
      linarith
    · have : 1/((n:ℝ)^2*(r-l)) ≤ 1/(n^2*(4*w)) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have e2 : 1/((n:ℝ)^2*(4*w)) = 1/(n^2*w)/4 := by field_simp
      push_cast
      linarith
  · have ht : (#s:ℝ) * ((#s:ℝ)-1) * (((#s:ℝ)-2) * (1/(r-l))) ≤ triples X :=
      triple_sum (fun _ _ _ => mul_nonneg (h_nonneg _) (h_nonneg _)) fun i hi j hj m hm h3 h4 =>
        h_two (hne h3) (hne h4) (inside_dist hi hj).le (inside_dist hi hm).le h2
    have h3 : (3:ℝ) ≤ #s := by exact_mod_cast h
    have h5 : (#s:ℝ)^2 ≤ 3/2*((#s:ℝ) * ((#s:ℝ)-1) * ((#s:ℝ)-2)) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ #s by positivity) (mul_nonneg (sub_nonneg.mpr h3)
        (show (0:ℝ) ≤ 3*(#s:ℝ)-2 by linarith))]
    have h6 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3/2*(1/(n:ℝ)^2) by positivity)
    have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1/((n:ℝ)^2*(r-l)) by positivity)
    have h8 : 3/2*((#s:ℝ) * ((#s:ℝ)-1) * ((#s:ℝ)-2))*(1/((n:ℝ)^2*(r-l))) =
      3/2*(1/(n:ℝ)^2)*((#s:ℝ) * ((#s:ℝ)-1) * (((#s:ℝ)-2) * (1/(r-l)))) := by field_simp
    linarith

/-- A bin of width at most 1/n with the end point c. -/
theorem edge_bin (hn : 0 < n) (hw : 0 < w) (hc : ∀ i, X i ≠ c) (h1 : w ≤ r-l)
    (h2 : r-l ≤ 1/n) (hd : ∀ i ∈ inside X l r, |c - X i| ≤ r-l) :
    sampleMass X l r^2/(r-l) ≤ 1/n^2*(edges c X + 1/√w*edge c X) := by
  have hl : 0 < r-l := hw.trans_le h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mass_inside]
  set s := inside X l r with hs
  have hne (i) : c - X i ≠ 0 := sub_ne_zero.mpr (hc i).symm
  have ha : (#s:ℝ) * ((#s:ℝ)-1) * (1/(r-l)) ≤ edges c X :=
    pair_sum (fun _ _ => mul_nonneg (h_nonneg _) (h_nonneg _)) fun i hi j hj _ =>
      h_two (hne i) (hne j) (hd i hi) (hd j hj) h2
  have hb : (#s:ℝ) * (1/√(r-l)) ≤ edge c X := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => h_nonneg _)
    have := card_nsmul_le_sum s (fun i => h n (c - X i)) _ fun i hi =>
      h_lower (hne i) (hd i hi) h2
    rwa [nsmul_eq_mul] at this
  have h3 : (#s:ℝ) * (1/(r-l)) ≤ 1/√w*edge c X := by
    have := mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hw) (Real.sqrt_le_sqrt h1)) hb
      (by positivity) (by positivity)
    refine le_of_eq_of_le ?_ this
    rw [mul_left_comm, one_div_mul_one_div, Real.mul_self_sqrt hl.le]
  have e : ((#s:ℝ)/n)^2/(r-l) =
      1/n^2*((#s:ℝ) * ((#s:ℝ)-1) * (1/(r-l)) + (#s:ℝ) * (1/(r-l))) := by field_simp; ring
  rw [e]
  gcongr

/-- A bin of width at least 1/n. -/
theorem long_bin (hf : Density f) (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 3/2) [NeZero n]
    (X : Fin n → ℝ) (h2 : 1/n ≤ r-l) : haveI := hf.prob
    sampleMass X l r^2/(r-l) ≤ 9/2*(r-l) + 8*(n*discrepancy (densLaw f) X^2) := by
  have := hf.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hl : 0 < r-l := (show 0 < 1/(n:ℝ) by positivity).trans_le h2
  have h3 := (abs_le.mp (sampleMass_sub_le_discrepancy (densLaw f) X (a := l) (b := r) (by linarith))).2
  have h4 : (densLaw f).real (Set.Ico l r) ≤ 3/2*(r-l) := by
    have := law_le hM ((Set.Ico l r).indicator 1)
    rw [lintegral_indicator_one measurableSet_Ico, lintegral_indicator_one measurableSet_Ico,
      Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  set D := discrepancy (densLaw f) X
  have h0 : 0 ≤ sampleMass X l r := by rw [mass_inside]; positivity
  have h5 : sampleMass X l r^2 ≤ (3/2*(r-l)+2*D)^2 := pow_le_pow_left₀ h0 (by linarith) 2
  have h6 : 1 ≤ n*(r-l) := by rwa [div_le_iff₀' hn'] at h2
  rw [div_le_iff₀ hl]
  nlinarith [sq_nonneg (3/2*(r-l)-2*D), mul_le_mul_of_nonneg_left h6 (sq_nonneg D)]

/-- The common bound. -/
def bound (f : ℝ → ℝ) (w : ℝ) [NeZero n] (X : Fin n → ℝ) : ℝ :=
  1/(n^2*w) + 3/2*(1/(n^2*w))*pairs w X + 3/2*(1/n^2)*triples X +
    1/n^2*(edges 0 X + 1/√w*edge 0 X) + 1/n^2*(edges 1 X + 1/√w*edge 1 X) +
    9/2 + 24*(n*discrepancy (densLaw f) X^2)

theorem three_bins (hf : Density f) (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 3/2) [NeZero n]
    (hw : 0 < w) (hX : Function.Injective X) (h0 : ∀ i, X i ≠ 0) (h1 : ∀ i, X i ≠ 1)
    {t : Fin 4 → ℝ} (ht : t ∈ FactorFour.Cuts 3 w) : ∑ i, freq X t i^2/width t i ≤ bound f w X := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 ≤ 8*(n*discrepancy (densLaw f) X^2) := by positivity
  have hA : 0 ≤ 1/((n:ℝ)^2*w) := by positivity
  have hP := mul_nonneg (show 0 ≤ 3/2*(1/((n:ℝ)^2*w)) by positivity) (pairs_nonneg w X)
  have hT := mul_nonneg (show 0 ≤ 3/2*(1/(n:ℝ)^2) by positivity) (triples_nonneg X)
  have hE (c : ℝ) : 0 ≤ 1/(n:ℝ)^2*(edges c X + 1/√w*edge c X) := by
    have := edges_nonneg c X; have := edge_nonneg c X; positivity
  have a0 : w ≤ t 1 - t 0 := ht.2.2 0
  have a1 : w ≤ t 2 - t 1 := ht.2.2 1
  have a2 : w ≤ t 3 - t 2 := ht.2.2 2
  have b0 : t 0 = 0 := ht.1
  have b1 : t 3 = 1 := ht.2.1
  have q0 : sampleMass X (t 0) (t 1)^2/(t 1 - t 0) ≤ 1/n^2*(edges 0 X + 1/√w*edge 0 X) +
      (9/2*(t 1 - t 0) + 8*(n*discrepancy (densLaw f) X^2)) := by
    rcases le_total (t 1 - t 0) (1/n) with h | h
    · have := edge_bin (X := X) (c := 0) hn hw h0 a0 h fun i hi => by
        simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi
        rw [abs_le]; constructor <;> linarith
      linarith
    · have := long_bin hf hM X h; linarith [hE 0]
  have q1 : sampleMass X (t 1) (t 2)^2/(t 2 - t 1) ≤
      1/(n^2*w) + 3/2*(1/(n^2*w))*pairs w X + 3/2*(1/n^2)*triples X +
      (9/2*(t 2 - t 1) + 8*(n*discrepancy (densLaw f) X^2)) := by
    rcases le_total (t 2 - t 1) (1/n) with h | h
    · have := short_bin (X := X) hn hw hX a1 h; linarith
    · have := long_bin hf hM X h; linarith
  have q2 : sampleMass X (t 2) (t 3)^2/(t 3 - t 2) ≤ 1/n^2*(edges 1 X + 1/√w*edge 1 X) +
      (9/2*(t 3 - t 2) + 8*(n*discrepancy (densLaw f) X^2)) := by
    rcases le_total (t 3 - t 2) (1/n) with h | h
    · have := edge_bin (X := X) (c := 1) hn hw h1 a2 h fun i hi => by
        simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi
        rw [abs_le]; constructor <;> linarith
      linarith
    · have := long_bin hf hM X h; linarith [hE 1]
  rw [Fin.sum_univ_three]
  change sampleMass X (t 0) (t 1)^2/(t 1 - t 0) + sampleMass X (t 1) (t 2)^2/(t 2 - t 1) +
    sampleMass X (t 2) (t 3)^2/(t 3 - t 2) ≤ _
  unfold bound
  linarith

end OracleCount.ClosePair
