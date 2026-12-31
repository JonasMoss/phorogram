import MenuOrder.Pay

/-! # The mean price of all flagged points -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {a b c d i j k l r R₀ : ℕ} {S : Finset ℕ}

/-! ### Uneven blocks -/

/-- Variation of the cell means, constant after N. -/
def vr (f : ℝ → ℝ) (N k : ℕ) : ℝ := var (mea f N) (min k N)

theorem vr_mono (f : ℝ → ℝ) (N : ℕ) : Monotone (vr f N) := fun _ _ h =>
  var_mono _ (min_le_min_right N h)

theorem vr_le (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) (k : ℕ) :
    0 ≤ vr f N k ∧ vr f N k ≤ 2 * top f' :=
  ⟨var_nonneg _ _, (var_mono _ (min_le_right k N)).trans (var_mea hD hN h1)⟩

theorem slide {v : ℕ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ v k ∧ v k ≤ B) (r M : ℕ) :
    ∑ k ∈ Finset.range M, (v (k+r) - v k) ≤ r * B := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : ∑ k ∈ Finset.range M, (v (k+r+1) - v (k+r)) ≤ B := by
      have := Finset.sum_range_sub (fun k => v (k+r)) M
      have e : ∀ k, v (k+r+1) = v (k+1+r) := fun k => by congr 1; ring
      simp only [e]; rw [this]
      have := (h0 (M+r)).2; have := (h0 (0+r)).1; linarith
    calc _ = ∑ k ∈ Finset.range M, (v (k+r+1) - v (k+r)) + ∑ k ∈ Finset.range M, (v (k+r) - v k) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← add_assoc]; ring
      _ ≤ _ := by push_cast; linarith

theorem slide_left {v : ℕ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ v k ∧ v k ≤ B) (r M : ℕ) :
    ∑ k ∈ Finset.range M, (v k - v (k-r)) ≤ r * B := by
  have hB := (h0 0).1.trans (h0 0).2
  have tel (w : ℕ → ℝ) (M : ℕ) : ∑ k ∈ Finset.range (M+1), (w k - w (k-1)) = w M - w 0 := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]; ring
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : ∑ k ∈ Finset.range M, (v (k-r) - v (k-1-r)) ≤ B := by
      rcases M with _ | M
      · simpa using hB
      · rw [tel (fun k => v (k-r))]
        have := (h0 (M-r)).2; have := (h0 (0-r)).1; linarith
    calc _ = ∑ k ∈ Finset.range M, (v (k-r) - v (k-1-r)) + ∑ k ∈ Finset.range M, (v k - v (k-r)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [show k - (r+1) = k-1-r by omega]; ring
      _ ≤ _ := by push_cast; linarith

theorem uneven (hd : d ≤ N) (h : ¬ Even f N c d i) (hl : l ∈ Finset.Ico c d) :
    mea f N l ≤ 8 * 2^i * (vr f N d - vr f N c) := by
  have he := eta_pos i
  have dif : ∀ p ∈ Finset.Ico c d, ∀ q ∈ Finset.Ico c d,
      mea f N p - mea f N q ≤ vr f N d - vr f N c := fun p hp q hq => by
    rw [Finset.mem_Ico] at hp hq
    have e1 : vr f N d = var (mea f N) d := by rw [vr, min_eq_left hd]
    have e2 : vr f N c = var (mea f N) c := by rw [vr, min_eq_left (by omega)]
    have h1 := sub_le_osc (α := mea f N) (l := p) (l' := q) (i := c) (j := d)
      (Finset.mem_Icc.2 ⟨hp.1, hp.2.le⟩) (Finset.mem_Icc.2 ⟨hq.1, hq.2.le⟩)
    have h2 := osc_le_var (α := mea f N) (show c ≤ d by omega)
    rw [e1, e2]; exact h1.trans h2
  have hV : 0 ≤ vr f N d - vr f N c := by have := dif l hl l hl; linarith
  have h2i : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  unfold Even at h
  push Not at h
  obtain ⟨p, hp, q, hq, h3⟩ := h
  have h4 := dif l hl p hp
  have h5 := dif l hl q hq
  have h6 := dif p hp q hq
  have hx := mul_le_mul_of_nonneg_right h2i hV
  by_cases h0 : 0 < mea f N p
  · have h7 := h3 h0
    have h8 : eta i * mea f N q ≤ vr f N d - vr f N c := by linarith
    have e : eta i * (4*2^i) = 1 := by
      calc eta i * (4*2^i) = ((1/2)*2)^i := by unfold eta; rw [mul_pow]; ring
        _ = 1 := by norm_num
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ (4:ℝ)*2^i by positivity)
    have e2 : 4*2^i * (eta i * mea f N q) = mea f N q := by
      calc _ = (eta i * (4*2^i)) * mea f N q := by ring
        _ = _ := by rw [e, one_mul]
    rw [e2] at h9
    linarith
  · linarith

/-! ### One pair of levels -/

theorem part_zero (h : ¬ (rad R₀ i ≤ k ∧ k + rad R₀ j ≤ N)) (X : Fin n → ℝ) :
    part f f' R₀ S N k i j X = 0 := by
  unfold part
  exact ite_eq_right fun a => h ⟨a.2.2.1.1, a.2.2.2.1⟩

/-- Hypotheses on the grid. -/
structure Fits (f f' : ℝ → ℝ) (n N R₀ : ℕ) : Prop where
  dens : Dens f f'
  out : ∀ x, 1 < x → f' x = 0
  n0 : 0 < n
  N0 : 0 < N
  odd : R₀ % 2 = 1
  low : (R₀:ℝ) * (9 * top f') ≤ N/n
  high : (N:ℝ)/n ≤ 27 * top f' * R₀
  big : 1218 * top f' ≤ (N:ℝ)/n

variable (h : Fits f f' n N R₀)
include h

/-- One point, both cases. -/
theorem part_one (S : Finset ℕ) (k i j : ℕ) (hk : 0 < k) :
    ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
      (rad R₀ i + rad R₀ j) * dec (max i j) * (top f' / ((N:ℝ)/n))^2 *
        (2*10^7 * ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n +
          240 * 2^(max i j) / top f' * ((vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k))) := by
  have ht := top_ge f'
  have hP : (0:ℝ) < (N:ℝ)/n := by have := h.big; linarith
  have hd := dec_pos (max i j)
  have hI : 0 ≤ ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n :=
    integral_nonneg fun X => inn_nonneg _ _ _ _ _
  have v1 : 0 ≤ vr f N k - vr f N (k - rad R₀ i) := sub_nonneg.2 (vr_mono f N (Nat.sub_le _ _))
  have v2 : 0 ≤ vr f N (k + rad R₀ j) - vr f N k := sub_nonneg.2 (vr_mono f N (Nat.le_add_right _ _))
  by_cases hs : rad R₀ i ≤ k ∧ k + rad R₀ j ≤ N
  swap
  · simp only [part_zero hs, integral_zero]; positivity
  have s : Spot f f' n N R₀ k i j := ⟨h.dens, h.n0, h.N0, h.odd, h.low, h.high, hs.1, hs.2⟩
  have hi0 := rad_pos h.odd i
  have hj0 := rad_pos h.odd j
  have m1 := mea_le h.dens (show k-1 < N by omega)
  have m2 := mea_le h.dens (show k < N by omega)
  have m3 := mea_nonneg h.dens N (k-1)
  have m4 := mea_nonneg h.dens N k
  have pi : (2:ℝ)^i ≤ 2^(max i j) := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have pj : (2:ℝ)^j ≤ 2^(max i j) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have any (hm : mea f N (k-1) * mea f N k ≤ top f' * (8 * 2^(max i j) *
      ((vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k)))) :
      ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
      (rad R₀ i + rad R₀ j) * dec (max i j) * (top f' / ((N:ℝ)/n))^2 *
        (2*10^7 * ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n +
          240 * 2^(max i j) / top f' * ((vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k))) := by
    set W := (vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k)
    refine (s.part_any h.out (by linarith [h.big]) S).trans ?_
    calc _ = 30 * ((rad R₀ i:ℝ) + rad R₀ j) * dec (max i j) / ((N:ℝ)/n)^2 *
          (mea f N (k-1) * mea f N k) := by ring
      _ ≤ 30 * ((rad R₀ i:ℝ) + rad R₀ j) * dec (max i j) / ((N:ℝ)/n)^2 *
          (top f' * (8 * 2^(max i j) * W)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (rad R₀ i + rad R₀ j) * dec (max i j) * (top f' / ((N:ℝ)/n))^2 *
          (240 * 2^(max i j) / top f' * W) := by field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
  by_cases hl : Even f N (k - rad R₀ i) k i
  swap
  · refine any ?_
    have h2 := uneven (by omega) hl (l := k-1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    calc mea f N (k-1) * mea f N k ≤ (8 * 2^i * (vr f N k - vr f N (k - rad R₀ i))) * top f' :=
          mul_le_mul h2 m2 m4 (m3.trans h2)
      _ ≤ (8 * 2^(max i j) * ((vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k))) * top f' := by
          gcongr; linarith
      _ = _ := mul_comm _ _
  by_cases hr : Even f N k (k + rad R₀ j) j
  swap
  · refine any ?_
    have h2 := uneven hs.2 hr (l := k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    calc mea f N (k-1) * mea f N k ≤ top f' * (8 * 2^j * (vr f N (k + rad R₀ j) - vr f N k)) :=
          mul_le_mul m1 h2 m4 (by linarith)
      _ ≤ _ := by gcongr; linarith
  refine (s.part_reg h.out hl hr h.big S).trans ?_
  set I := ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n
  calc _ = (rad R₀ i + rad R₀ j) * dec (max i j) * (top f' / ((N:ℝ)/n))^2 * (19780320 * I) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ 240 * 2^(max i j) / top f' * ((vr f N k - vr f N (k - rad R₀ i)) +
        (vr f N (k + rad R₀ j) - vr f N k)) := by positivity
      linarith

/-- All points, one pair of levels. -/
theorem part_all (S O : Finset ℕ) (hO : O ⊆ Finset.Ico 1 N) (i j : ℕ) :
    ∑ k ∈ O, ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
      10^6 * (324^(max i j) * dec (max i j)) := by
  have hprob := h.dens.prob
  have ht := top_ge f'
  have hP : (0:ℝ) < (N:ℝ)/n := by have := h.big; linarith
  set m := max i j with hm
  have hd := dec_pos m
  set b : ℝ := (rad R₀ i:ℝ) + rad R₀ j with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 2 * (R₀ * 9^m) := by
    have e1 : (rad R₀ i : ℝ) ≤ rad R₀ m := by exact_mod_cast rad_mono R₀ (le_max_left i j)
    have e2 : (rad R₀ j : ℝ) ≤ rad R₀ m := by exact_mod_cast rad_mono R₀ (le_max_right i j)
    have e3 : (rad R₀ m : ℝ) = R₀ * 9^m := by unfold rad; push_cast; ring
    linarith
  have hx : b * (top f' / ((N:ℝ)/n)) ≤ 2/9 * 9^m := by
    rw [mul_div_assoc', div_le_iff₀ hP]
    have := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ top f' by linarith)
    have := mul_le_mul_of_nonneg_left h.low (show (0:ℝ) ≤ 2/9*9^m by positivity)
    linarith
  -- the sum of the ranges
  have hin : ∀ X : Fin n → ℝ, ∑ k ∈ O, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ≤ 2 * b * (1/8) := by
    intro X
    unfold inn
    rw [← knotSum_sum O (rul f f' S X N) (fun k a q c =>
        if k - rad R₀ i - 1 < q ∧ q < k + rad R₀ j + 1 then ph (al f f' N) a q c else 0) N]
    have h1 : knotSum (rul f f' S X N) (fun a q c => ∑ k ∈ O,
        if k - rad R₀ i - 1 < q ∧ q < k + rad R₀ j + 1 then ph (al f f' N) a q c else 0) N ≤
        knotSum (rul f f' S X N) (fun a q c => 2 * b * ph (al f f' N) a q c) N := by
      refine knotSum_mono fun a q c h2 h3 _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (ph_nonneg _ a q c)
      have h4 : (O.filter fun k => k - rad R₀ i - 1 < q ∧ q < k + rad R₀ j + 1) ⊆
          Finset.Ico (q - rad R₀ j) (q + rad R₀ i + 1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        omega
      have h5 := Finset.card_le_card h4
      rw [Nat.card_Ico] at h5
      have h6 : (O.filter fun k => k - rad R₀ i - 1 < q ∧ q < k + rad R₀ j + 1).card ≤ 2 * (rad R₀ i + rad R₀ j) := by
        have := rad_pos h.odd i
        omega
      rw [hb]; exact_mod_cast h6
    rw [knotSum_mul _ (ph (al f f' N))] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ((ph_sum _ _ _).trans ?_) (by positivity))
    have := var_al h.dens h.N0 h.out
    linarith
  have hin' : ∑ k ∈ O, ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n ≤
      2 * b * (1/8) := by
    have int (k : ℕ) : Integrable (inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1)) (iidLaw (densLaw f) n) :=
      Integrable.of_bound (inn_meas h.n0 _ _ _ _ _ _).aestronglyMeasurable (1/8) (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (inn_nonneg _ _ _ _ _)]; exact inn_le h.dens h.N0 h.out _ _ _ X)
    rw [← integral_finsetSum O fun k _ => int k]
    refine (integral_mono (integrable_finsetSum O fun k _ => int k) (integrable_const (2*b*(1/8))) hin).trans ?_
    simp
  have hvr : ∑ k ∈ O, ((vr f N k - vr f N (k - rad R₀ i)) + (vr f N (k + rad R₀ j) - vr f N k)) ≤
      b * (2 * top f') := by
    have h0 := vr_le h.dens h.N0 h.out
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range N) (fun k hk => ?_)
      fun k _ _ => ?_).trans ?_
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 (hO hk)).2
    · exact add_nonneg (sub_nonneg.2 (vr_mono f N (Nat.sub_le _ _)))
        (sub_nonneg.2 (vr_mono f N (Nat.le_add_right _ _)))
    · rw [Finset.sum_add_distrib]
      have := slide_left h0 (rad R₀ i) N
      have := slide h0 (rad R₀ j) N
      rw [hb]; linarith
  refine (Finset.sum_le_sum fun k hk => part_one h S k i j (Finset.mem_Ico.1 (hO hk)).1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2m : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  calc _ ≤ b * dec m * (top f' / ((N:ℝ)/n))^2 *
        (2*10^7 * (2 * b * (1/8)) + 240 * 2^m / top f' * (b * (2 * top f'))) := by gcongr
    _ = (b * (top f' / ((N:ℝ)/n)))^2 * dec m * (5*10^6 + 480 * 2^m) := by field_simp; ring
    _ ≤ (2/9 * 9^m)^2 * dec m * (5*10^6 * 2^m + 480 * 2^m) := by
        have : (5*10^6 + 480 * (2:ℝ)^m) ≤ 5*10^6 * 2^m + 480 * 2^m := by linarith
        gcongr
    _ = (4/81 * (5*10^6 + 480)) * (162^m * dec m) := by
        have e : (162:ℝ)^m = 9^m*9^m*2^m := by rw [← mul_pow, ← mul_pow]; norm_num
        rw [e]; ring
    _ ≤ 10^6 * (324^m * dec m) := by gcongr <;> norm_num

end OracleCount.MenuOrder
