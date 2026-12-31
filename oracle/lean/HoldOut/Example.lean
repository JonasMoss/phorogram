import HoldOut.Main
import HoldOut.Short
import ShortBins.Example
import ScanCount.Example

/-! # The hold-out rule exists, and two examples

In both f = 1/2 + x and v = ⌊n^(9/10)⌋. The least width is (n+1)^(-1/2) in one, (n+1)^(-3/2) in the other. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

/-- The rule exists for every list of measurable fits. -/
theorem exists_rule {f : ℝ → ℝ} {n b v : ℕ} {w τ : ℝ} (h : H1Density f) (hw : 0 < w) (hw1 : w ≤ 1)
    {a : ∀ k : Numbers w, (Fin b → ℝ) → Fin (k + 1) → ℝ} (ha : Fits w τ a) (s : Fin b ⊕ Fin v → Fin n) :
    ∃ K, Rule a s K := by
  have := numbers_finite hw
  have := h.prob
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have ht : Measurable (train s) := by unfold train; fun_prop
  have hv : Measurable (valid s) := by unfold valid; fun_prop
  obtain ⟨K, h1, h2⟩ := exists_least (S := fun X k => validScore (train s X) (valid s X) (cutBins (a k (train s X))))
    fun k => by
      have hj := hist_joint (ha.meas k) fun Y => (ha.near k Y).wide.cuts hw
      simp_rw [valid_eq h]
      refine (((ha.loss_meas hw h k).comp ht).sub_const _).sub (Measurable.const_mul ?_ 2)
      have m1 : Measurable fun X => (∑ i, histogram (train s X) (cutBins (a k (train s X))) (valid s X i))/(v:ℝ) :=
        (Finset.measurable_sum _ fun i _ => hj.comp
          (ht.prodMk ((measurable_pi_apply i).comp hv))).div_const (v:ℝ)
      exact m1.sub ((hj.stronglyMeasurable.integral_prod_right (ν := densLaw f)).measurable.comp ht)
  exact ⟨K, h1, h2⟩

/-- The first n - v observations train, the last v validate. -/
def cut (n v : ℕ) (hv : v ≤ n) : Fin (n-v) ⊕ Fin v → Fin n :=
  Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨n-v+i, by omega⟩

theorem cut_injective (n v : ℕ) (hv : v ≤ n) : Function.Injective (cut n v hv) := by
  rintro (i | i) (j | j) hij <;> simp only [cut, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hij
  · exact congrArg _ (Fin.ext hij)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem size_le (n : ℕ) : ⌊(n:ℝ)^(9/10:ℝ)⌋₊ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem size_ratio : Tendsto (fun n : ℕ => ((n-⌊(n:ℝ)^(9/10:ℝ)⌋₊:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (⌊(n:ℝ)^(9/10:ℝ)⌋₊:ℝ)/n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/10 by norm_num)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : (n:ℝ)^(-(1/10):ℝ)*n = (n:ℝ)^(9/10:ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    simp only [Function.comp]
    rw [div_le_iff₀ hn', h2]
    exact Nat.floor_le (by positivity)
  have h2 := h1.const_sub 1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_sub (size_le n)]; field_simp

theorem size_large : Tendsto (fun n : ℕ => (⌊(n:ℝ)^(9/10:ℝ)⌋₊:ℝ)/((n:ℝ)^(2/3:ℝ)*Real.log n)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x^(7/30:ℝ)/Real.log x) atTop atTop := by
    have h2 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 7/30 by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => (Real.log x/x^(7/30:ℝ))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
    exact h3.congr fun x => by rw [inv_div]
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(9/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ ((h1.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
  filter_upwards [hp.eventually_ge_atTop 2, eventually_ge_atTop 2] with n h2 h3
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h3)
  have h4 := Nat.lt_floor_add_one ((n:ℝ)^(9/10:ℝ))
  have h5 : (n:ℝ)^(9/10:ℝ) = (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(7/30:ℝ) := by rw [← Real.rpow_add hn']; norm_num
  have h6 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  simp only [Function.comp]
  calc (n:ℝ)^(7/30:ℝ)/Real.log n/2 = ((n:ℝ)^(9/10:ℝ)/2)/((n:ℝ)^(2/3:ℝ)*Real.log n) := by rw [h5]; field_simp
    _ ≤ _ := by gcongr; linarith

/-- **An example.** For f = 1/2 + x and w = (n+1)^(-1/2) take the last ⌊n^(9/10)⌋ observations for
validation. There are fits within 1/(n+1) of the best and a hold-out choice, and the conclusion of
`hold_out` holds. -/
theorem linear_hold_out : ∃ (c : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(1/2):ℝ)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (a : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(1/2):ℝ)),
      (Fin (n-⌊(n:ℝ)^(9/10:ℝ)⌋₊) → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (((n:ℝ)+1)^(-(1/2):ℝ))),
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (c n)) ∧
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (a n)) ∧
    (∀ n : ℕ, Rule (a n) (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n)) (K n)) ∧
    Tendsto (fun n : ℕ => (∫ X, listLoss (fun x => 1/2 + x) (a n) (K n X)
        (train (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n)) X) ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(1/2):ℝ) := Real.rpow_pos_of_pos (h0 n) _
  have hw1 (n : ℕ) : ((n:ℝ)+1)^(-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hτ (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  choose c c1 c2 using fun (n : ℕ) (k : Numbers (((n:ℝ)+1)^(-(1/2):ℝ))) =>
    exists_nearBest n (hw n) k.2.1 k.2.2 (hτ n)
  choose a a1 a2 using fun (n : ℕ) (k : Numbers (((n:ℝ)+1)^(-(1/2):ℝ))) =>
    exists_nearBest (n-⌊(n:ℝ)^(9/10:ℝ)⌋₊) (hw n) k.2.1 k.2.2 (hτ n)
  have hc (n : ℕ) : Fits (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (c n) := ⟨c1 n, c2 n⟩
  have ha (n : ℕ) : Fits (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (a n) := ⟨a1 n, a2 n⟩
  choose K hK using fun n : ℕ => exists_rule linear_density.1.h1 (hw n) (hw1 n) (ha n)
    (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n))
  obtain ⟨hw0, -, hd, hτ1, hτ2⟩ := ScanCount.half_widths
  exact ⟨c, a, K, hc, ha, hK, hold_out linear_density.1 linear_density.2 hw hw0 hd (fun n => (hτ n).le) hτ1 hτ2
    (fun n => cut_injective n _ (size_le n)) size_ratio size_large hc ha hK⟩

theorem size_large_short : Tendsto (fun n : ℕ => (⌊(n:ℝ)^(9/10:ℝ)⌋₊:ℝ)*
    ((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(1/3:ℝ)/(n*Real.log n^2)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x^(1/15:ℝ)/Real.log x^2) atTop atTop := by
    have h2 := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/30 by norm_num)).tendsto_div_nhds_zero).pow 2
    rw [zero_pow two_ne_zero] at h2
    have h3 : Tendsto (fun x : ℝ => ((Real.log x/x^(1/30:ℝ))^2)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact pow_pos (div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)) 2
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_pow, inv_div, ← Real.rpow_natCast (x^(1/30:ℝ)), ← Real.rpow_mul hx.le]; norm_num
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(9/10:ℝ)) atTop atTop := pow_top (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ ((h1.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (show (0:ℝ) < 4 by norm_num))
  filter_upwards [hp.eventually_ge_atTop 2, eventually_ge_atTop 2] with n h2 h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h3)
  have h4 := Nat.lt_floor_add_one ((n:ℝ)^(9/10:ℝ))
  have h5 : (n:ℝ)^(1/2:ℝ)/8 ≤ (n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ) := by
    have a1 : (4*(n:ℝ))^(-(3/2):ℝ) ≤ ((n:ℝ)+1)^(-(3/2):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have a2 : (4:ℝ)^(-(3/2):ℝ) = 1/8 := by
      rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2:ℝ)*(-(3/2)) = ((-3:ℤ):ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [Real.mul_rpow (by norm_num) hn'.le, a2] at a1
    have a3 : (n:ℝ)^2*(n:ℝ)^(-(3/2):ℝ) = (n:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn']; norm_num
    calc _ = (n:ℝ)^2*(1/8*(n:ℝ)^(-(3/2):ℝ)) := by rw [← a3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
  have h6 : (n:ℝ)^(1/6:ℝ)/2 ≤ ((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(1/3:ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h5 (by norm_num))
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn'.le,
      show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h7 : (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/6:ℝ) = n*(n:ℝ)^(1/15:ℝ) := by
    nth_rewrite 3 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num
  simp only [Function.comp]
  calc (n:ℝ)^(1/15:ℝ)/Real.log n^2/4 = ((n:ℝ)^(9/10:ℝ)/2*((n:ℝ)^(1/6:ℝ)/2))/(n*Real.log n^2) := by
        rw [show (n:ℝ)^(9/10:ℝ)/2*((n:ℝ)^(1/6:ℝ)/2) = (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/6:ℝ)/4 by ring, h7]; field_simp
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (mul_le_mul (by linarith) h6 (by positivity) (Nat.cast_nonneg _)) (by positivity)

/-- **The same rule at a much smaller least width.** As `linear_hold_out`, with w = (n+1)^(-3/2). -/
theorem linear_hold_out_short :
    ∃ (c : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(3/2):ℝ)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (a : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(3/2):ℝ)),
      (Fin (n-⌊(n:ℝ)^(9/10:ℝ)⌋₊) → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (((n:ℝ)+1)^(-(3/2):ℝ))),
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (c n)) ∧
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (a n)) ∧
    (∀ n : ℕ, Rule (a n) (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n)) (K n)) ∧
    Tendsto (fun n : ℕ => (∫ X, listLoss (fun x => 1/2 + x) (a n) (K n X)
        (train (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n)) X) ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(3/2):ℝ) := Real.rpow_pos_of_pos (h0 n) _
  have hw1 (n : ℕ) : ((n:ℝ)+1)^(-(3/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hτ (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  choose c c1 c2 using fun (n : ℕ) (k : Numbers (((n:ℝ)+1)^(-(3/2):ℝ))) =>
    exists_nearBest n (hw n) k.2.1 k.2.2 (hτ n)
  choose a a1 a2 using fun (n : ℕ) (k : Numbers (((n:ℝ)+1)^(-(3/2):ℝ))) =>
    exists_nearBest (n-⌊(n:ℝ)^(9/10:ℝ)⌋₊) (hw n) k.2.1 k.2.2 (hτ n)
  have hc (n : ℕ) : Fits (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (c n) := ⟨c1 n, c2 n⟩
  have ha (n : ℕ) : Fits (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (a n) := ⟨a1 n, a2 n⟩
  choose K hK using fun n : ℕ => exists_rule linear_density.1.h1 (hw n) (hw1 n) (ha n)
    (cut n ⌊(n:ℝ)^(9/10:ℝ)⌋₊ (size_le n))
  have hr : ShortBins.InRange (1/20) fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ) := ⟨by norm_num, ShortBins.width_example⟩
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1/2 + x := fun x hx => by linarith [hx.1]
  have hτ1 : Tendsto (fun n : ℕ => ((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(2/3:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (hr.power (a := 2/3) (b := 1) (by norm_num) (by norm_num))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold ShortBins.uu
    rw [Real.rpow_neg_one, one_div]; gcongr; linarith
  exact ⟨c, a, K, hc, ha, hK, hold_out_short linear_density.1.h1 hpos linear_density.2 hr.pos hw hr.mem
    (fun n => (hτ n).le) hτ1 (fun n => cut_injective n _ (size_le n)) size_ratio size_large_short hc ha hK⟩

end OracleCount.HoldOut
