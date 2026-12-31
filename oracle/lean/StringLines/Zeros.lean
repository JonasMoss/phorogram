module

public import StringLines.Risk
import Mathlib.Tactic

/-! # Finitely many zeros of f', and a concrete window

`finite_zeros`: if f' has finitely many zeros and jumps then f is piecewise monotone and f' ≠ 0 almost
everywhere, as `lines_rule` needs. `tenth_window`: k = n^{1/10}, rounded up, and lam = n^{-9/40}. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {f : ℝ → ℝ} {Z F : Finset ℝ} {H a b : ℝ}

/-- f is monotone between two points if f' exists and has no zero between them. -/
theorem monotone_between (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ deriv f x ≠ 0) :
    MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  have hc : ContinuousOn f (Icc a b) := (h1_contOn hf).mono (Icc_subset_Icc ha hb)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := Ioo a b) (f := f)
    (f' := deriv f) (m := 0) (convex_Ioo a b) (fun x hx => (hd x hx).1.hasDerivAt.hasDerivWithinAt)
    (fun x hx => (hd x hx).2) with h | h
  · exact .inr (strictAntiOn_of_deriv_neg (convex_Icc a b) hc (by
      rw [interior_Icc]; exact h)).antitoneOn
  · exact .inl (strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by
      rw [interior_Icc]; exact h)).monotoneOn

/-- **Finitely many zeros.** F contains the zeros of f' in (0,1) outside Z. -/
theorem finite_zeros (hf : H1Density f) (h : PieceSmooth f Z H)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ Z → x ∉ F → deriv f x ≠ 0) :
    PiecewiseMonotone f ∧ ∀ᵐ x ∂unitVol, deriv f x ≠ 0 := by
  classical
  constructor
  · let s : Finset ℝ := insert 0 (insert 1 ((Z ∪ F).filter fun x => x ∈ Icc (0:ℝ) 1))
    have hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1 := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hx.2
    have h0 : (0:ℝ) ∈ s := by simp [s]
    have h1 : (1:ℝ) ∈ s := by simp [s]
    have hN : 0 < s.card := Finset.card_pos.mpr ⟨0, h0⟩
    let e := s.orderEmbOfFin rfl
    let t (i : ℕ) : ℝ := if h : i < s.card then e ⟨i, h⟩ else 1
    have ht {i : ℕ} (hi : i < s.card) : t i = e ⟨i, hi⟩ := dite_eq_left hi
    have hm (i : Fin s.card) : e i ∈ s := s.orderEmbOfFin_mem rfl i
    have hsur (y : ℝ) (hy : y ∈ s) : ∃ i, e i = y := by
      have : y ∈ range (s.orderEmbOfFin rfl) := by rw [s.range_orderEmbOfFin rfl]; exact hy
      exact this
    refine ⟨s.card - 1, t, fun i j hij => ?_, ?_, ?_, fun i hi => ?_⟩
    · by_cases hj : j < s.card
      · rw [ht hj, ht (by omega)]; exact e.monotone hij
      · by_cases hi : i < s.card
        · rw [ht hi]; simp only [t, hj, dite_false]; exact (hs _ (hm _)).2
        · simp only [t, hj, hi, dite_false]; exact le_rfl
    · rw [ht hN]
      obtain ⟨i, hi⟩ := hsur 0 h0
      exact le_antisymm (hi ▸ e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))) (hs _ (hm _)).1
    · rw [ht (by omega)]
      obtain ⟨i, hi⟩ := hsur 1 h1
      refine le_antisymm (hs _ (hm _)).2 (hi ▸ e.monotone ?_)
      exact Fin.le_def.mpr (by simp only; omega)
    · rw [ht (by omega), ht (by omega)]
      have m1 := hs _ (hm ⟨i, by omega⟩)
      have m2 := hs _ (hm ⟨i+1, by omega⟩)
      refine monotone_between hf m1.1 m2.2 fun x hx => ?_
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨m1.1.trans_lt hx.1, hx.2.trans_le m2.2⟩
      have hxs : x ∉ s := fun hxs => by
        obtain ⟨j, rfl⟩ := hsur x hxs
        have j1 := Fin.lt_def.mp (e.lt_iff_lt.mp hx.1)
        have j2 := Fin.lt_def.mp (e.lt_iff_lt.mp hx.2)
        simp only at j1 j2; omega
      have hxZ : x ∉ Z ∪ F := fun h' => hxs (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨h', Ioo_subset_Icc_self hx'⟩)))
      rw [Finset.mem_union, not_or] at hxZ
      exact ⟨(h.bdd x hx' hxZ.1).1, hF x hx' hxZ.1 hxZ.2⟩
  · have hI : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := (deriv_ae hf).mono fun x h => h.1
    have h2 : ∀ᵐ x ∂unitVol, x ∉ F := by
      unfold unitVol
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (F.finite_toSet.measure_zero _))
    have h3 : ∀ᵐ x ∂unitVol, x ∉ Z := by unfold unitVol; exact ae_restrict_of_ae h.ae_notMem
    filter_upwards [hI, h2, h3] with x a1 a2 a3 using hF x a1 a3 a2

/-! ### A concrete rule -/

/-- k = n^{1/10}, rounded up. -/
def tenth (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/10:ℝ)⌉₊

/-- The greatest length n^{-9/40} of a block. -/
def reach (n : ℕ) : ℝ := ((n:ℝ)+1)^(-(9/40):ℝ)

theorem tenth_window : Window tenth reach := by
  have hlog {p : ℝ} (hp : 0 < p) : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hup {n : ℕ} (hn : 1 ≤ n) : (tenth n : ℝ) ≤ 2*(n:ℝ)^(1/10:ℝ) := by
    have h2 : (1:ℝ) ≤ (n:ℝ)^(1/10:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/10:ℝ) by positivity)
    unfold tenth; linarith
  refine ⟨?_, fun n => by unfold reach; positivity, ?_, ?_⟩
  · have h0 : Tendsto (fun n : ℕ => (Real.log n / (n:ℝ)^(1/30:ℝ))^3) atTop (𝓝 0) := by
      have := (hlog (show (0:ℝ) < 1/30 by norm_num)).pow 3
      rwa [zero_pow (by norm_num)] at this
    have h1 : Tendsto (fun n : ℕ => ((Real.log n / (n:ℝ)^(1/30:ℝ))^3)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩)
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact pow_pos (div_pos (Real.log_pos (by linarith)) (by positivity)) 3
    refine tendsto_atTop_mono (fun n => ?_) h1
    have hl := Real.log_natCast_nonneg n
    have e : ((n:ℝ)^(1/30:ℝ))^3 = (n:ℝ)^(1/10:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    rw [div_pow, inv_div, e]
    gcongr
    exact Nat.le_ceil _
  · have h1 := (rpow_zero (s := 1/3) (by norm_num) (hlog (show (0:ℝ) < 1/40 by norm_num))).const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero' (.of_forall fun n => by
      have := Real.log_natCast_nonneg n; unfold reach; positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hl := Real.log_natCast_nonneg n
    have h2 : (reach n)⁻¹ ≤ 2*(n:ℝ)^(9/40:ℝ) := by
      unfold reach
      rw [Real.rpow_neg (by positivity), inv_inv]
      calc ((n:ℝ)+1)^(9/40:ℝ) ≤ (2*n)^(9/40:ℝ) := by gcongr; linarith
        _ = 2^(9/40:ℝ) * (n:ℝ)^(9/40:ℝ) := Real.mul_rpow (by norm_num) hn0.le
        _ ≤ 2^(1:ℝ) * (n:ℝ)^(9/40:ℝ) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    have h5 : 0 ≤ (reach n)⁻¹ := by unfold reach; positivity
    rw [Real.div_rpow hl hn0.le, Real.div_rpow hl (by positivity), ← Real.rpow_mul hn0.le,
      div_eq_mul_inv _ (reach n)]
    calc _ ≤ (2*(n:ℝ)^(1/10:ℝ)) * (Real.log n^(1/3:ℝ)/(n:ℝ)^(1/3:ℝ)) * (2*(n:ℝ)^(9/40:ℝ)) := by
          gcongr; exact hup hn
      _ = 4 * (Real.log n^(1/3:ℝ) * ((n:ℝ)^(1/10:ℝ) * (n:ℝ)^(9/40:ℝ) * ((n:ℝ)^(1/3:ℝ))⁻¹)) := by
          rw [div_eq_mul_inv]; ring
      _ = _ := by
          rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0, ← Real.rpow_add hn0,
            show (1/10:ℝ)+9/40+-(1/3) = -(1/40*(1/3)) by norm_num, Real.rpow_neg hn0.le,
            ← div_eq_mul_inv]
  · have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/120):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (.of_forall fun n => by unfold reach; positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : reach n ≤ (n:ℝ)^(-(9/40):ℝ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
    have h3 : 0 ≤ reach n := by unfold reach; positivity
    calc _ ≤ (n:ℝ)^(2/3:ℝ) * ((n:ℝ)^(-(9/40):ℝ))^3 := by gcongr
      _ = _ := by
          rw [← Real.rpow_natCast ((n:ℝ)^(-(9/40):ℝ)), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
          norm_num

end OracleCount.StringLines
