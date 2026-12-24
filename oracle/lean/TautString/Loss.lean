module

public import TautString.Peaks
public import TautString.PenaltyLower

/-! # The histogram is close to the slope

`IsString.hist_loss`: for every sample ∫ (h-s)² ≤ ∫ R² + (16k+8) ε q, where q bounds |s-f| and k is
the number of intervals on which f is monotone. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n m k i : ℕ} {ε h q x : ℝ} {L U S f O Q R ρ : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w τ : ℕ → ℝ} {X : Fin n → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}

/-- The excess of a bin is an error of F_n plus an error of the slope. -/
theorem Taut.top_gap (ht : Taut L U S ε m t w) (hN : Noisy L U f E ε h O Q R) (hi : i < m) :
    |(topR w m i + topL w i) * ε + w i * (t (i+1) - t i) - ∫ s in t i..t (i+1), f s| ≤
      E (t i) (t (i+1)) := by
  have hab := ht.lt i hi
  have hv := ht.lin_sub (i := i) hi ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  have ha := (ht.mem i hi.le).1
  have hb := (ht.mem (i+1) hi).2
  have hP : S (t (i+1)) + topR w m i * ε = L (t (i+1)) ∨ S (t (i+1)) + topR w m i * ε = U (t (i+1)) := by
    unfold topR
    split_ifs with h1 h2
    · left; rw [h1, ht.one, ht.right.1]; ring
    · left; rw [((ht.turn i (by omega)).resolve_left fun h => h2.not_gt h.1).2]; ring
    · right; rw [((ht.turn i (by omega)).resolve_right fun h => h2 h.1).2]; ring
  have hQ : S (t i) - topL w i * ε = L (t i) ∨ S (t i) - topL w i * ε = U (t i) := by
    unfold topL
    split_ifs with h1 h2
    · left; rw [h1, ht.zero, ht.left.1]; ring
    · right
      have h3 := ht.turn (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h3
      rw [(h3.resolve_right fun h => h2.not_gt h.1).2]; ring
    · left
      have h3 := ht.turn (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h3
      rw [(h3.resolve_left fun h => h2 h.1).2]; ring
  have key : (topR w m i + topL w i) * ε + w i * (t (i+1) - t i) =
      (S (t (i+1)) + topR w m i * ε) - (S (t i) - topL w i * ε) := by rw [← hv]; ring
  rw [key]
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ]
  · exact hN.LL _ _ ha hab.le hb
  · exact hN.LU _ _ ha hab.le hb
  · exact hN.UL _ _ ha hab.le hb
  · exact hN.UU _ _ ha hab.le hb

theorem tops_abs (w : ℕ → ℝ) (m i : ℕ) : topR w m i + topL w i = 0 ∨
    1 ≤ |topR w m i + topL w i| ∧ |topR w m i + topL w i| ≤ 2 := by
  unfold topR topL; split_ifs <;> norm_num

/-- All bins but at most 4k+2 have |k_I| ε/|I| ≤ R. -/
theorem bin_class (ht : Taut L U S ε m t w) (hN : Noisy L U f E ε h O Q R) (hD : Dom E ε R)
    (hε : 0 < ε) (hτ0 : τ 0 = 0) (hτk : τ k = 1)
    (hf : ∀ j < k, MonotoneOn f (Icc (τ j) (τ (j+1))) ∨ AntitoneOn f (Icc (τ j) (τ (j+1)))) :
    ∃ G : Finset ℕ, G.card ≤ 4*k+2 ∧ ∀ i < m, i ∉ G → topR w m i + topL w i = 0 ∨
      ∀ x ∈ Icc (t i) (t (i+1)), 2*ε ≤ R x * (t (i+1) - t i) := by
  classical
  obtain ⟨G, h1, h2⟩ := peak_class ht hN hD hε hτ0 hτk hf
  obtain ⟨G', h3, h4⟩ := peak_class ht.neg hN.neg hD hε hτ0 hτk fun j hj =>
    (hf j hj).symm.imp (fun h => h.neg) fun h => h.neg
  refine ⟨G ∪ G' ∪ {0, m-1}, ?_, fun i hi hiG => ?_⟩
  · have a1 := Finset.card_union_le (G ∪ G') {0, m-1}
    have a2 := Finset.card_union_le G G'
    have a3 : ({0, m-1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hiG
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hiG
  have h9 : i+1 < m := by omega
  have t1 := ht.turn (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at t1
  rcases t1 with t1 | t1 <;> rcases ht.turn i h9 with t2 | t2
  · left; simp [topR, topL, h7, h9.ne, t1.1, t2.1.not_gt]
  · exact .inr (h2 i (by omega) h9 t1.1 t2.1 h5)
  · exact .inr (h4 i (by omega) h9 (neg_lt_neg t1.1) (neg_lt_neg t2.1) h6)
  · left; simp [topR, topL, h7, h9.ne, t1.1.not_gt, t2.1]

/-- **The histogram is close to the slope**, for every sample. -/
theorem IsString.hist_loss (hs : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hN : Noisy (upCdf X) (loCdf X) f E ε h O Q R) (hD : Dom E ε R) (hε : 0 < ε)
    (hτ0 : τ 0 = 0) (hτk : τ k = 1)
    (hf : ∀ j < k, MonotoneOn f (Icc (τ j) (τ (j+1))) ∨ AntitoneOn f (Icc (τ j) (τ (j+1))))
    (hq : ∀ e ∈ B, ∀ x ∈ Icc e.1 e.2, |v e - f x| ≤ q)
    (hρ : IntervalIntegrable ρ volume 0 1) (hR : ∀ x ∈ Icc (0:ℝ) 1, R x ^ 2 ≤ ρ x) :
    ∫ x in (0:ℝ)..1, (tautHist X B v x - stepFn B v x) ^ 2 ≤
      (∫ x in (0:ℝ)..1, ρ x) + (16*k+8) * (ε*q) := by
  classical
  obtain ⟨m, t, ht, hB, hB'⟩ := hs.taut hX hn hε.le
  set w : ℕ → ℝ := fun i => v (t i, t (i+1)) with hw
  let u : ℝ × ℝ → ℝ := fun e => tallMass X B v e / (e.2-e.1) - v e
  obtain ⟨G, hG, hGi⟩ := bin_class ht hN hD hε hτ0 hτk hf
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq _ (hB 0 ht.pos) (t 0) ⟨le_rfl, ht.mono (Nat.le_succ 0)⟩)
  have h1 (x : ℝ) : (tautHist X B v x - stepFn B v x) ^ 2 = stepFn B u x * stepFn B u x := by
    rw [← sq]; congr 1
    simp only [tautHist, stepFn, u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ Ico e.1 e.2 <;> simp [hx]
  simp_rw [h1]
  rw [integral_stepFn_sq hs.part, ht.sum_bins hB hB']
  have hsub (i) (hi : i < m) : IntervalIntegrable ρ volume (t i) (t (i+1)) :=
    hρ.mono_set (by
      rw [uIcc_of_le (ht.mono (Nat.le_succ i)), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (ht.mem i hi.le).1 (ht.mem (i+1) hi).2)
  have hsum : ∑ i ∈ Finset.range m, (∫ x in t i..t (i+1), ρ x) = ∫ x in (0:ℝ)..1, ρ x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi => hsub i hi, ht.zero, ht.one]
  -- one bin
  have hbin (i) (hi : i ∈ Finset.range m) :
      u (t i, t (i+1)) * (path B u (t (i+1)) - path B u (t i)) ≤
        (∫ x in t i..t (i+1), ρ x) + if i ∈ G then 4*(ε*q) else 0 := by
    have hi := Finset.mem_range.mp hi
    have hl := sub_pos.mpr (ht.lt i hi)
    have ha := ht.mem i hi.le
    have hb := ht.mem (i+1) hi
    set K := topR w m i + topL w i with hK
    set l := t (i+1) - t i with hldef
    have e1 : path B u (t (i+1)) - path B u (t i) = u (t i, t (i+1)) * l := by
      rw [path_bin hs.part u (hB i hi) (x := t (i+1)) ⟨(ht.lt i hi).le, le_rfl⟩]; ring
    have e2 : u (t i, t (i+1)) = K*ε/l := by
      simp only [u]
      rw [tallMass_eq ht hX hB hB' hi, ht.lin_sub (i := i) hi ⟨le_rfl, (ht.lt i hi).le⟩
        ⟨(ht.lt i hi).le, le_rfl⟩, ← hldef, ← hK]
      field_simp; ring
    obtain ⟨A, hA⟩ : ∃ A, A = |K| := ⟨_, rfl⟩
    have e3 : u (t i, t (i+1)) * (path B u (t (i+1)) - path B u (t i)) = (A*ε)*(A*ε)/l := by
      rw [e1, e2, show A*ε*(A*ε) = A*A*ε*ε by ring, hA, abs_mul_abs_self]; field_simp
    have hR0 : 0 ≤ ∫ x in t i..t (i+1), ρ x :=
      intervalIntegral.integral_nonneg (ht.lt i hi).le fun x hx =>
        (sq_nonneg _).trans (hR x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
    have hite : 0 ≤ if i ∈ G then 4*(ε*q) else 0 := by split_ifs <;> positivity
    rw [e3]
    rcases tops_abs w m i with h0 | ⟨h2, h3⟩
    · rw [← hK] at h0; rw [hA, h0]; simp only [abs_zero, zero_mul, zero_div]; linarith
    rw [← hK, ← hA] at h2 h3
    -- bins that are bounded by R
    have good (hg : ∀ x ∈ Icc (t i) (t (i+1)), 2*ε ≤ R x * l) :
        (A*ε)*(A*ε)/l ≤ ∫ x in t i..t (i+1), ρ x := by
      have h4 := intervalIntegral.integral_mono_on (ht.lt i hi).le
        (intervalIntegrable_const (c := ((2*ε)/l)^2)) (hsub i hi) fun x hx => by
          refine le_trans ?_ (hR x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
          have := (div_le_iff₀ hl).mpr (hg x hx)
          gcongr
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hldef] at h4
      refine le_trans ?_ h4
      have h5 : A*ε*(A*ε) ≤ 2*ε*(2*ε) := by gcongr
      calc A*ε*(A*ε)/l ≤ 2*ε*(2*ε)/l := by gcongr
        _ = l * (2*ε/l)^2 := by field_simp
    by_cases hiG : i ∈ G
    · simp only [hiG, ite_true]
      rcases le_total (ε/2) (E (t i) (t (i+1))) with h4 | h4
      · refine (good fun x hx => ?_).trans (by linarith [mul_nonneg hε.le hq0])
        have := hD _ _ _ _ x ha.1 hb.2 le_rfl (ht.lt i hi).le le_rfl (ht.lt i hi) hx h4
        linarith
      · -- case (B)
        have h5 := ht.top_gap hN hi
        rw [← hK, ← hldef] at h5
        have h6 : |w i * l - ∫ s in t i..t (i+1), f s| ≤ q * l := by
          have h7 : w i * l - ∫ s in t i..t (i+1), f s = ∫ s in t i..t (i+1), (w i - f s) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hN.int_on ha.1 (ht.lt i hi).le hb.2), intervalIntegral.integral_const, smul_eq_mul]
            ring
          rw [h7]
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t i) (b := t (i+1))
            (f := fun s => w i - f s) (C := q) fun s hs => by
              rw [uIoc_of_le (ht.lt i hi).le] at hs
              exact hq _ (hB i hi) s ⟨hs.1.le, hs.2⟩
          rwa [Real.norm_eq_abs, abs_of_pos hl] at this
        have h8 : A*ε ≤ q*l + ε/2 := by
          have h9 : A*ε = |K*ε| := by rw [hA, abs_mul, abs_of_pos hε]
          rw [h9]
          have := abs_sub_abs_le_abs_sub (K*ε) (-(w i * l - ∫ s in t i..t (i+1), f s))
          rw [abs_neg, show K*ε - -(w i * l - ∫ s in t i..t (i+1), f s) =
            K*ε + w i * l - ∫ s in t i..t (i+1), f s by ring] at this
          linarith
        have h10 : A*ε ≤ 2*q*l := by nlinarith
        have h11 : A*ε*(A*ε)/l ≤ 4*(ε*q) := by
          rw [div_le_iff₀ hl]
          have h12 : A*ε ≤ 2*ε := by gcongr
          calc A*ε*(A*ε) ≤ 2*ε*(2*q*l) := by gcongr
            _ = _ := by ring
        linarith
    · simp only [hiG, ite_false, add_zero]
      rcases hGi i hi hiG with h4 | h4
      · rw [← hK] at h4; rw [hA, h4] at h2; norm_num at h2
      · exact good h4
  refine (Finset.sum_le_sum hbin).trans ?_
  rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((Finset.range m ∩ G).card : ℝ) ≤ 4*k+2 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hG
  have h3 : 0 ≤ 4*(ε*q) := by positivity
  nlinarith

end OracleCount.TautString
