module

public import PilotFine.LocalMax
public import GridCounts.GoodCells

/-! # The noise in short runs

In every dyadic cell i of depth d there is one variable R i that bounds the squared increments of
the centered count over all intervals in the cell, at all scales at once: over an interval shorter
than 2^(-d-j) the square is at most 9 ((21/20)^j + R i) times the variance. The sum of the R i has
mean of order 2^d. High moments pay for the choice among 2^j places. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1

theorem young_power {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (q : ℕ) : x ≤ a + x^(q+1)/a^q := by
  rcases le_total x a with h | h
  · have : 0 ≤ x^(q+1)/a^q := by positivity
    linarith
  · have h1 : a^q ≤ x^q := pow_le_pow_left₀ ha.le h q
    have h2 : x ≤ x^(q+1)/a^q := by
      rw [le_div_iff₀ (by positivity), pow_succ']
      exact mul_le_mul_of_nonneg_left h1 hx
    linarith

/-- A subcell of depth d+j that contains a given point of the cell i. -/
theorem subcell {d j i : ℕ} {u : ℝ} (h1 : left d i ≤ u) (h2 : u ≤ right d i) :
    ∃ c < 2^j, u ∈ Icc (left (d+j) (i*2^j+c)) (right (d+j) (i*2^j+c)) := by
  have e : (2^j:ℝ)*width (d+j) = width d := by
    unfold width; rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
  have e1 : left (d+j) (i*2^j) = left d i := by
    unfold left; push_cast; rw [mul_assoc, e]
  rcases h1.eq_or_lt with h | h
  · refine ⟨0, by positivity, ?_⟩
    rw [add_zero]
    exact ⟨by rw [e1]; exact h1, by rw [← h, ← e1]; exact (left_lt_right _ _).le⟩
  · have hu : 0 < u := (left_nonneg d i).trans_lt h
    have hw := width_pos d
    have hm := cellOf_mem (N := d+j) hu
    have h3 : cellOf (d+j) u/2^j = i := by
      rw [cellOf_div (Nat.le_add_left j d) hu, Nat.add_sub_cancel]
      have h4 := width_mul d
      push_cast at h4
      have h5 : (0:ℝ) < 2^d := by positivity
      refine cellOf_unique hu ?_ ?_
      · unfold left at h
        calc (i:ℝ) = i*width d*2^d := by rw [mul_assoc, mul_comm (width d), h4, mul_one]
          _ < u*2^d := by gcongr
      · unfold right left at h2
        push_cast at h2
        calc u*2^d ≤ ((i+1)*width d)*2^d := by gcongr
          _ = _ := by rw [mul_assoc, mul_comm (width d), h4, mul_one]
    refine ⟨cellOf (d+j) u%2^j, Nat.mod_lt _ (by positivity), ?_⟩
    have h6 : i*2^j + cellOf (d+j) u%2^j = cellOf (d+j) u := by
      rw [← h3]; exact Nat.div_add_mod' _ _
    rw [h6]
    exact Ioc_subset_Icc_self hm

theorem noise_total : ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    0 < T → Scales n T d J →
    ∃ R : ℕ → (Fin n → ℝ) → ℝ, (∀ i X, 0 ≤ R i X) ∧
      Integrable (fun X => ∑ i ∈ Finset.range (2^d), R i X) (iidLaw (densLaw f) n) ∧
      ∫ X, ∑ i ∈ Finset.range (2^d), R i X ∂iidLaw (densLaw f) n ≤ M*T ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i < 2^d, ∀ j ≤ J, ∀ u u', left d i ≤ u → u ≤ u' →
        u' ≤ right d i → u' - u ≤ width (d+j) →
        (disc f X u' - disc f X u)^2 ≤ 9*((21/20:ℝ)^j + R i X)*((n:ℝ)*width (d+j)) := by
  obtain ⟨M, hM, hosc⟩ := cell_osc 21
  refine ⟨10*M, by positivity, fun {f g} hf n T d J hT hs => ?_⟩
  have := hf.prob
  have hn' : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn'
  have hex (j k : ℕ) (hj : j ≤ J) (hk : k < 2^(d+j)) :=
    hosc hf n (d+j) hn (hs.half j hj) (hs.count j hj) k hk
  choose! K hK using hex
  have hidx {i j c : ℕ} (hi : i < 2^d) (hc : c < 2^j) : i*2^j+c < 2^(d+j) := by
    rw [pow_add]
    calc i*2^j+c < i*2^j+2^j := by omega
      _ = (i+1)*2^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  let S (i : ℕ) (X : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.range (J+1), ∑ c ∈ Finset.range (2^j),
    K j (i*2^j+c) X^21/((21/20:ℝ)^j)^20
  have hpow (i : ℕ) (hi : i < 2^d) (j : ℕ) (hj : j ∈ Finset.range (J+1)) (c : ℕ)
      (hc : c ∈ Finset.range (2^j)) := hK j (i*2^j+c) (Finset.mem_range_succ_iff.mp hj)
        (hidx hi (Finset.mem_range.mp hc))
  let R (i : ℕ) (X : Fin n → ℝ) : ℝ := if i < 2^d then S i X else 0
  have hRS (i) (hi : i ∈ Finset.range (2^d)) (X) : R i X = S i X :=
    ite_eq_left (Finset.mem_range.mp hi)
  have hSi (i : ℕ) (hi : i < 2^d) : Integrable (S i) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun c hc =>
      (hpow i hi j hj c hc).2.1.div_const _
  have hterm (i : ℕ) (hi : i < 2^d) (X) (j) (hj : j ∈ Finset.range (J+1)) (c)
      (hc : c ∈ Finset.range (2^j)) : 0 ≤ K j (i*2^j+c) X^21/((21/20:ℝ)^j)^20 := by
    have := (hpow i hi j hj c hc).1 X
    positivity
  have hR0 (i X) : 0 ≤ R i X := by
    unfold R
    split
    · next hi =>
        exact Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun c hc => hterm i hi X j hj c hc
    · exact le_rfl
  have hsum : (fun X => ∑ i ∈ Finset.range (2^d), R i X) =
      fun X => ∑ i ∈ Finset.range (2^d), S i X :=
    funext fun X => Finset.sum_congr rfl fun i hi => hRS i hi X
  refine ⟨R, hR0, ?_, ?_, ?_⟩
  · rw [hsum]
    exact integrable_finsetSum _ fun i hi => hSi i (Finset.mem_range.mp hi)
  · rw [hsum, integral_finsetSum _ fun i hi => hSi i (Finset.mem_range.mp hi)]
    have h1 (i : ℕ) (hi : i < 2^d) : ∫ X, S i X ∂iidLaw (densLaw f) n ≤ 5*M := by
      unfold S
      rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun c hc =>
        (hpow i hi j hj c hc).2.1.div_const _]
      calc _ ≤ ∑ j ∈ Finset.range (J+1), (4/5:ℝ)^j*M := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [integral_finsetSum _ fun c hc => (hpow i hi j hj c hc).2.1.div_const _]
            calc _ ≤ ∑ c ∈ Finset.range (2^j), M/((21/20:ℝ)^j)^20 := by
                  refine Finset.sum_le_sum fun c hc => ?_
                  rw [integral_div]
                  exact div_le_div_of_nonneg_right (hpow i hi j hj c hc).2.2.1 (by positivity)
              _ = (2/(21/20:ℝ)^20)^j*M := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow (2:ℝ), ← pow_mul,
                    ← pow_mul, mul_comm j 20, Nat.cast_pow, Nat.cast_ofNat]
                  ring
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ j) hM
                  norm_num
        _ = (∑ j ∈ Finset.range (J+1), (4/5:ℝ)^j)*M := by rw [Finset.sum_mul]
        _ ≤ 5*M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          linarith only [geom_sum_mul (4/5:ℝ) (J+1), show (0:ℝ) ≤ (4/5:ℝ)^(J+1) by positivity]
    refine (Finset.sum_le_sum fun i hi => h1 i (Finset.mem_range.mp hi)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith [hs.root]
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j k : ℕ, j ≤ J → k < 2^(d+j) →
        ∀ x ∈ Icc (left (d+j) k) (right (d+j) k),
        (disc f X x - disc f X (left (d+j) k))^2 ≤ K j k X*((n:ℝ)*width (d+j)) := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
      by_cases h : j ≤ J ∧ k < 2^(d+j)
      · filter_upwards [(hK j k h.1 h.2).2.2.2] with X hX _ _ using hX
      · exact ae_of_all _ fun X h1 h2 => (h ⟨h1, h2⟩).elim
    filter_upwards [hall] with X hX i hi j hj u u' h1 h2 h3 h4
    have hj' : j ∈ Finset.range (J+1) := Finset.mem_range_succ_iff.mpr hj
    set ρ := (21/20:ℝ)^j
    have hρ : 0 < ρ := by positivity
    set v := (n:ℝ)*width (d+j)
    have hv : 0 < v := mul_pos hn' (width_pos _)
    have hbd (c : ℕ) (hc : c < 2^j) : K j (i*2^j+c) X ≤ ρ + R i X := by
      have hc' := Finset.mem_range.mpr hc
      refine (young_power ((hpow i hi j hj' c hc').1 X) hρ 20).trans ?_
      refine add_le_add le_rfl ?_
      rw [hRS i (Finset.mem_range.mpr hi)]
      exact (Finset.single_le_sum (fun c hc => hterm i hi X j hj' c hc) hc').trans
        (Finset.single_le_sum (f := fun j => ∑ c ∈ Finset.range (2^j),
          K j (i*2^j+c) X^21/((21/20:ℝ)^j)^20)
          (fun j hj => Finset.sum_nonneg fun c hc => hterm i hi X j hj c hc) hj')
    set Q := ρ + R i X
    have hQ : 0 ≤ Q := by have := hR0 i X; positivity
    have hd (c : ℕ) (hc : c < 2^j) (x : ℝ)
        (hx : x ∈ Icc (left (d+j) (i*2^j+c)) (right (d+j) (i*2^j+c))) :
        |disc f X x - disc f X (left (d+j) (i*2^j+c))| ≤ √(Q*v) := by
      refine Real.abs_le_sqrt ((hX j _ hj (hidx hi hc) x hx).trans ?_)
      exact mul_le_mul_of_nonneg_right (hbd c hc) hv.le
    have hfin (h : |disc f X u' - disc f X u| ≤ 3*√(Q*v)) :
        (disc f X u' - disc f X u)^2 ≤ 9*Q*v := by
      rw [← sq_abs]
      calc _ ≤ (3*√(Q*v))^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]; ring
    apply hfin
    have hsq := sqrt_nonneg (Q*v)
    obtain ⟨c, hc, hu⟩ := subcell (j := j) h1 (h2.trans h3)
    have a1 := abs_le.mp (hd c hc u hu)
    rcases le_or_gt u' (right (d+j) (i*2^j+c)) with h5 | h5
    · have a2 := abs_le.mp (hd c hc u' ⟨hu.1.trans h2, h5⟩)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · have hw := right_sub_left (d+j) (i*2^j+c)
      have hw' := right_sub_left (d+j) (i*2^j+(c+1))
      have e0 : right (d+j) (i*2^j+c) = left (d+j) (i*2^j+(c+1)) := rfl
      have hc1 : c+1 < 2^j := by
        by_contra hge
        have hce : c+1 = 2^j := by omega
        have e : (2^j:ℝ)*width (d+j) = width d := by
          unfold width; rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
        have : right (d+j) (i*2^j+c) = right d i := by
          rw [e0, hce]; unfold right left; push_cast; rw [← e]; ring
        linarith
      have a2 := abs_le.mp (hd (c+1) hc1 u' ⟨by rw [← e0]; exact h5.le, by linarith [hu.2]⟩)
      have a3 := abs_le.mp (hd c hc (right (d+j) (i*2^j+c)) ⟨by linarith [hu.1, hu.2], le_rfl⟩)
      rw [e0] at a3
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end OracleCount.PilotFine
