module

public import WeakTrend.Sample
public import WeakTrend.Paths
import Mathlib.Tactic

/-! # Cuts at the zeros of the counting path

If all cuts are at points where the empirical and the true distribution function agree, every bin
has the height of the mean of the density, and only the bias is left. -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j : ℕ} {b : ℝ} {X : Fin n → ℝ} {l : List ℕ}

/-- The bins between consecutive zeros. -/
def zeroBins (b : ℝ) (n : ℕ) (l : List ℕ) : Bins := by
  classical
  exact ((spots n).filter fun p => Cons p.2 p.1 l).image fun p => (tk b n p.2, tk b n (p.2+p.1))

theorem mem_zeroBins {e : ℝ × ℝ} : e ∈ zeroBins b n l ↔
    ∃ p ∈ spots n, Cons p.2 p.1 l ∧ (tk b n p.2, tk b n (p.2+p.1)) = e := by
  simp [zeroBins, and_assoc]

theorem tk_le (hb : |b| < 2) (hn : 0 < n) (hj : j ≤ n) (hij : i ≤ j) : tk b n i ≤ tk b n j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (tk_lt hb hn hj h).le

theorem zeroBins_free (hb : |b| < 2) (hn : 0 < n) (hl : At0 0 n l) :
    FreePartition (zeroBins b n l) := by
  classical
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨p, hp, _, rfl⟩ := mem_zeroBins.mp he
    have hp := mem_spots.mp hp
    exact ⟨(tk_mem hn (by omega)).1, tk_lt hb hn hp.2 (by omega), (tk_mem hn hp.2).2⟩
  · obtain ⟨p, hp, h1, rfl⟩ := mem_zeroBins.mp he
    obtain ⟨p', hp', h2, rfl⟩ := mem_zeroBins.mp hd
    have hp := mem_spots.mp hp
    have hp' := mem_spots.mp hp'
    by_cases h3 : p.2 + p.1 ≤ p'.2
    · exact .inr (.inl (tk_le hb hn (by omega) h3))
    by_cases h4 : p'.2 + p'.1 ≤ p.2
    · exact .inr (.inr (tk_le hb hn (by omega) h4))
    have h5 := h1.unique h2 (k := max p.2 p'.2 + 1) (by omega) (by omega) (by omega) (by omega)
    rw [h5.1, h5.2]; exact .inl rfl
  · have hex : ∃ j, j ≤ n ∧ At0 0 j l ∧ t < tk b n j := ⟨n, le_rfl, hl, by rw [tk_one hb hn]; exact ht.2⟩
    obtain ⟨a1, a2, a3⟩ := Nat.find_spec hex
    set j := Nat.find hex
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
      rw [h, tk_zero hb hn] at a3; exact a3.not_ge ht.1
    have h00 : At0 0 0 l := by simp [At0]
    have b1 : At0 0 (Nat.findGreatest (fun i => At0 0 i l) (j-1)) l :=
      Nat.findGreatest_spec (P := fun i => At0 0 i l) (Nat.zero_le _) h00
    have b2 : Nat.findGreatest (fun i => At0 0 i l) (j-1) ≤ j-1 := Nat.findGreatest_le _
    have b3 : ∀ k, Nat.findGreatest (fun i => At0 0 i l) (j-1) < k → k ≤ j-1 → ¬ At0 0 k l :=
      fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
    set i := Nat.findGreatest (fun i => At0 0 i l) (j-1)
    have hij : i + (j-i) = j := by omega
    refine ⟨(tk b n i, tk b n j), mem_zeroBins.mpr ⟨⟨j-i, i⟩, mem_spots.mpr ⟨by simp only; omega,
      by simp only; omega⟩, ⟨b1, by simp only; omega, (at0_drop b1 _).mpr (by rwa [hij]), fun k k1 k2 k3 => ?_⟩, by
        simp only [hij]⟩, ?_, a3⟩
    · simp only at k2
      exact b3 (i+k) (by omega) (by omega) ((at0_drop b1 _).mp k3)
    · by_contra h
      exact Nat.find_min hex (show i < j by omega) ⟨by omega, b1, not_le.mp h⟩

/-- A sum over the bins between the zeros is a sum over the gaps. -/
theorem zeroBins_sum (hb : |b| < 2) (hn : 0 < n) (l : List ℕ) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ zeroBins b n l, φ e =
      ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * φ (tk b n p.2, tk b n (p.2+p.1)) := by
  classical
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (tk b n p.2, tk b n (p.2+p.1)))
      ((spots n).filter fun p => Cons p.2 p.1 l : Finset _) := by
    intro p hp q hq h
    have hp := mem_spots.mp (mem_filter.mp (mem_coe.mp hp)).1
    have hq := mem_spots.mp (mem_filter.mp (mem_coe.mp hq)).1
    have inj (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (h : tk b n i = tk b n j) : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (tk_lt hb hn hj h').ne
      · exact h'
      · exact absurd h (tk_lt hb hn hi h').ne'
    have e1 := inj _ _ (by omega) (by omega) (Prod.mk.inj h).1
    have e2 := inj _ _ hp.2 hq.2 (Prod.mk.inj h).2
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at e1 e2
    obtain rfl := e1
    obtain rfl : p1 = q1 := by omega
    rfl
  have e : zeroBins b n l = ((spots n).filter fun p => Cons p.2 p.1 l).image
      fun p => (tk b n p.2, tk b n (p.2+p.1)) := by ext x; simp [mem_zeroBins, and_assoc]
  rw [e, sum_image hinj, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : Cons p.2 p.1 l
  · rw [ind_true h, ite_eq_left h, one_mul]
  · rw [ind_false h, ite_eq_right h, zero_mul]

/-- **The oracle does at least as well as the cuts at the zeros.** -/
theorem oracle_upper (hb : |b| < 2) (hn : 0 < n) (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1) :
    oracleLoss (wline b) X ≤ b^2/12 * (1/((1-|b|/2)^3 * (n:ℝ)^3)) * gapCubes n (lst b hn X) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < 1-|b|/2 := by linarith
  have hz (i : ℕ) (hi : i ≤ n) (h : At0 0 i (lst b hn X)) : leftCDF X (tk b n i) = (i:ℝ)/n := by
    have h1 := ht_eq hb hn hi hX
    rw [at0_iff.mp h, Int.cast_zero] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hn0.ne'
    rw [← tk_eq (b := b) hn hi]; linarith
  have hlast : At0 0 n (lst b hn X) := by
    unfold At0
    rw [lst, cnt_take _ le_rfl, filter_true_of_mem fun r _ => (cellOf b hn (X r)).2, card_univ,
      Fintype.card_fin, add_zero]
  have hP := zeroBins_free hb hn hlast
  refine (oracleLoss_le _ X hP).trans ?_
  rw [hP.histLoss_cont X (wline_cont b), lossOf]
  have key : ∀ p ∈ (spots n).filter fun p => Cons p.2 p.1 (lst b hn X),
      binLossOf (wline b) X (tk b n p.2) (tk b n (p.2+p.1)) ≤
        b^2/12 * (1/((1-|b|/2)^3 * (n:ℝ)^3)) * (p.1:ℝ)^3 := by
    intro p hp
    obtain ⟨hp, h1⟩ := mem_filter.mp hp
    have hp := mem_spots.mp hp
    have hlt := tk_lt hb hn (b := b) hp.2 (show p.2 < p.2+p.1 by omega)
    have h3 : (1-|b|/2)*(tk b n (p.2+p.1) - tk b n p.2) ≤ (p.1:ℝ)/n := by
      refine (wcdf_ge (tk_mem hn (by omega)) (tk_mem hn hp.2) hlt.le).trans_eq ?_
      rw [tk_eq hn hp.2, tk_eq hn (by omega)]; push_cast; ring
    rw [wbin hlt, sampleMass_eq X hlt.le, hz _ hp.2 h1.right, hz _ (by omega) h1.1, tk_eq hn hp.2,
      tk_eq hn (by omega), sub_self]
    have h4 : (tk b n (p.2+p.1) - tk b n p.2) ≤ (p.1:ℝ)/((1-|b|/2)*n) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hn0] at h3; linarith
    have h5 := pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) h4 3
    calc _ = b^2/12*(tk b n (p.2+p.1) - tk b n p.2)^3 := by ring
      _ ≤ b^2/12*((p.1:ℝ)/((1-|b|/2)*n))^3 := by gcongr
      _ = _ := by rw [div_pow, mul_pow]; ring
  rw [zeroBins_sum hb hn, gapCubes, mul_sum]
  refine sum_le_sum fun p hp => ?_
  by_cases h : Cons p.2 p.1 (lst b hn X)
  · rw [ind_true h, one_mul, one_mul]; exact key p (mem_filter.mpr ⟨hp, h⟩)
  · rw [ind_false h]; simp

end OracleCount.WeakTrend
