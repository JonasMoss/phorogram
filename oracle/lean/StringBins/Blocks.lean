module

public import BrownianRange.Charge
import Mathlib.Tactic

/-! # A partition with two edges per block

Cut [0,(n+2)L] into blocks of length L. In each block other than the first and the last take the
first and the last zero of the residual R as edges. This gives at most 2n+1 bins. The increments cost
at most the energy of the smoothed path. A bin inside a block has length at most L, and a bin across
the end t of a block has no zero of R inside. Its cube is at most the charge ψ of t. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringBins
open AlmostSure BrownianC BrownianRange

variable {w R p : ℝ → ℝ} {ψ : ℕ → ℝ} {L ε u v x y z t : ℝ} {k n : ℕ} {B : Bins}

/-- Every interval around (k+1)L without zeros of R inside has a cube of at most ψ k. -/
def Charged (R : ℝ → ℝ) (L : ℝ) (ψ : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ u v, 0 ≤ u → u ≤ (k+1)*L → (k+1)*L ≤ v → v ≤ (n+2)*L →
    (∀ y ∈ Ioo u v, R y ≠ 0) → (v-u)^3 ≤ ψ k

/-- The noise of a bin whose ends need not be zeros of R. -/
theorem noise_le (hp : Continuous p) (hg : ∀ t, HasDerivAt (fun t => w t - R t) (p t) t)
    (hε : 0 < ε) (huv : u < v) :
    (w v - w u)^2/(v-u) ≤ (1+ε)*(∫ t in u..v, p t^2) + (1+1/ε)*(R v - R u)^2/(v-u) := by
  have hd := sub_pos.2 huv
  have h1 := energy (w := fun t => w t - R t) (R := fun _ => 0) (p := p) hp
    (fun t => by simpa using hg t) huv rfl rfl
  have h2 : (w v - w u)^2 ≤ (1+ε)*((w v - R v) - (w u - R u))^2 + (1+1/ε)*(R v - R u)^2 := by
    set a := (w v - R v) - (w u - R u)
    set c := R v - R u
    have e : w v - w u = a + c := by simp only [a, c]; ring
    have h3 : 0 ≤ (ε*a - c)^2/ε := by positivity
    have h4 : (ε*a - c)^2/ε = ε*a^2 - 2*a*c + 1/ε*c^2 := by field_simp; ring
    rw [e]; linarith
  calc _ ≤ ((1+ε)*((w v - R v) - (w u - R u))^2 + (1+1/ε)*(R v - R u)^2)/(v-u) := by gcongr
    _ = (1+ε)*(((w v - R v) - (w u - R u))^2/(v-u)) + (1+1/ε)*(R v - R u)^2/(v-u) := by ring
    _ ≤ _ := by gcongr

theorem cube_add (hx : 0 ≤ x) (hy : 0 ≤ y) : (x+y)^3 ≤ 4*x^3 + 4*y^3 := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

/-- The first and the last zero in an interval. -/
theorem ends_zero (hR : Continuous R) {a b : ℝ} (h : ∃ z ∈ Icc a b, R z = 0) :
    ∃ d g, a ≤ d ∧ d ≤ g ∧ g ≤ b ∧ R d = 0 ∧ R g = 0 ∧ (∀ y ∈ Ico a d, R y ≠ 0) ∧
      ∀ y ∈ Ioc g b, R y ≠ 0 := by
  have hc : IsCompact (Icc a b ∩ R ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hR)
  have hne : (Icc a b ∩ R ⁻¹' {0}).Nonempty := h
  obtain ⟨d, hd, hd'⟩ := hc.exists_isLeast hne
  obtain ⟨g, hg, hg'⟩ := hc.exists_isGreatest hne
  refine ⟨d, g, hd.1.1, hd' hg, hg.1.2, hd.2, hg.2, fun y hy h0 => ?_, fun y hy h0 => ?_⟩
  · exact absurd (hd' ⟨⟨hy.1, hy.2.le.trans hd.1.2⟩, h0⟩) (not_le.2 hy.2)
  · exact absurd (hg' ⟨⟨hg.1.1.trans hy.1.le, hy.2⟩, h0⟩) (not_le.2 hy.1)

theorem snoc_cost (hB : PartOn 0 z B) (h : z < v) :
    ∑ e ∈ insert (z,v) B, pinCost w e = pinCost w (z,v) + ∑ e ∈ B, pinCost w e :=
  Finset.sum_insert (part_new hB h)

section
variable (hL : 0 < L) (hε : 0 < ε) (hp : Continuous p) (hR : Continuous R)
  (hg : ∀ t, HasDerivAt (fun t => w t - R t) (p t) t) (hψ0 : ∀ k, 0 ≤ ψ k) (hψ : Charged R L ψ n)
include hL hε hp hR hg hψ0 hψ

omit hR hψ0 hψ in
/-- One bin that starts at 0 or at a zero and ends at a zero or at T. -/
theorem bin_noise (hzv : L ≤ v ∧ z < v) (hz : z = 0 ∨ R z = 0) (hz' : z = 0 ∨ v - z ≥ L ∨ R v = 0)
    {T : ℝ} (hv : v = T ∨ R v = 0) :
    (w v - w z)^2/(v-z) ≤ (1+ε)*(∫ t in z..v, p t^2) +
      if z = 0 ∨ v = T then (1+1/ε)*(2*R 0^2 + 2*R T^2)/L else 0 := by
  refine (noise_le hp hg hε hzv.2).trans (add_le_add le_rfl ?_)
  by_cases h0 : R v = 0 ∧ R z = 0
  · rw [h0.1, h0.2]; simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div]
    split_ifs <;> positivity
  have hlen : L ≤ v - z := by
    rcases hz' with h | h | h
    · rw [h]; linarith [hzv.1]
    · exact h
    · rcases hz with h1 | h1
      · rw [h1]; linarith [hzv.1]
      · exact absurd ⟨h, h1⟩ h0
  have hc : z = 0 ∨ v = T := by
    by_contra hc
    rw [not_or] at hc
    exact h0 ⟨hv.resolve_left hc.2, hz.resolve_left hc.1⟩
  rw [ite_eq_left hc]
  have h1 : (R v - R z)^2 ≤ 2*R 0^2 + 2*R T^2 := by
    have a1 : R v^2 ≤ R T^2 := by
      rcases hv with rfl | h
      · exact le_rfl
      · rw [h]; simpa using sq_nonneg (R T)
    have a2 : R z^2 ≤ R 0^2 := by
      rcases hz with rfl | h
      · exact le_rfl
      · rw [h]; simpa using sq_nonneg (R 0)
    nlinarith [sq_nonneg (R v + R z)]
  gcongr

/-- The state after k blocks. -/
theorem blocks (hk : k ≤ n) : ∃ z B, PartOn 0 z B ∧ B.card ≤ 2*k ∧ z ≤ (k+1)*L ∧
    (z = 0 ∨ L ≤ z ∧ R z = 0) ∧ (∀ y ∈ Ioo z ((k+1)*L), L < y → R y ≠ 0) ∧
    ∑ e ∈ B, pinCost w e ≤ (1+ε)*(∫ t in (0:ℝ)..z, p t^2) + k*(L^3/12) +
      (∑ j ∈ Finset.range k, ψ j)/12 +
      if z = 0 then 0 else (1+1/ε)*(2*R 0^2 + 2*R ((n+2)*L)^2)/L + (4*L^3 + 4*ψ 0)/12 := by
  have hc : Continuous fun t => p t^2 := by fun_prop
  induction k with
  | zero =>
    refine ⟨0, ∅, part_empty, by simp, by simpa using hL.le, .inl rfl, fun y hy hy' => ?_, ?_⟩
    · have := hy.2; simp only [Nat.cast_zero, zero_add, one_mul] at this; linarith
    · simp
  | succ k ih =>
    obtain ⟨z, B, hB, hcard, hzt, hz, hq, hcost⟩ := ih (by omega)
    have hz0 : 0 ≤ z := by rcases hz with h | h; exacts [h.ge, hL.le.trans h.1]
    have hk1 : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have ht : ((k:ℝ)+1+1)*L = (k+1)*L + L := by ring
    have hLt : L ≤ (k+1)*L := by nlinarith
    have hT : ((k:ℝ)+1+1)*L + L ≤ (n+2)*L := by nlinarith
    have hsum : ∑ j ∈ Finset.range (k+1), ψ j = (∑ j ∈ Finset.range k, ψ j) + ψ k :=
      Finset.sum_range_succ _ _
    have hL3 : 0 < L^3 := by positivity
    push_cast
    by_cases hh : ∃ y ∈ Icc ((k+1)*L) ((k+1)*L+L), R y = 0
    swap
    · refine ⟨z, B, hB, by omega, by linarith, hz, fun y hy hy' h0 => ?_, ?_⟩
      · rcases lt_or_ge y ((k+1)*L) with h | h
        · exact hq y ⟨hy.1, h⟩ hy' h0
        · exact hh ⟨y, ⟨h, by linarith [hy.2]⟩, h0⟩
      · rw [hsum]; linarith [hψ0 k]
    obtain ⟨d, g, h1, h2, h3, h4, h5, h6, h7⟩ := ends_zero hR hh
    set Q := (1+1/ε)*(2*R 0^2 + 2*R ((n+2)*L)^2)/L + (4*L^3 + 4*ψ 0)/12 with hQ
    have hQ0 : 0 ≤ (1+1/ε)*(2*R 0^2 + 2*R ((n+2)*L)^2)/L := by positivity
    have hd0 : 0 < d := by linarith
    -- the bin across the end of the block
    obtain ⟨B₁, hB₁, hc₁, hs₁⟩ : ∃ B₁, PartOn 0 d B₁ ∧ B₁.card ≤ 2*k+1 ∧
        ∑ e ∈ B₁, pinCost w e ≤ (1+ε)*(∫ t in (0:ℝ)..d, p t^2) + k*(L^3/12) +
          (∑ j ∈ Finset.range (k+1), ψ j)/12 + Q := by
      rcases (hzt.trans h1).eq_or_lt with rfl | hlt
      · refine ⟨B, hB, by omega, ?_⟩
        rw [ite_eq_right hd0.ne'] at hcost
        rw [hsum]; linarith [hψ0 k]
      refine ⟨insert (z,d) B, part_snoc hB hz0 hlt, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      rw [snoc_cost hB hlt]
      have hn := bin_noise (T := (n+2)*L) hL hε hp hg (z := z) (v := d) ⟨by linarith, hlt⟩
        (hz.imp id fun h => h.2) (.inr (.inr h4)) (.inr h4)
      have hdT : ¬ d = (n+2)*L := by intro h; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 z)
        (hc.intervalIntegrable z d), mul_add]
      simp only [hdT, or_false] at hn
      have e : pinCost w (z,d) = (d-z)^3/12 + (w d - w z)^2/(d-z) := rfl
      rw [e, hsum]
      rcases hz with rfl | ⟨hz1, hz2⟩
      · rw [ite_eq_left rfl] at hn hcost
        have h8 : (d-L)^3 ≤ ψ 0 := by
          refine hψ 0 (Nat.zero_le _) L d hL.le (by simp) (by simp; linarith) (by linarith) fun y hy => ?_
          rcases lt_or_ge y ((k+1)*L) with h | h
          · exact hq y ⟨by linarith [hy.1], h⟩ hy.1
          · exact h6 y ⟨h, hy.2⟩
        have h9 := cube_add hL.le (show 0 ≤ d - L by linarith)
        rw [show L + (d-L) = d - 0 by ring] at h9
        simp only [hQ]; linarith [hψ0 k]
      · have hz3 : z ≠ 0 := by linarith
        rw [ite_eq_right hz3] at hn hcost
        have h8 : (d-z)^3 ≤ ψ k := by
          refine hψ k (by omega) z d hz0 hzt h1 (by linarith) fun y hy => ?_
          rcases lt_or_ge y ((k+1)*L) with h | h
          · exact hq y ⟨hy.1, h⟩ (by linarith [hy.1])
          · exact h6 y ⟨h, hy.2⟩
        linarith
    -- the bin inside the block
    have hg0 : 0 < g := by linarith
    refine ⟨g, if d < g then insert (d,g) B₁ else B₁, ?_, ?_, by linarith, .inr ⟨by linarith, h5⟩,
      fun y hy _ => h7 y ⟨hy.1, by linarith [hy.2]⟩, ?_⟩
    · split_ifs with h
      · exact part_snoc hB₁ hd0.le h
      · rwa [← le_antisymm h2 (not_lt.1 h)]
    · split_ifs with h
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · omega
    rw [ite_eq_right hg0.ne']
    split_ifs with h
    · rw [snoc_cost hB₁ h, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d g), mul_add]
      have hn := bin_noise (T := (n+2)*L) hL hε hp hg (z := d) (v := g) ⟨by linarith, h⟩
        (.inr h4) (.inr (.inr h5)) (.inr h5)
      have hgT : ¬ g = (n+2)*L := by intro h; linarith
      simp only [hgT, hd0.ne', or_false, ite_false] at hn
      have e : pinCost w (d,g) = (g-d)^3/12 + (w g - w d)^2/(g-d) := rfl
      have h8 : (g-d)^3 ≤ L^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      rw [e]; linarith
    · rw [← le_antisymm h2 (not_lt.1 h)]; linarith

/-- **The partition.** It has at most 2n+1 bins. -/
theorem partition : ∃ B, PartOn 0 ((n+2)*L) B ∧ B.card ≤ 2*n+1 ∧
    ∑ e ∈ B, pinCost w e ≤ (1+ε)*(∫ t in (0:ℝ)..(n+2)*L, p t^2) + n*(L^3/12) +
      (∑ j ∈ Finset.range n, ψ j)/12 +
      (2*((1+1/ε)*(2*R 0^2 + 2*R ((n+2)*L)^2)/L) + 4*L^3 + ψ 0 + ψ n) := by
  have hc : Continuous fun t => p t^2 := by fun_prop
  obtain ⟨z, B, hB, hcard, hzt, hz, hq, hcost⟩ := blocks hL hε hp hR hg hψ0 hψ (le_refl n)
  have hz0 : 0 ≤ z := by rcases hz with h | h; exacts [h.ge, hL.le.trans h.1]
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hT : ((n:ℝ)+2)*L = (n+1)*L + L := by ring
  have hLn : L ≤ (n+1)*L := by nlinarith
  have hlt : z < (n+2)*L := by linarith
  refine ⟨insert (z,(n+2)*L) B, part_snoc hB hz0 hlt,
    (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  rw [snoc_cost hB hlt, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z _), mul_add]
  have hn := bin_noise (T := (n+2)*L) hL hε hp hg (z := z) (v := (n+2)*L) ⟨by linarith, hlt⟩
    (hz.imp id fun h => h.2) (.inr (.inl (by linarith))) (.inl rfl)
  rw [ite_eq_left (.inr rfl)] at hn
  have e : pinCost w (z,(n+2)*L) = ((n+2)*L-z)^3/12 + (w ((n+2)*L) - w z)^2/((n+2)*L-z) := rfl
  have hQ0 : 0 ≤ (1+1/ε)*(2*R 0^2 + 2*R ((n+2)*L)^2)/L := by positivity
  have hL3 : 0 < L^3 := by positivity
  rw [e]
  rcases hz with rfl | ⟨hz1, hz2⟩
  · rw [ite_eq_left rfl] at hcost
    have h8 : ((n+1)*L-L)^3 ≤ ψ 0 := by
      refine hψ 0 (Nat.zero_le _) L _ hL.le (by simp) (by simpa using hLn) (by linarith) fun y hy => ?_
      exact hq y ⟨by linarith [hy.1], hy.2⟩ hy.1
    have h9 := cube_add (show 0 ≤ 2*L by linarith) (show 0 ≤ (n+1)*L - L by linarith)
    rw [show 2*L + ((n+1)*L - L) = (n+2)*L - 0 by ring, mul_pow] at h9
    linarith [hψ0 n, hψ0 0]
  · rw [ite_eq_right (by linarith : z ≠ 0)] at hcost
    have h8 : ((n+1)*L-z)^3 ≤ ψ n := by
      refine hψ n le_rfl z _ hz0 hzt le_rfl (by linarith) fun y hy => ?_
      exact hq y hy (by linarith [hy.1])
    have h9 := cube_add hL.le (show 0 ≤ (n+1)*L - z by linarith)
    rw [show L + ((n+1)*L - z) = (n+2)*L - z by ring] at h9
    linarith [hψ0 n, hψ0 0]

end

end OracleCount.StringBins
