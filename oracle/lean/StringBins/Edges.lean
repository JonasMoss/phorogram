import StringBins.SamplePeak
import TautString.NearString
import Mathlib.Tactic

/-! # An edge of the string near x is an event of the distribution function

Let F be strictly concave near x and the sample quiet, as in `TautString.Near`. The slopes of the string
at x-ρ and x+ρ differ if and only if the event `PeakAt` of the empirical distribution function occurs
(`edge_iff`). -/

open Set
noncomputable section
namespace OracleCount.StringBins
open TautString

variable {m i j k : ℕ} {ε h δ κ ρ x y z c : ℝ} {L U S F : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {t w : ℕ → ℝ}

/-- Within h of x the string turns down at each knot, and it touches L - ε there. This also holds at
the ends of the piece i, which are within h of x. -/
structure Turns (L S : ℝ → ℝ) (ε x h : ℝ) (m i : ℕ) (t w : ℕ → ℝ) : Prop where
  first : x - h < t i
  last : t (i+1) < x + h
  touch1 : S (t i) = L (t i) - ε
  touch2 : S (t (i+1)) = L (t (i+1)) - ε
  down : ∀ r, 0 < r → r < m → |t r - x| ≤ h → w r < w (r-1) ∧ S (t r) = L (t r) - ε

/-- This follows the steps 1 to 3 of `above_of_quiet`. -/
theorem turns_of_quiet (T : Taut L U S ε m t w) (H : Errors L U F E) (hB : Bend F x δ κ)
    (Q : Quiet E ε x h δ κ) (hε : 0 < ε) (hκ : 0 < κ) (hh : 0 < h) (hhδ : h ≤ δ)
    (hεδ : 20*ε ≤ κ*δ^2) (h0 : 0 < x - 3*δ) (h1 : x + 3*δ < 1) (hi : i < m)
    (hx : x ∈ Ioo (t i) (t (i+1))) : Turns L S ε x h m i t w := by
  have hδ : 0 < δ := hh.trans_le hhδ
  have hlin {a b : ℝ} (ha : a ∈ Icc (t i) (t (i+1))) (hb : b ∈ Icc (t i) (t (i+1))) :
      S ((a+b)/2) = (S a + S b)/2 := by
    rw [T.lin i hi a ha, T.lin i hi b hb, T.lin i hi ((a+b)/2)
      ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩]; ring
  have hxI : x ∈ Icc (t i) (t (i+1)) := ⟨hx.1.le, hx.2.le⟩
  have hb1 : t (i+1) < x + δ := by
    by_contra! h2
    exact no_long T H hB Q hh hhδ hεδ h0 h1 (.inl ⟨rfl, rfl⟩)
      (hlin hxI ⟨by linarith [hx.1], h2⟩)
  have ha1 : x - δ < t i := by
    by_contra! h2
    exact no_long T H hB Q hh hhδ hεδ h0 h1 (.inr ⟨rfl, rfl⟩)
      (hlin ⟨h2, by linarith [hx.2]⟩ hxI)
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h2
    · rw [T.zero] at ha1; linarith
    · exact h2
  have him : i + 1 < m := by
    rcases (show i + 1 ≤ m from hi).eq_or_lt with h2 | h2
    · rw [h2, T.one] at hb1; linarith
    · exact h2
  have hSa : S (t i) = L (t i) - ε := by
    have h2 := T.turn (i-1) (by omega)
    rw [Nat.sub_add_cancel hi0] at h2
    rcases h2 with h2 | h2
    · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 hi0 hi h2.1 h2.2
        (abs_le.2 ⟨by linarith, by linarith [hx.1]⟩) (.inr (.inl hxI))).elim
    · exact h2.2
  have hSb : S (t (i+1)) = L (t (i+1)) - ε := by
    rcases T.turn i him with h2 | h2
    · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 (Nat.succ_pos i) him h2.1 h2.2
        (abs_le.2 ⟨by linarith [hx.2], by linarith⟩) (.inr (.inr hxI))).elim
    · exact h2.2
  have hlen : t (i+1) - t i < h := by
    by_contra! h2
    set a := t i
    set b := t (i+1)
    set c := (a+b)/2 with hc
    have hab : a < b := hx.1.trans hx.2
    have a01 : a ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have b01 : b ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have c01 : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcI : c ∈ Icc a b := ⟨by linarith, by linarith⟩
    have k1 := hB.strict a c b (by linarith) (by linarith) (by linarith) (by linarith)
      (le_trans (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩) (le_max_left (c-a) (b-c)))
    have e1 : c - a = (b-a)/2 := by linarith
    have e2 : b - c = (b-a)/2 := by linarith
    rw [curv, e1, e2] at k1
    have q1 := Q.far a b a c (by linarith) (by linarith) hxI h2 ⟨le_rfl, hab.le⟩ hcI
    have q2 := Q.far a b b c (by linarith) (by linarith) hxI h2 ⟨hab.le, le_rfl⟩ hcI
    have a1 := (abs_le.1 (H.LL a a01 c c01)).1
    have a2 := (abs_le.1 (H.LL b b01 c c01)).1
    have b1 := T.low c c01
    have b2 : S c = (S a + S b)/2 := hlin ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    have hab' : 0 < b - a := sub_pos.2 hab
    have k2 : κ*(b-a)^2/2 ≤ 2*F c - F a - F b := by
      refine le_of_mul_le_mul_left ?_ (half_pos hab')
      linarith
    have k3 : κ*(h*(b-a)) ≤ κ*(b-a)^2 := by
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h2 hab'.le
    linarith
  refine ⟨by linarith [hx.2], by linarith [hx.1], hSa, hSb, fun r hr hrm hd => ?_⟩
  have h2 := T.turn (r-1) (by omega)
  rw [Nat.sub_add_cancel hr] at h2
  rcases h2 with h2 | h2
  · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 hr hrm h2.1 h2.2 (hd.trans hhδ)
      (.inl hd)).elim
  · exact h2

/-- The slopes do not increase within h of x. -/
theorem Turns.anti (P : Turns L S ε x h m i t w) (T : Taut L U S ε m t w) (d : ℕ) (hk : k + d < m)
    (h1 : x - h ≤ t (k+1)) (h2 : t (k+d) ≤ x + h) : w (k+d) ≤ w k := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine le_trans ?_ (ih (by omega) ((T.mono (by omega)).trans h2))
    have := (P.down (k+(d+1)) (by omega) hk (abs_le.2
      ⟨by linarith [T.mono (show k+1 ≤ k+(d+1) by omega)], by linarith⟩)).1
    exact this.le

/-- **An edge within ρ of x.** -/
theorem edge_iff (P : Turns L S ε x h m i t w) (T : Taut L U S ε m t w) (hρ : 0 < ρ) (hρh : ρ ≤ h)
    (h0 : 0 ≤ x - h) (h1 : x + h ≤ 1) (hi : i < m) (hx : x ∈ Ioo (t i) (t (i+1))) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hx₁ : x - ρ ∈ Ico (t k₁) (t (k₁+1)))
    (hx₂ : x + ρ ∈ Ico (t k₂) (t (k₂+1))) (hne : t k₂ ≠ x + ρ) :
    w k₁ ≠ w k₂ ↔ PeakAt L x h ρ := by
  have hk : k₁ ≤ k₂ := by
    by_contra hn
    linarith [T.mono (show k₂+1 ≤ k₁ by omega), hx₁.1, hx₂.2]
  constructor
  · intro hw
    have hk' : k₁ < k₂ := lt_of_le_of_ne hk fun e => hw (by rw [e])
    set z := t k₂
    have z1 : x - ρ < z := hx₁.2.trans_le (T.mono (by omega))
    have z2 : z < x + ρ := lt_of_le_of_ne hx₂.1 hne
    obtain ⟨g1, g2⟩ := P.down k₂ (by omega) hk₂ (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨(w k₂ + w (k₂-1))/2, z, abs_lt.2 ⟨by linarith, by linarith⟩, fun y hy hyρ => ?_⟩
    have y01 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hL := T.low y y01
    have hSz : S z = L z - ε := g2
    obtain ⟨k, hkm, hky⟩ := T.exists_bin y01
    rcases le_abs.1 hyρ with h2 | h2
    · have hzy : z < y := by linarith
      have hkk : k₂ ≤ k := by
        by_contra hn
        linarith [T.mono (show k+1 ≤ k₂ by omega), hky.2]
      have m2 := T.neg.chord (c := -w k₂) (j := k₂) (k := k+1) hkm (fun r hr hr' => by
        have := P.anti (k := k₂) T (r-k₂) (by omega)
          (by linarith [T.mono (show k₂ ≤ k₂+1 by omega)])
          (by rw [show k₂+(r-k₂) = r by omega]; linarith [hy.2, hky.1, T.mono (show r ≤ k by omega)])
        rw [show k₂+(r-k₂) = r by omega] at this
        exact neg_le_neg this) le_rfl hzy.le hky.2
      nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 hzy)]
    · have hzy : y < z := by linarith
      have hkk : k < k₂ := by
        by_contra hn
        have hkz := T.mono (show k₂ ≤ k by omega)
        linarith [hky.1]
      have m1 := T.chord (c := w (k₂-1)) (j := k) (k := k₂) hk₂.le (fun r hr hr' => by
        have := P.anti (k := r) T (k₂-1-r) (by omega)
          (by linarith [hy.1, hky.2, T.mono (show k+1 ≤ r+1 by omega)])
          (by rw [show r+(k₂-1-r) = k₂-1 by omega]; linarith [T.mono (show k₂-1 ≤ k₂ by omega)])
        rwa [show r+(k₂-1-r) = k₂-1 by omega] at this) hky.1 hzy.le le_rfl
      nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 hzy)]
  · rintro ⟨c, z, hz, hp⟩ hw
    obtain ⟨z1, z2⟩ := abs_lt.1 hz
    have e : k₁ = k₂ := by
      by_contra hn
      have hk' : k₁ < k₂ := lt_of_le_of_ne hk hn
      have g1 := (P.down (k₁+1) (by omega) (by omega) (abs_le.2
        ⟨by linarith [hx₁.2], by linarith [T.mono (show k₁+1 ≤ k₂ by omega), hx₂.1]⟩)).1
      have g2 := P.anti (k := k₁+1) T (k₂-(k₁+1)) (by omega)
        (by linarith [T.mono (show k₁+1 ≤ k₁+1+1 by omega), hx₁.2])
        (by rw [show k₁+1+(k₂-(k₁+1)) = k₂ by omega]; linarith [hx₂.1])
      rw [show k₁+1+(k₂-(k₁+1)) = k₂ by omega] at g2
      rw [Nat.add_sub_cancel] at g1
      linarith
    subst e
    have hik : i = k₁ := by
      rcases lt_trichotomy i k₁ with h2 | h2 | h2
      · linarith [T.mono (show i+1 ≤ k₁ by omega), hx.2, hx₁.1]
      · exact h2
      · linarith [T.mono (show k₁+1 ≤ i by omega), hx.1, hx₂.2]
    subst hik
    have p1 := hp (t i) ⟨P.first.le, by linarith [hx.1]⟩ (by
      rw [abs_sub_comm]; exact (by linarith [hx₁.1] : ρ ≤ x - t i).trans (le_abs_self _))
    have p2 := hp (t (i+1)) ⟨by linarith [hx.2], P.last.le⟩
      ((by linarith [hx₂.2] : ρ ≤ t (i+1) - x).trans (le_abs_self _))
    have q1 := P.touch1
    have q2 := P.touch2
    have s1 := T.lin i hi (t (i+1)) ⟨(T.lt i hi).le, le_rfl⟩
    have s2 := T.lin i hi z ⟨by linarith [hx₁.1], by linarith [hx₂.2]⟩
    have s3 := T.low z ⟨by linarith, by linarith⟩
    have r1 : 0 < (w i - c)*(z - t i) := by nlinarith
    have r2 : 0 < (w i - c)*(z - t (i+1)) := by nlinarith
    have t1 : 0 < z - t i := by linarith [hx₁.1]
    have t2 : z - t (i+1) < 0 := by linarith [hx₂.2]
    have := (mul_pos_iff_of_pos_right t1).1 r1
    nlinarith

end OracleCount.StringBins
