module

public import TautString.Shape

/-! # The error of the slope: all cases

* `IsString.slope_error`: Lemma 2 for both signs. On an interval where f is monotone the error of
  the slope is at most O + R_h + R, or f varies little up to one of the ends (the integral of its
  change is below 3ε) and the error is at most (2ε + |Γ|)/distance to this end.
* `Valley`, `IsString.valley_error`, `IsString.peak_error`: Lemma 3, the bound near a valley or a
  peak of f, which holds up to the end. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk

variable {n m : ℕ} {ε h v a b p q x y z d d' c : ℝ} {L U S f O Q R : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w : ℕ → ℝ} {X : Fin n → ℝ} {B : Bins} {u : ℝ × ℝ → ℝ} {e : ℝ × ℝ}

/-- The noise of a sample from an H¹ density. O is any bound for the oscillation of f. -/
theorem sample_noisy (hf : H1Density f) (hX : Function.Injective X) (hε : 2/n < ε) (hh : 0 < h)
    (hO : ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |s-x| ≤ h → |f s - f x| ≤ O x) :
    Noisy (upCdf X) (loCdf X) f (gapErr f X) ε h O (farNoise f X h) (noise f X ε) := by
  have hint : IntervalIntegrable f volume 0 1 :=
    (hf.ac.continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hsub {y z : ℝ} (h1 : 0 ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1) :
      prim f z - prim f y = ∫ s in y..z, f s := by
    refine intervalIntegral.integral_interval_sub_left (hint.mono_set ?_) (hint.mono_set ?_) <;>
      rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one] <;>
      exact Icc_subset_Icc le_rfl (by linarith)
  refine ⟨hint, hO, fun y z h1 h2 h3 => ?_, fun y z h1 h2 h3 => ?_, fun y z h1 h2 h3 => ?_,
    fun y z h1 h2 h3 => ?_, fun y x z h1 h2 h3 h4 h5 => ?_, fun y x z h1 h2 h3 h4 h5 => ?_,
    fun x => noise_nonneg, fun x => farNoise_nonneg⟩
  · rw [← hsub h1 h2 h3]; exact leftOpen_le_gapErr
  · rw [← hsub h1 h2 h3]; exact rightOpen_le_gapErr
  · rw [← hsub h1 h2 h3]; exact closed_le_gapErr
  · rw [← hsub h1 h2 h3]; exact open_le_gapErr
  · have := noise_excess hf hX hε h1 h4 ⟨h2, h3⟩
    rw [div_le_iff₀ (sub_pos.mpr h5)] at this
    exact (le_max_left _ _).trans this
  · have h6 := farNoise_dom (X := X) hf hh h1 h4 h5 ⟨h2, h3⟩ ⟨le_rfl, h2.trans h3⟩ ⟨h2.trans h3, le_rfl⟩
    rwa [div_le_iff₀ (hh.trans_le h5)] at h6

/-! ### Lemma 2 for a component -/

/-- The upper error on an interval where f is nonincreasing. -/
theorem upper_anti (hc : Comp L U S ε v a b) (hN : Noisy L U f E ε h O Q R) (hε : 0 < ε)
    (hh : 0 < h) (hx : x ∈ Icc a b) (hxJ : x ∈ Icc p q) (hq : q ≤ 1) (hf : AntitoneOn f (Icc p q)) :
    v - f x ≤ O x + Q x + R x ∨
      (∫ s in x..q, (f x - f s)) < 3*ε ∧ (v - f x) * (q-x) ≤ 2*ε + E x q := by
  by_cases h1 : (b ≤ q ∧ b < 1) ∨ 3*ε ≤ ∫ s in x..q, (f x - f s)
  · left; linarith [plain_bound hc hN hε hh hx hxJ.1 hxJ.2 hq hf h1]
  · rw [not_or, not_and_or, not_le, not_lt, not_le] at h1
    exact .inr ⟨h1.2, zone_bound hc hN hx hxJ.1 hxJ.2 (h1.1.elim le_of_lt hq.trans) hf⟩

/-- The upper error on an interval where f is nondecreasing. -/
theorem upper_mono (hc : Comp L U S ε v a b) (hN : Noisy L U f E ε h O Q R) (hε : 0 < ε)
    (hh : 0 < h) (hx : x ∈ Icc a b) (hxJ : x ∈ Icc p q) (hp : 0 ≤ p) (hf : MonotoneOn f (Icc p q)) :
    v - f x ≤ O x + Q x + R x ∨
      (∫ s in p..x, (f x - f s)) < 3*ε ∧ (v - f x) * (x-p) ≤ 2*ε + E p x := by
  have h1 := upper_anti (x := 1-x) (p := 1-q) (q := 1-p) hc.flip hN.flip hε hh
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hxJ.2], by linarith [hxJ.1]⟩ (by linarith)
    fun s hs r hr hsr => hf ⟨by linarith [hr.2], by linarith [hr.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  rw [intervalIntegral.integral_comp_sub_left (fun s => f (1-(1-x)) - f s) 1] at h1
  simpa only [sub_sub_cancel, sub_sub_sub_cancel_left] using h1

/-! ### Lemma 3 for a component -/

/-- A valley of f at q: f is nonincreasing on an interval [p,q] and nondecreasing on [q,q']. The
points d ≤ q ≤ d' are so far away that the integrals of f(d) - f and f(d') - f up to q are at least
3ε. A valley at an end of [0,1] has only one side. -/
structure Valley (f : ℝ → ℝ) (ε d q d' : ℝ) : Prop where
  d_nonneg : 0 ≤ d
  d_le : d ≤ q
  le_d : q ≤ d'
  d_le_one : d' ≤ 1
  left : q = 0 ∨ ∃ p, 0 ≤ p ∧ p ≤ d ∧ AntitoneOn f (Icc p q) ∧ 3*ε ≤ ∫ s in d..q, (f d - f s)
  right : q = 1 ∨ ∃ q', q' ≤ 1 ∧ d' ≤ q' ∧ MonotoneOn f (Icc q q') ∧ 3*ε ≤ ∫ s in q..d', (f d' - f s)

/-- The upper error near a valley. -/
theorem upper_valley (hc : Comp L U S ε v a b) (hN : Noisy L U f E ε h O Q R) (hε : 0 < ε)
    (hh : 0 < h) (hV : Valley f ε d q d') (hx : x ∈ Icc a b) (hxd : x ∈ Icc d d')
    (hf : ∀ s ∈ Icc d d', f s ≤ c) :
    v ≤ c + (O d + Q d + R d) + (O d' + Q d' + R d') + R x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV
  have hd : d ∈ Icc (0:ℝ) 1 := ⟨h1, h2.trans (h3.trans h4)⟩
  have hd' : d' ∈ Icc (0:ℝ) 1 := ⟨h1.trans (h2.trans h3), h4⟩
  have hA : 0 ≤ O d + Q d + R d :=
    add_nonneg (add_nonneg (hN.O_nonneg hh.le hd) (hN.Q_nonneg _)) (hN.R_nonneg _)
  have hA' : 0 ≤ O d' + Q d' + R d' :=
    add_nonneg (add_nonneg (hN.O_nonneg hh.le hd') (hN.Q_nonneg _)) (hN.R_nonneg _)
  have hdd : d ≤ d' := h2.trans h3
  by_cases hl : a ≤ d ∧ q ≠ 0
  · obtain ⟨p, hp, hpd, hm, hi⟩ := h5.resolve_left hl.2
    have := plain_bound hc hN hε hh (x := d) (p := p) (q := q) ⟨hl.1, hxd.1.trans hx.2⟩ hpd h2
      (h3.trans h4) hm (.inr hi)
    linarith [hf d ⟨le_rfl, hdd⟩, hN.R_nonneg x]
  by_cases hr : d' ≤ b ∧ q ≠ 1
  · obtain ⟨q', hq', hdq, hm, hi⟩ := h6.resolve_left hr.2
    have := plain_bound hc.flip hN.flip hε hh (x := 1-d') (p := 1-q') (q := 1-q)
      ⟨by linarith [hr.1], by linarith [hx.1, hxd.2]⟩ (by linarith) (by linarith) (by linarith)
      (fun s hs r hr hsr => hm ⟨by linarith [hr.2], by linarith [hr.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)) (.inr (by
        rw [intervalIntegral.integral_comp_sub_left (fun s => f (1-(1-d')) - f s) 1]
        simpa only [sub_sub_cancel] using hi))
    simp only [sub_sub_cancel] at this
    linarith [hf d' ⟨hdd, le_rfl⟩, hN.R_nonneg x]
  rw [not_and_or, not_le, not_not] at hl hr
  have ha : d ≤ a := hl.elim le_of_lt fun h7 => by linarith [hc.nonneg]
  have hb : b ≤ d' := hr.elim le_of_lt fun h7 => by linarith [hc.le_one]
  have := inner_bound hc hN hε.le hx (c := c) (fun s hs => hf s ⟨ha.trans hs.1, hs.2.trans hb⟩) (by
    rcases hl with h7 | h7
    · exact .inl (h1.trans_lt h7)
    · rcases hr with h8 | h8
      · exact .inr (h8.trans_le h4)
      · linarith)
  linarith

/-! ### The string -/

section
variable (hs : IsString X ε B u) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
  (hN : Noisy (upCdf X) (loCdf X) f E ε h O Q R) (hε : 0 < ε) (hh : 0 < h)
include hs hX hn hε

/-- The slope of a bin and its negative have components around the bin. -/
theorem IsString.comps (he : e ∈ B) :
    (∃ a b, Comp (upCdf X) (loCdf X) (path B u) ε (u e) a b ∧ a ≤ e.1 ∧ e.2 ≤ b) ∧
    ∃ a b, Comp (fun x => -loCdf X x) (fun x => -upCdf X x) (fun x => -path B u x) ε (-u e) a b ∧
      a ≤ e.1 ∧ e.2 ≤ b := by
  obtain ⟨m, t, h1, h2, h3⟩ := hs.taut hX hn hε.le
  obtain ⟨i, hi, rfl⟩ := h3 e he
  exact ⟨h1.comp hi, h1.neg.comp hi⟩

include hN hh

/-- **Lemma 2.** Let x be in a bin e and in an interval [p,q] on which f is monotone. The slope
differs from f(x) by at most O + R_h + R, except when f is nearly constant between x and one of the
ends of the interval. Then the error is at most (2ε + |Γ|)/(distance to this end). -/
theorem IsString.slope_error (he : e ∈ B) (hx : x ∈ Icc e.1 e.2) (hxJ : x ∈ Icc p q) (hp : 0 ≤ p)
    (hq : q ≤ 1) (hf : MonotoneOn f (Icc p q) ∨ AntitoneOn f (Icc p q)) :
    |u e - f x| ≤ O x + Q x + R x ∨
      (|∫ s in x..q, (f s - f x)| < 3*ε ∧ |u e - f x| * (q-x) ≤ 2*ε + E x q) ∨
      (|∫ s in p..x, (f s - f x)| < 3*ε ∧ |u e - f x| * (x-p) ≤ 2*ε + E p x) := by
  obtain ⟨⟨a, b, hc, hca, hcb⟩, a', b', hc', hca', hcb'⟩ := hs.comps hX hn hε he
  have hxc : x ∈ Icc a b := ⟨hca.trans hx.1, hx.2.trans hcb⟩
  have hxc' : x ∈ Icc a' b' := ⟨hca'.trans hx.1, hx.2.trans hcb'⟩
  have i1 (y z : ℝ) : ∫ s in y..z, (f x - f s) = -∫ s in y..z, (f s - f x) := by
    rw [← intervalIntegral.integral_neg]; simp only [neg_sub]
  have i2 (y z : ℝ) : ∫ s in y..z, (-f x - -f s) = ∫ s in y..z, (f s - f x) := by
    congr 1; funext s; ring
  have e1 : -u e - -f x = f x - u e := by ring
  -- the sign of the integrals is known
  have j1 (hm : MonotoneOn f (Icc p q)) : 0 ≤ ∫ s in x..q, (f s - f x) :=
    intervalIntegral.integral_nonneg hxJ.2 fun s hs =>
      sub_nonneg.mpr (hm hxJ ⟨hxJ.1.trans hs.1, hs.2⟩ hs.1)
  have j2 (hm : MonotoneOn f (Icc p q)) : 0 ≤ ∫ s in p..x, (f x - f s) :=
    intervalIntegral.integral_nonneg hxJ.1 fun s hs =>
      sub_nonneg.mpr (hm ⟨hs.1, hs.2.trans hxJ.2⟩ hxJ hs.2)
  have j3 (hm : AntitoneOn f (Icc p q)) : 0 ≤ ∫ s in x..q, (f x - f s) :=
    intervalIntegral.integral_nonneg hxJ.2 fun s hs =>
      sub_nonneg.mpr (hm hxJ ⟨hxJ.1.trans hs.1, hs.2⟩ hs.1)
  have j4 (hm : AntitoneOn f (Icc p q)) : 0 ≤ ∫ s in p..x, (f s - f x) :=
    intervalIntegral.integral_nonneg hxJ.1 fun s hs =>
      sub_nonneg.mpr (hm ⟨hs.1, hs.2.trans hxJ.2⟩ hxJ hs.2)
  rcases hf with hf | hf
  · rcases le_total (f x) (u e) with h1 | h1
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      refine (upper_mono hc hN hε hh hxc hxJ hp hf).imp id fun h2 => .inr ⟨?_, h2.2⟩
      rw [← abs_neg, ← i1, abs_of_nonneg (j2 hf)]; exact h2.1
    · rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      have h3 := upper_anti hc' hN.neg hε hh hxc' hxJ hq fun s hs r hr hsr => neg_le_neg (hf hs hr hsr)
      rw [i2, e1] at h3
      exact h3.imp id fun h2 => .inl ⟨by rw [abs_of_nonneg (j1 hf)]; exact h2.1, h2.2⟩
  · rcases le_total (f x) (u e) with h1 | h1
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      refine (upper_anti hc hN hε hh hxc hxJ hq hf).imp id fun h2 => .inl ⟨?_, h2.2⟩
      rw [← abs_neg, ← i1, abs_of_nonneg (j3 hf)]; exact h2.1
    · rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      have h3 := upper_mono hc' hN.neg hε hh hxc' hxJ hp fun s hs r hr hsr => neg_le_neg (hf hs hr hsr)
      rw [i2, e1] at h3
      exact h3.imp id fun h2 => .inr ⟨by rw [abs_of_nonneg (j4 hf)]; exact h2.1, h2.2⟩

/-- **Lemma 3 at a valley of f**: a bound for the upper error up to the valley. -/
theorem IsString.valley_error (hV : Valley f ε d q d') (he : e ∈ B) (hx : x ∈ Icc e.1 e.2)
    (hxd : x ∈ Icc d d') (hf : ∀ s ∈ Icc d d', f s ≤ c) :
    u e ≤ c + (O d + Q d + R d) + (O d' + Q d' + R d') + R x := by
  obtain ⟨⟨a, b, hc, hca, hcb⟩, -⟩ := hs.comps hX hn hε he
  exact upper_valley hc hN hε hh hV ⟨hca.trans hx.1, hx.2.trans hcb⟩ hxd hf

/-- **Lemma 3 at a peak of f**, that is, a valley of -f: a bound for the lower error. -/
theorem IsString.peak_error (hV : Valley (fun x => -f x) ε d q d') (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) (hxd : x ∈ Icc d d') (hf : ∀ s ∈ Icc d d', c ≤ f s) :
    c - (O d + Q d + R d) - (O d' + Q d' + R d') - R x ≤ u e := by
  obtain ⟨-, a, b, hc, hca, hcb⟩ := hs.comps hX hn hε he
  have := upper_valley (c := -c) hc hN.neg hε hh hV ⟨hca.trans hx.1, hx.2.trans hcb⟩ hxd
    fun s hs => neg_le_neg (hf s hs)
  linarith

end

end OracleCount.TautString
