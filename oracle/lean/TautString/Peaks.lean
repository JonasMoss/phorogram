module

public import TautString.Slope
public import TautString.Hist

/-! # Peaks and dips of the string (section 6)

A bin is a peak if it is taller than both neighbours. There the histogram exceeds the slope by
2ε/|I|. `peak_class`: this is at most R(x) on I, except at no more than 2k peaks, where k is the
number of intervals on which f is monotone. These are cases (A) and (C) of the paper proof. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {m k i j : ℕ} {ε h v a b a' b' p q x y z : ℝ} {L U S f O Q R : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w τ : ℕ → ℝ}

/-- If the error of some interval in [u,r] is at least ε/2, then R is at least 4 |Γ|/(r-u) there. -/
def Dom (E : ℝ → ℝ → ℝ) (ε : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ u r y z x, 0 ≤ u → r ≤ 1 → u ≤ y → y ≤ z → z ≤ r → u < r → x ∈ Icc u r → ε/2 ≤ E y z →
    4 * E y z ≤ R x * (r-u)

theorem Dom.flip (hD : Dom E ε R) : Dom (fun y z => E (1-z) (1-y)) ε fun x => R (1-x) :=
  fun u r y z x h1 h2 h3 h4 h5 h6 h7 h8 => by
    have := hD (1-r) (1-u) (1-z) (1-y) (1-x) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) ⟨by linarith [h7.2], by linarith [h7.1]⟩ h8
    rwa [show 1-u-(1-r) = r-u by ring] at this

open SharpRisk in
theorem sample_dom {n : ℕ} {X : Fin n → ℝ} (hf : H1Density f) (hX : Function.Injective X)
    (hε : 2/n < ε) : Dom (gapErr f X) ε (noise f X ε) :=
  fun u r y z x h1 h2 h3 h4 h5 h6 h7 h8 => by
    have := noise_dom hf hX hε h1 h2 h6 h7 ⟨h3, h4.trans h5⟩ ⟨h3.trans h4, h5⟩ h8
    rwa [div_le_iff₀ (sub_pos.mpr h6)] at this

/-- **Case (C).** Let [a,b] be a peak, let the slopes on [a',a] be at most the slope of the peak on
average, and let S(a') ≤ F_n(a'). If f is nonincreasing on [a',b], then 2ε/(b-a) ≤ R on the peak. -/
theorem flank_left (hN : Noisy L U f E ε h O Q R) (hD : Dom E ε R) (hε : 0 < ε) (h0 : 0 ≤ a')
    (haa : a' < a) (hab : a < b) (hb : b ≤ 1) (hSa : S a = U a + ε) (hSb : S b = L b - ε)
    (hSa' : S a' ≤ L a') (hv : S b - S a = v * (b-a)) (hch : S a - S a' ≤ v * (a-a'))
    (hf : AntitoneOn f (Icc a' b)) (hx : x ∈ Icc a b) : 2*ε ≤ R x * (b-a) := by
  have hab' := sub_pos.mpr hab
  have haa' := sub_pos.mpr haa
  have h1 := (abs_le.mp (hN.LU a b (h0.trans haa.le) hab.le hb)).2
  have h2 := (abs_le.mp (hN.UL a' a h0 haa.le (hab.le.trans hb))).1
  -- f(a) separates the two means
  have i1 : ∫ s in a..b, f s ≤ f a * (b-a) := hN.int_le (h0.trans haa.le) hab.le hb fun s hs =>
    hf ⟨haa.le, hab.le⟩ ⟨haa.le.trans hs.1, hs.2⟩ hs.1
  have i2 : f a * (a-a') ≤ ∫ s in a'..a, f s := by
    have := intervalIntegral.integral_mono_on haa.le intervalIntegrable_const
      (hN.int_on h0 haa.le (hab.le.trans hb)) (g := f) (f := fun _ => f a) fun s hs =>
      hf ⟨hs.1, hs.2.trans hab.le⟩ ⟨haa.le, hab.le⟩ hs.2
    simpa [mul_comm] using this
  rcases le_total (ε/2) (E a b) with h3 | h3
  · -- case (A)
    have := hD a b a b x (h0.trans haa.le) hb le_rfl hab.le le_rfl hab hx h3
    linarith
  · -- v (b-a) ≤ f(a)(b-a) + E(a,b) - 2ε and f(a)(a-a') + ε ≤ E(a',a) + v (a-a')
    have h4 : v * (b-a) ≤ f a * (b-a) - 3/2*ε := by linarith
    have h5 : f a * (a-a') + ε ≤ E a' a + v * (a-a') := by linarith
    have h6 : 3/2*ε*(a-a') ≤ (f a - v) * (a-a') * (b-a) := by nlinarith
    have h7 : ε * (b-a') ≤ E a' a * (b-a) := by nlinarith [mul_pos hε haa']
    have h8 : ε ≤ E a' a := by
      by_contra! h9
      nlinarith
    have h9 := hD a' b a' a x h0 hb le_rfl haa.le hab.le (haa.trans hab)
      ⟨haa.le.trans hx.1, hx.2⟩ (by linarith)
    have h10 : 0 < b - a' := by linarith
    have h11 : 4*ε*(b-a') ≤ (R x * (b-a)) * (b-a') := by nlinarith
    have := le_of_mul_le_mul_right h11 h10
    linarith

/-- The same with a nondecreasing f on the right. -/
theorem flank_right (hN : Noisy L U f E ε h O Q R) (hD : Dom E ε R) (hε : 0 < ε) (h0 : 0 ≤ a)
    (hab : a < b) (hbb : b < b') (hb : b' ≤ 1) (hSa : S a = U a + ε) (hSb : S b = L b - ε)
    (hSb' : U b' ≤ S b') (hv : S b - S a = v * (b-a)) (hch : S b' - S b ≤ v * (b'-b))
    (hf : MonotoneOn f (Icc a b')) (hx : x ∈ Icc a b) : 2*ε ≤ R x * (b-a) := by
  have := flank_left (S := fun x => -S (1-x)) (v := v) (a' := 1-b') (a := 1-b) (b := 1-a) (x := 1-x)
    hN.flip hD.flip hε (by linarith) (by linarith) (by linarith) (by linarith)
    (by simp only [sub_sub_cancel]; linarith) (by simp only [sub_sub_cancel]; linarith)
    (by simp only [sub_sub_cancel]; linarith) (by simp only [sub_sub_cancel]; linarith)
    (by simp only [sub_sub_cancel]; linarith)
    (fun s hs r hr hsr => hf ⟨by linarith [hr.2], by linarith [hr.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith))
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [sub_sub_cancel] at this
  linarith

/-- An interval without interior ends of pieces lies in one piece. -/
theorem in_piece (hτ0 : τ 0 = 0) (hτk : τ k = 1) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hno : ∀ j < k, 0 < j → τ j ∉ Ioo a b) : ∃ j < k, τ j ≤ a ∧ b ≤ τ (j+1) := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, hτ0] at hτk; exact zero_ne_one hτk
  have hex : ∃ j, b ≤ τ (j+1) := ⟨k-1, by rw [Nat.sub_add_cancel hk, hτk]; exact hb⟩
  have h1 : b ≤ τ (Nat.find hex + 1) := Nat.find_spec hex
  have h2 : Nat.find hex ≤ k-1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hk, hτk]; exact hb)
  refine ⟨Nat.find hex, by omega, ?_, h1⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
  · rw [h3, hτ0]; exact ha
  · have h4 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h3] at h4
    by_contra! h5
    exact hno _ (by omega) h3 ⟨h5, not_le.mp h4⟩

/-- The nearest lower vertex on the left of the bin i, or 0. -/
theorem Taut.left_valley (ht : Taut L U S ε m t w) (hi : i < m) : ∃ l ≤ i,
    (∀ r, l ≤ r → r < i → w r < w (r+1)) ∧ S (t l) ≤ L (t l) ∧
    (∀ r < i, w (r+1) < w r → r+1 ≤ l) ∧ (0 < i → w (i-1) < w i → l < i) := by
  classical
  have hex : ∃ l, l ≤ i ∧ ∀ r, l ≤ r → r < i → w r < w (r+1) := ⟨i, le_rfl, fun r h1 h2 => by omega⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, ?_, fun r hr h3 => ?_, fun h3 h4 => ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
    · rw [h3, ht.zero]; exact ht.left.1.le
    · have h4 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have h5 := ht.turn (Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h3] at h5
      rcases h5 with h5 | h5
      · refine absurd ⟨by omega, fun r hr hr' => ?_⟩ h4
        rcases (show Nat.find hex - 1 ≤ r from hr).eq_or_lt with h6 | h6
        · rw [← h6, Nat.sub_add_cancel h3]; exact h5.1
        · exact h2 r (by omega) hr'
      · have := (ht.mem (Nat.find hex) (by omega))
        have hε : 0 ≤ ε := by linarith [ht.low 0 ⟨le_rfl, zero_le_one⟩, ht.left.1]
        linarith [h5.2]
  · by_contra! h4
    exact (h2 r (by omega) hr).not_gt h3
  · have := Nat.find_min' hex (m := i-1) ⟨by omega, fun r h5 h6 => by
      rwa [show r = i-1 by omega, Nat.sub_add_cancel h3]⟩
    omega

/-- The nearest upper vertex on the right of the bin i, or 1. -/
theorem Taut.right_valley (ht : Taut L U S ε m t w) (hi : i < m) : ∃ l, i < l ∧ l ≤ m ∧
    (∀ r, i ≤ r → r+1 < l → w (r+1) < w r) ∧ U (t l) ≤ S (t l) ∧
    (∀ r, i ≤ r → r+1 < m → w r < w (r+1) → l ≤ r+1) ∧ (i+1 < m → w (i+1) < w i → i+1 < l) := by
  classical
  have hex : ∃ l, i < l ∧ (l = m ∨ l < m ∧ w (l-1) < w l) := ⟨m, hi, .inl rfl⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨hi, .inl rfl⟩
  refine ⟨Nat.find hex, h1, hle, fun r hr hr' => ?_, ?_, fun r hr hr' h3 =>
    Nat.find_min' hex ⟨by omega, .inr ⟨hr', by simpa using h3⟩⟩, fun h3 h4 => ?_⟩
  · have h3 := Nat.find_min hex hr'
    rcases ht.turn r (by omega) with h4 | h4
    · exact absurd ⟨by omega, .inr ⟨by omega, by simpa using h4.1⟩⟩ h3
    · exact h4.1
  · rcases h2 with h2 | h2
    · rw [h2, ht.one]; exact ht.right.2.ge
    · have h3 := ht.turn (Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h3
      have hε : 0 ≤ ε := by linarith [ht.low 0 ⟨le_rfl, zero_le_one⟩, ht.left.1]
      rcases h3 with h3 | h3
      · linarith [h3.2]
      · exact absurd h3.1 h2.2.not_gt
  · by_contra! h5
    rw [show Nat.find hex = i+1 by omega] at h2
    rcases h2 with h2 | h2
    · omega
    · simp only [Nat.add_sub_cancel] at h2; exact h4.not_gt h2.2

/-- Chords of bins whose slopes are at most c have slope at most c. -/
theorem Taut.chord_le (ht : Taut L U S ε m t w) {c : ℝ} (hjk : j ≤ k) (hk : k ≤ m)
    (hw : ∀ i, j ≤ i → i < k → w i ≤ c) : S (t k) - S (t j) ≤ c * (t k - t j) := by
  have := ht.neg.chord (c := -c) hk (fun i h1 h2 => neg_le_neg (hw i h1 h2)) le_rfl (ht.mono hjk)
    le_rfl
  linarith

/-- **The peaks with 2ε/|I| > R somewhere** are at most 2k, if f is monotone on k intervals. -/
theorem peak_class (ht : Taut L U S ε m t w) (hN : Noisy L U f E ε h O Q R) (hD : Dom E ε R)
    (hε : 0 < ε) (hτ0 : τ 0 = 0) (hτk : τ k = 1)
    (hf : ∀ j < k, MonotoneOn f (Icc (τ j) (τ (j+1))) ∨ AntitoneOn f (Icc (τ j) (τ (j+1)))) :
    ∃ G : Finset ℕ, G.card ≤ 2*k ∧ ∀ i, 0 < i → i+1 < m → w (i-1) < w i → w (i+1) < w i → i ∉ G →
      ∀ x ∈ Icc (t i) (t (i+1)), 2*ε ≤ R x * (t (i+1) - t i) := by
  classical
  let P : ℕ → Prop := fun i => 0 < i ∧ i+1 < m ∧ w (i-1) < w i ∧ w (i+1) < w i
  let G := (Finset.range m).filter fun i => P i ∧
    ¬ ∀ x ∈ Icc (t i) (t (i+1)), 2*ε ≤ R x * (t (i+1) - t i)
  refine ⟨G, ?_, fun i h1 h2 h3 h4 h5 => by
    by_contra h6
    exact h5 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨h1, h2, h3, h4⟩, h6⟩)⟩
  -- an end of a piece near every such peak
  have key (i) (hi : i ∈ G) : ∃ c : ℕ × Bool, c.1 < k ∧
      if c.2 then (t i < τ c.1 ∧ ∀ r, i ≤ r → r+1 < m → w r < w (r+1) → τ c.1 < t (r+1))
      else (τ c.1 ≤ t i ∧ ∀ r < i, w (r+1) < w r → t (r+1) < τ c.1) := by
    obtain ⟨-, ⟨h1, h2, h3, h4⟩, h5⟩ := Finset.mem_filter.mp hi
    obtain ⟨l, -, hl1, hl2, hl3, hl4⟩ := ht.left_valley (i := i) (by omega)
    obtain ⟨r, -, hrm, hr1, hr2, hr3, hr4⟩ := ht.right_valley (i := i) (by omega)
    have hli := hl4 h1 h3
    have hri := hr4 h2 h4
    have hSa := ((ht.turn (i-1) (by omega)).resolve_right (by
      rw [Nat.sub_add_cancel h1]; exact fun h => h3.not_gt h.1)).2
    rw [Nat.sub_add_cancel h1] at hSa
    have hSb := ((ht.turn i h2).resolve_left fun h => h4.not_gt h.1).2
    have hab := ht.lt i (by omega)
    have hv := ht.lin_sub (i := i) (by omega) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    -- the slopes on both sides are at most the slope of the peak
    have hwl (r') (h6 : l ≤ r') (h7 : r' ≤ i) : w r' ≤ w i := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h7
      induction d generalizing r' with
      | zero => rw [hd, add_zero]
      | succ d ih => exact (hl1 r' h6 (by omega)).le.trans (ih (r'+1) (by omega) (by omega) (by omega))
    have hwr (r') (h6 : i ≤ r') (h7 : r' < r) : w r' ≤ w i := by
      induction r', h6 using Nat.le_induction with
      | base => exact le_rfl
      | succ q hq ih => exact (hr1 q hq h7).le.trans (ih (by omega))
    have hla := ht.strict hli (by omega)
    have hbr := ht.strict hri (by omega)
    obtain ⟨j, hj, hj0, hjm⟩ : ∃ j < k, 0 < j ∧ τ j ∈ Ioo (t l) (t r) := by
      by_contra! hno
      obtain ⟨j, hj, h6, h7⟩ := in_piece hτ0 hτk (ht.mem l (by omega)).1 (ht.mem r hrm).2 hno
      refine h5 fun x hx => ?_
      rcases hf j hj with hm | hm
      · exact flank_right hN hD hε (ht.mem i (by omega)).1 hab hbr (ht.mem r hrm).2 hSa hSb hr2 hv
          (ht.chord_le hri.le hrm fun q hq hq' => hwr q (by omega) hq')
          (hm.mono (Icc_subset_Icc (h6.trans hla.le) h7)) hx
      · exact flank_left hN hD hε (ht.mem l (by omega)).1 hla hab (ht.mem _ h2.le).2 hSa hSb hl2 hv
          (ht.chord_le hli.le (by omega) fun q hq hq' => hwl q hq hq'.le)
          (hm.mono (Icc_subset_Icc h6 (hbr.le.trans h7))) hx
    rcases le_or_gt (τ j) (t i) with h6 | h6
    · exact ⟨(j, false), hj, h6, fun q hq hq' => (ht.mono (hl3 q hq hq')).trans_lt hjm.1⟩
    · exact ⟨(j, true), hj, h6, fun q hq hq' hq'' => hjm.2.trans_le (ht.mono (hr3 q hq hq' hq''))⟩
  choose! g hg1 hg2 using key
  have hinj : ∀ i₁ ∈ G, ∀ i₂ ∈ G, i₁ < i₂ → g i₁ ≠ g i₂ := fun i₁ h1 i₂ h2 h12 he => by
    have a1 := hg2 i₁ h1
    have a2 := hg2 i₂ h2
    obtain ⟨-, ⟨b1, b2, b3, b4⟩, -⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, ⟨c1, c2, c3, c4⟩, -⟩ := Finset.mem_filter.mp h2
    rw [← he] at a2
    split_ifs at a1 a2
    · have := a1.2 (i₂-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel c1])
      rw [Nat.sub_add_cancel c1] at this
      exact this.not_gt a2.1
    · have := a2.2 i₁ h12 b4
      exact (this.trans_le (a1.1.trans (ht.mono (Nat.le_succ _)))).false
  calc G.card ≤ (Finset.range k ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_le_card_of_injOn g (fun i hi => by simpa using hg1 i hi)
          fun i₁ h1 i₂ h2 he => ?_
        rcases lt_trichotomy i₁ i₂ with h | h | h
        · exact absurd he (hinj _ h1 _ h2 h)
        · exact h
        · exact absurd he.symm (hinj _ h2 _ h1 h)
    _ = 2*k := by simp [mul_comm]

end OracleCount.TautString
