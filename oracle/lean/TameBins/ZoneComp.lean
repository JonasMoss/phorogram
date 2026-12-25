module

public import TameBins.ZoneCompCount
public import TameBins.ZoneCompEvent
import Mathlib.Tactic

/-!
# Lemma 5: best histograms and the problem on a zone

`zoneCompare`: in a zone with many units the number of bins of a best histogram differs from the count
of the problem on the zone by a variable `E` with a second moment of at most `C n fuzz`. Off the events
of `side` at both ends of the zone, `E` is `3 (Y₁ + Y₂) + 2`, where `Y₁` and `Y₂` bound the numbers of
bins in the two sides of the zone. On these events the bound `Y₀` for the whole zone is added. It has a
third moment, and Hölder's inequality with the small probability is enough.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone
open FreeCuts (Knot below)
open OracleCount (draw)
open OracleCount.CLT (winLo winHi)
open Rest (inside)

variable {f : ℝ → ℝ} {φ s a b : ℝ} {n : ℕ} {D : Set ℝ}

theorem IsZone.lip (h : IsZone f φ s a b) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ 8 * s * |x - y| := by
  have hs := h.slope_pos
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f x - f y| ≤ 8 * s * |x - y| := by
    intro x hx y hy hxy
    have h1 := mul_nonneg hs.le (sub_nonneg.2 hxy)
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
    rcases h.slope with k | k <;> obtain ⟨k1, k2⟩ := k x hx y hy hxy <;> constructor <;> linarith
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y hy x hx hxy

theorem IsZone.cont (h : IsZone f φ s a b) : ContinuousOn f (Icc a b) := by
  have hs := h.slope_pos
  refine (LipschitzOnWith.of_dist_le_mul (K := (8 * s).toNNReal) fun x hx y hy => ?_).continuousOn
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  exact h.lip x hx y hy

/-- The crude bound: both counts are at most the bound for the whole zone. -/
theorem crude {X : Fin n → ℝ} {Y : ℝ} {t : List Knot} (hf : Density f) (hZ : IsZone f φ s a b)
    (hI : Icc a b ⊆ D) (hn : 0 < n) (hX : Function.Injective X) (hV : Envelops f X a b Y)
    (ht : Gap.IsBest f D X t) : |(inside (Icc a b) t : ℝ) - winLo f n a b (draw n X)| ≤ Y ∧
      |(inside (Icc a b) t : ℝ) - winHi f n a b (draw n X)| ≤ Y := by
  have h1 := hV.core D hI t ht
  have h0 : (0 : ℝ) ≤ inside (Icc a b) t := Nat.cast_nonneg _
  obtain ⟨⟨⟨l, hl, e⟩, -⟩, ⟨l', hl', e'⟩, -⟩ := winParts f D a b n X hf hZ.lt hI hZ.cont hn hX
  have h2 := hV.part D hI _ _ l le_rfl le_rfl hl
  have h3 := hV.part D hI _ _ l' le_rfl le_rfl hl'
  simp only at e e'
  rw [e] at h2
  rw [e'] at h3
  have h4 : 0 ≤ winLo f n a b (draw n X) := Nat.cast_nonneg _
  have h5 : 0 ≤ winHi f n a b (draw n X) := Nat.cast_nonneg _
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The sum of all errors. Here `N = n φ ℓ`, and `P` is the probability of the event. -/
theorem total {C₁ C₃ C₅ c N K H L P I₀ I₁ I₂ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hC₅ : 0 < C₅)
    (h5 : H ^ 16 * Real.exp (-(c / 3 * √H)) ≤ C₅) (hH : 2 ≤ H) (hK : K = H ^ 8) (hN : 1 ≤ N)
    (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hP : P ≤ 2 * C₁ * L * Real.exp (-(c * √H)))
    (h0 : I₀ ≤ ((C₃ * (1 + 4 * K) * (K * N)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * P ^ (1 / 3 : ℝ))
    (h1 : I₁ ≤ C₃ * (1 + 12 * H) * (3 * H * N)) (h2 : I₂ ≤ C₃ * (1 + 12 * H) * (3 * H * N)) :
    4 * (9 * I₁ + 9 * I₂ + 4 + I₀) ≤
      4 * (702 * C₃ + 4 + 5 * C₃ * (2 * C₁ + 1) * C₅) * (N * H ^ 2 * L) := by
  have K1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by linarith)
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ (by linarith)
  -- the probability
  have p1 : P ^ (1 / 3 : ℝ) ≤ (2 * C₁ + 1) * L * Real.exp (-(c / 3 * √H)) := by
    refine (Real.rpow_le_rpow hP0 hP (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have e : -(c * √H) * (1 / 3) = -(c / 3 * √H) := by ring
    rw [e]
    gcongr
    calc (2 * C₁ * L) ^ (1 / 3 : ℝ) ≤ (1 + 2 * C₁ * L) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ (1 + 2 * C₁ * L) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [mul_pos hC₁ (one_pos.trans_le hL)])
            (by norm_num)
      _ ≤ (2 * C₁ + 1) * L := by rw [Real.rpow_one]; linarith
  have b0 : I₀ ≤ 5 * C₃ * (2 * C₁ + 1) * C₅ * (N * H ^ 2 * L) := by
    rw [← Real.rpow_mul (by positivity)] at h0
    norm_num at h0
    calc I₀ ≤ C₃ * (1 + 4 * K) * (K * N) * P ^ (1 / 3 : ℝ) := h0
      _ ≤ C₃ * (5 * K) * (K * N) * ((2 * C₁ + 1) * L * Real.exp (-(c / 3 * √H))) := by
          gcongr; linarith
      _ = 5 * C₃ * (2 * C₁ + 1) * (H ^ 16 * Real.exp (-(c / 3 * √H))) * (N * 1 * L) := by
          rw [hK]; ring
      _ ≤ _ := by gcongr
  have b1 {I : ℝ} (h : I ≤ C₃ * (1 + 12 * H) * (3 * H * N)) : I ≤ 39 * C₃ * (N * H ^ 2 * L) := by
    calc I ≤ C₃ * (13 * H) * (3 * H * N) := h.trans (by gcongr; linarith)
      _ = 39 * C₃ * (N * H ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr
  have b4 : 1 ≤ N * H ^ 2 * L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hN hH2) hL
  linarith [b1 h1, b1 h2]

/-- **Best histograms and the problem on a zone** (Lemma 5). -/
theorem zoneCompare (hL : Long.NoLongBin) (hC : ZoneCuts) (hE : ZoneEnvelope) : ZoneCompare := by
  obtain ⟨C₁, c, K₁, hC₁, hc, H₁⟩ := side hL hC
  obtain ⟨C₃, hC₃, H₃⟩ := hE
  obtain ⟨C₅, hC₅, H₅⟩ := exp_root (show 0 < c / 3 by positivity)
  refine ⟨4 * (702 * C₃ + 4 + 5 * C₃ * (2 * C₁ + 1) * C₅), max K₁ 256, by positivity, ?_⟩
  filter_upwards [H₁, H₃, eventually_gt_atTop 0] with n H₁ H₃ hn f D φ s a b hf hD hZ hm hK
  have := hf.prob_samples n
  have := hf.prob
  have N := hZ.numbers hn ((le_max_right _ _).trans hK)
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  have hH := N.two
  have hI : Icc a b ⊆ D := (hZ.stretch le_rfl hZ.lt le_rfl).subset hf hD
  set H := few n φ s a b with hHd
  set K := units n φ s a b with hKd
  set ℓ := unit n φ s with hℓ
  set h := H * ℓ with hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < h := by positivity
  have hroom : 6 * h ≤ b - a := by rw [N.length, hh]; nlinarith [N.room]
  have hN : 1 ≤ n * φ * ℓ := le_trans (by nlinarith [N.room]) N.obs
  -- the envelope on a part of the zone
  have env (α β : ℝ) (h1 : a ≤ α) (h2 : α < β) (h3 : β ≤ b) := by
    have hsub : Icc α β ⊆ Icc a b := Icc_subset_Icc h1 h3
    exact H₃ f φ (8 * s) α β hf h2 hφ (by positivity)
      (by have := hZ.slope_le; nlinarith) (fun x hx => ⟨hZ.low x (hsub hx), hZ.top x (hsub hx)⟩)
      (fun x hx y hy => hZ.lip x (hsub hx) y (hsub hy)) ((measureReal_mono hsub).trans hm)
  simp only [units_eight hn hφ hs] at env
  have hu (α : ℝ) : units n φ s α (α + 3 * h) = 3 * H := by
    rw [units, ← hℓ, hh, add_sub_cancel_left]; field_simp
  obtain ⟨Y₁, p1, p2, p3, -, p5⟩ := env a (a + 3 * h) le_rfl (by linarith) (by linarith)
  obtain ⟨Y₂, q1, q2, q3, -, q5⟩ := env (b - 3 * h) (b - 3 * h + 3 * h) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨Y₀, r1, r2, -, r4, r5⟩ := env a b le_rfl hZ.lt le_rfl
  rw [hu, add_sub_cancel_left] at p3 q3
  rw [sub_add_cancel] at q5
  rw [← hKd, N.length] at r4
  have K1 : 1 ≤ K := by linarith [N.room]
  have r4' := r4 (by
    have := mul_le_mul K1 hN zero_le_one (zero_le_one.trans K1)
    linarith)
  -- the events
  obtain ⟨B₁, a1, a2, a3⟩ := H₁ f φ s a b hf hZ hm ((le_max_left _ _).trans hK) a h rfl le_rfl
    (by linarith)
  obtain ⟨B₂, b1, b2, b3⟩ := H₁ f φ s a b hf hZ hm ((le_max_left _ _).trans hK) (b - 3 * h) h rfl
    (by linarith) (by linarith)
  set B := B₁ ∪ B₂
  have hB : MeasurableSet B := a1.union b1
  have hP : (samples f n).real B ≤ 2 * C₁ * logs n φ s * Real.exp (-(c * √H)) :=
    (measureReal_union_le _ _).trans (by linarith)
  set E : (Fin n → ℝ) → ℝ := fun X => 3 * (Y₁ X + Y₂ X) + 2 + B.indicator Y₀ X with hEd
  -- the comparison
  have key : ∀ᵐ X ∂samples f n, ∀ t, Gap.IsBest f D X t →
      ((Gap.cells n t).length = least f D X →
        |(inside (Icc a b) t : ℝ) - winLo f n a b (draw n X)| ≤ E X) ∧
      ((Gap.cells n t).length = greatest f D X →
        |(inside (Icc a b) t : ℝ) - winHi f n a b (draw n X)| ≤ E X) := by
    filter_upwards [ae_injective f n, p5, q5, r5] with X hX v1 v2 v0 t ht
    have y1 := p1 X
    have y2 := q1 X
    by_cases hXB : X ∈ B
    · have e : E X = 3 * (Y₁ X + Y₂ X) + 2 + Y₀ X := by simp only [hEd, indicator_of_mem hXB]
      obtain ⟨k1, k2⟩ := crude hf hZ hI hn hX v0 ht
      exact ⟨fun _ => k1.trans (by linarith), fun _ => k2.trans (by linarith)⟩
    · have e : E X = 3 * (Y₁ X + Y₂ X) + 2 := by
        simp only [hEd, indicator_of_notMem hXB, add_zero]
      simp only [B, mem_union, not_or] at hXB
      obtain ⟨c1, d1⟩ := a3 X hXB.1 D hD.interval hI
      obtain ⟨c2, d2⟩ := b3 X hXB.2 D hD.interval hI
      have hS : Setting f D X a b (a + 3 * h) (b - 3 * h) (Y₁ X) (Y₂ X) := by
        refine ⟨hf, hD.closed, hn, hX, hI, hZ.cont, by linarith,
          ⟨_, _, ⟨⟨le_rfl, by linarith, by linarith, by linarith⟩, c1, fun t ht => ?_,
            fun t ht => ?_, v1⟩⟩,
          ⟨_, _, ⟨⟨by linarith, by linarith, by linarith, le_rfl⟩, c2, fun t ht => ?_,
            fun t ht => ?_, v2⟩⟩⟩
        · obtain ⟨p, hp, k1, k2⟩ := (d1 t ht).1
          exact ⟨p, hp, k1, k1.le, k2⟩
        · obtain ⟨p, hp, k1, k2⟩ := (d1 t ht).2
          exact ⟨p, hp, k1, k2.le, by linarith⟩
        · obtain ⟨p, hp, k1, k2⟩ := (d2 t ht).1
          exact ⟨p, hp, by linarith, k1.le, k2⟩
        · obtain ⟨p, hp, k1, k2⟩ := (d2 t ht).2
          exact ⟨p, hp, k1, by linarith, by linarith⟩
      rw [e]
      exact ⟨least_near hS hZ.lt ht, greatest_near hS hZ.lt ht⟩
  -- the second moment
  have m1 : MemLp Y₁ 2 (samples f n) := p2.mono_exponent (by norm_num)
  have m2 : MemLp Y₂ 2 (samples f n) := q2.mono_exponent (by norm_num)
  have m0 : MemLp (B.indicator Y₀) 2 (samples f n) :=
    (r2.mono_exponent (by norm_num)).indicator hB.nullMeasurableSet
  have mE : MemLp E 2 (samples f n) :=
    (((m1.add m2).const_mul 3).add (memLp_const 2)).add m0
  have hbound : ∫ X, E X ^ 2 ∂samples f n ≤
      4 * (702 * C₃ + 4 + 5 * C₃ * (2 * C₁ + 1) * C₅) * fuzz n φ s a b * n := by
    have i1 := m1.integrable_sq
    have i2 := m2.integrable_sq
    have i0 := m0.integrable_sq
    have step : ∫ X, E X ^ 2 ∂samples f n ≤ ∫ X, 4 * (9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2 + 4 +
        B.indicator Y₀ X ^ 2) ∂samples f n := by
      refine integral_mono mE.integrable_sq
        ((((i1.const_mul 9).add (i2.const_mul 9)).add (integrable_const 4)).add i0 |>.const_mul 4)
        fun X => ?_
      simp only [hEd]
      generalize B.indicator Y₀ X = w
      nlinarith [sq_nonneg (3 * Y₁ X - 3 * Y₂ X), sq_nonneg (3 * Y₁ X - 2), sq_nonneg (3 * Y₁ X - w),
        sq_nonneg (3 * Y₂ X - 2), sq_nonneg (3 * Y₂ X - w), sq_nonneg (2 - w)]
    have j1 := i1.const_mul 9
    have j2 := i2.const_mul 9
    rw [integral_const_mul, integral_add (f := fun X => 9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2 + 4)
      ((j1.add j2).add (integrable_const 4)) i0,
      integral_add (f := fun X => 9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2) (j1.add j2) (integrable_const 4),
      integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul] at step
    refine step.trans ((total hC₁ hC₃ hC₅ (H₅ H (by linarith)) hH N.pow hN one_le_logs
      measureReal_nonneg hP ((hoelder r1 r2 hB).trans ?_) (p3.trans (le_of_eq ?_))
      (q3.trans (le_of_eq ?_))).trans (le_of_eq ?_))
    · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun X =>
        pow_nonneg (r1 X) 3) (r4'.trans (le_of_eq ?_)) (by norm_num)) (by positivity)
      congr 1; ring
    · rw [hh]; ring
    · rw [hh]; ring
    · rw [fuzz, ← hKd, N.root, logs]; ring
  exact ⟨⟨E, mE, hbound, key.mono fun X hX t ht h1 => (hX t ht).1 h1⟩,
    ⟨E, mE, hbound, key.mono fun X hX t ht h1 => (hX t ht).2 h1⟩⟩

/-- The same in the form of the plan. `WinParts` is the theorem `winParts`. -/
theorem zoneCompare_of (hL : Long.NoLongBin) (hC : ZoneCuts) (hE : ZoneEnvelope) (_ : WinParts) :
    ZoneCompare := zoneCompare hL hC hE

end TameBins.Zone
