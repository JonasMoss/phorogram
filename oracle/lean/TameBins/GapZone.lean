module

public import TameBins.GapBlock
public import TameBins.ZoneComp
import Mathlib.Tactic

/-!
# All best histograms have nearly the same number of bins in a zone

`zoneAgree`: in a curved zone with many units the numbers of bins of any two best histograms differ by
at most `E`, and the second moment of `E` is at most `C n fuzz`, as in `Zone.zoneCompare`. The zone
gets a fixed number of places for shared knots (`block`). Between these all best histograms are the
same (`agree`). So only the bins in two short parts at the ends of the zone count, and on an unlikely
event all bins of the zone. The envelopes bound both.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside
open FreeCuts (Knot below upto)
open Rest (inside)
open Zone (IsZone unit units few Envelops)

variable {f : ℝ → ℝ} {n : ℕ} {D : Set ℝ} {s s' : List Knot} {a b : ℝ}

/-- The errors of a zone: the envelopes of the two ends, and that of the zone on an unlikely event. -/
theorem zone_error (hE : Zone.ZoneEnvelope) {C₁ c : ℝ} (hC₁ : 0 < C₁) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (φ s a b L : ℝ), 1 ≤ L → Density f → IsZone f φ s a b →
      (law f).real (Icc a b) ≤ 1 / 2 → 256 ≤ units n φ s a b → ∀ B : Set (Fin n → ℝ),
      MeasurableSet B →
      (samples f n).real B ≤ 2 * C₁ * L * Real.exp (-(c * √(few n φ s a b))) →
      ∃ Y₁ Y₂ Y₀ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y₁ X) ∧ (∀ X, 0 ≤ Y₂ X) ∧ (∀ X, 0 ≤ Y₀ X) ∧
        (∀ᵐ X ∂samples f n, Envelops f X a (a + 3 * (few n φ s a b * unit n φ s)) (Y₁ X) ∧
          Envelops f X (b - 3 * (few n φ s a b * unit n φ s)) b (Y₂ X) ∧
          Envelops f X a b (Y₀ X)) ∧
        MemLp (fun X => Y₁ X + Y₂ X + B.indicator Y₀ X) 2 (samples f n) ∧
        ∫ X, (Y₁ X + Y₂ X + B.indicator Y₀ X) ^ 2 ∂samples f n ≤
          C * (φ * unit n φ s * units n φ s a b ^ (1 / 4 : ℝ) * L) * n := by
  obtain ⟨C₃, hC₃, H₃⟩ := hE
  obtain ⟨C₅, hC₅, H₅⟩ := Zone.exp_root (show 0 < c / 3 by positivity)
  refine ⟨4 * (702 * C₃ + 4 + 5 * C₃ * (2 * C₁ + 1) * C₅), by positivity, ?_⟩
  filter_upwards [H₃, eventually_gt_atTop 0] with n H₃ hn f φ s a b L hL hf hZ hm hK B hB hP
  have := hf.prob_samples n
  have := hf.prob
  have N := hZ.numbers hn hK
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  have hH := N.two
  set H := few n φ s a b with hHd
  set K := units n φ s a b with hKd
  set ℓ := unit n φ s with hℓ
  set h := H * ℓ with hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < h := by positivity
  have hroom : 6 * h ≤ b - a := by rw [N.length, hh]; nlinarith [N.room]
  have hN : 1 ≤ n * φ * ℓ := le_trans (by nlinarith [N.room]) N.obs
  have env (α β : ℝ) (h1 : a ≤ α) (h2 : α < β) (h3 : β ≤ b) := by
    have hsub : Icc α β ⊆ Icc a b := Icc_subset_Icc h1 h3
    exact H₃ f φ (8 * s) α β hf h2 hφ (by positivity)
      (by have := hZ.slope_le; nlinarith) (fun x hx => ⟨hZ.low x (hsub hx), hZ.top x (hsub hx)⟩)
      (fun x hx y hy => hZ.lip x (hsub hx) y (hsub hy)) ((measureReal_mono hsub).trans hm)
  simp only [Zone.units_eight hn hφ hs] at env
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
  have m1 : MemLp Y₁ 2 (samples f n) := p2.mono_exponent (by norm_num)
  have m2 : MemLp Y₂ 2 (samples f n) := q2.mono_exponent (by norm_num)
  have m0 : MemLp (B.indicator Y₀) 2 (samples f n) :=
    (r2.mono_exponent (by norm_num)).indicator hB.nullMeasurableSet
  have mE := (m1.add m2).add m0
  refine ⟨Y₁, Y₂, Y₀, p1, q1, r1, ?_, mE, ?_⟩
  · filter_upwards [p5, q5, r5] with X v1 v2 v0 using ⟨v1, v2, v0⟩
  have i1 := m1.integrable_sq
  have i2 := m2.integrable_sq
  have i0 := m0.integrable_sq
  have j1 := i1.const_mul 9
  have j2 := i2.const_mul 9
  have step : ∫ X, (Y₁ X + Y₂ X + B.indicator Y₀ X) ^ 2 ∂samples f n ≤
      ∫ X, 4 * (9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2 + 4 + B.indicator Y₀ X ^ 2) ∂samples f n := by
    refine integral_mono mE.integrable_sq
      (((j1.add j2).add (integrable_const 4)).add i0 |>.const_mul 4) fun X => ?_
    simp only
    generalize B.indicator Y₀ X = w
    nlinarith [sq_nonneg (Y₁ X - Y₂ X), sq_nonneg (Y₁ X - w), sq_nonneg (Y₂ X - w),
      sq_nonneg (Y₁ X), sq_nonneg (Y₂ X), sq_nonneg w]
  rw [integral_const_mul, integral_add (f := fun X => 9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2 + 4)
    ((j1.add j2).add (integrable_const 4)) i0,
    integral_add (f := fun X => 9 * Y₁ X ^ 2 + 9 * Y₂ X ^ 2) (j1.add j2) (integrable_const 4),
    integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul] at step
  refine step.trans ((Zone.total hC₁ hC₃ hC₅ (H₅ H (by linarith)) hH N.pow hN hL
    measureReal_nonneg hP ((Zone.hoelder r1 r2 hB).trans ?_) (p3.trans (le_of_eq ?_))
    (q3.trans (le_of_eq ?_))).trans (le_of_eq ?_))
  · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun X =>
      pow_nonneg (r1 X) 3) (r4'.trans (le_of_eq ?_)) (by norm_num)) (by positivity)
    congr 1; ring
  · rw [hh]; ring
  · rw [hh]; ring
  · rw [N.root]; ring

theorem inside_point {c : ℝ} : ∀ s : List Knot, Steps s → inside (Icc c c) s = 0
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have h2 : ¬(p.2 < q.2 ∧ p.1 ∈ Icc c c ∧ q.1 ∈ Icc c c) := by
      rintro ⟨-, h2, h3⟩
      linarith [h1.1.1, h2.1, h3.2]
    rw [inside, inside_point (q :: s) h1.2, ite_eq_right h2]

/-- Between the first and the last of a row of shared knots the numbers of bins are the same, if this
holds between neighbours. -/
theorem row_eq (hs : Steps s) (hs' : Steps s') {z : ℕ → Knot} {M : ℕ} (hz : ∀ i ≤ M, z i ∈ s)
    (hz' : ∀ i ≤ M, z i ∈ s') (hm : ∀ i < M, (z i).1 ≤ (z (i + 1)).1)
    (h : ∀ i < M, inside (Icc (z i).1 (z (i + 1)).1) s = inside (Icc (z i).1 (z (i + 1)).1) s') :
    ∀ j ≤ M, (z 0).1 ≤ (z j).1 ∧ inside (Icc (z 0).1 (z j).1) s = inside (Icc (z 0).1 (z j).1) s' := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨le_rfl, by rw [inside_point _ hs, inside_point _ hs']⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hm j (by omega)
    refine ⟨h1.trans h3, ?_⟩
    rw [Zone.inside_Icc hs (hz j (by omega)) h1 h3, Zone.inside_Icc hs' (hz' j (by omega)) h1 h3, h2,
      h j (by omega)]

end TameBins.Agree
