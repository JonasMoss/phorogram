import Survey.FlatPrice
import Survey.Tame
import FloorTame.Main

/-! # The tree with a constant price, for tame densities

The rule of `Survey.flat_tree` has a constant price and cuts only intervals with at least K log n observations. So it does
not see a part of f with less mass than about log n / n. For tame f this is the only loss against Mₙ, the order of the best
bins. If J(f) is finite, the loss is at most of order n^(-2/3), and there is no logarithm. These are parts 3 and 4 of
Theorem 14 of oracle/entries/roughness.md. The trees are in `FloorTame`. -/

open MeasureTheory Set Filter FirstOrder
noncomputable section
namespace Survey
open OracleCount OracleCount.PrunedTree OracleCount.TameRisk

variable {lam K : ℝ} {B : ∀ n, Sample n → Bins} {f : ℝ → ℝ}

/-- What a part of (0,1] with mass at most t can hold of ∫f²: the supremum over all such parts. For t = log n / n and a
tame f with a pole it has the order of Fₙ in the entry. There only the parts next to the poles are taken, and each has the
mass log n / n. -/
def unseen (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {v | ∃ A ⊆ Ioc (0:ℝ) 1, MeasurableSet A ∧ ∫ x in A, f x ≤ t ∧ v = ∫ x in A, f x ^ 2}

/-- One part with mass at most t is below `unseen`. -/
theorem le_unseen (h : L2Dens f) {A : Set ℝ} {t : ℝ} (hA : A ⊆ Ioc 0 1) (hm : MeasurableSet A)
    (ht : ∫ x in A, f x ≤ t) : ∫ x in A, f x ^ 2 ≤ unseen f t := FloorTame.le_peak h hA hm ht

/-- **`unseen` is no larger than what the parts next to the poles hold**, up to a factor 2. Let A be the union of these
parts, and let f ≤ H outside A. Let A' be the part whose end is highest. So f ≥ H there, and its mass is t. -/
theorem unseen_le (h : L2Dens f) {A A' : Set ℝ} {t H : ℝ} (hA : A ⊆ Ioc 0 1) (hA' : A' ⊆ A)
    (hm' : MeasurableSet A') (ht0 : 0 ≤ t) (ht : t ≤ ∫ x in A', f x) (hH : 0 ≤ H) (h1 : ∀ x ∈ Ioc (0:ℝ) 1, x ∉ A → f x ≤ H)
    (h2 : ∀ x ∈ A', H ≤ f x) : unseen f t ≤ 2 * ∫ x in A, f x ^ 2 := by
  have a1 : unseen f t ≤ _ := FloorTame.peak_le_height h ht0 hH
  have i2 := h.int_two.mono_set hA
  have a2 : ∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ^ 2 ≤ ∫ x in A, f x ^ 2 :=
    setIntegral_mono_set i2 (ae_of_all _ fun x => sq_nonneg _)
      (ae_of_all _ fun x hx => by_contra fun hn => absurd (h1 x hx.1 hn) (not_le.mpr hx.2))
  have a3 : H * t ≤ ∫ x in A', f x ^ 2 := by
    calc _ ≤ H * ∫ x in A', f x := by gcongr
      _ = ∫ x in A', H * f x := (integral_const_mul _ _).symm
      _ ≤ _ := setIntegral_mono_on ((h.int_one.mono_set (hA'.trans hA)).const_mul H) (i2.mono_set hA') hm'
          fun x hx => by have := h2 x hx; have := h.nonneg x; nlinarith
  have a4 : ∫ x in A', f x ^ 2 ≤ ∫ x in A, f x ^ 2 :=
    setIntegral_mono_set i2 (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hA')
  linarith

/-- The mean loss of B at f is at most C a(n) for large n. Here C depends on f. -/
def RateAt (B : ∀ n, Sample n → Bins) (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * a n

/-- From a tree to the mean loss. -/
theorem FlatBound.rate (hlam : 0 ≤ lam) (h4 : FlatBound lam K B) (h : L2Dens f) {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n : ℕ in atTop, c * (1/(n:ℝ)) ≤ a n) (ht : FloorTame.Reaches f K a) : RateAt B f a := by
  have h2 : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact h.two
  have hF : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ht.risk (A := 5*lam) (B := 5*lam + 16*(1 + ∫ x in (0:ℝ)..1, f x ^ 2)) (by positivity) hc ha ?_
  filter_upwards [eventually_ge_atTop 2] with n hn T hT hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h5 := (h4 f (fun x _ => h.nonneg x) h.mass h2 n hn).2 T hT fun i hi => by rw [← mass_dyad]; exact hm i hi
  have e : flatCost f n T = FloorTame.flatCost f n T := by
    rw [flatCost_eq hT h.mass h2, FloorTame.flatCost, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Flat.noise]; ring
  rw [e] at h5
  refine h5.trans ?_
  have h6 : 16/(n:ℝ)^2 ≤ 16/n := by gcongr; nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 1 + ∫ x in (0:ℝ)..1, f x ^ 2)
  calc _ ≤ 5*lam*FloorTame.flatCost f n T + 5*lam/n + 16/n*(1 + ∫ x in (0:ℝ)..1, f x ^ 2) := by linarith
    _ = _ := by ring

/-- 1/n is at most n^(-2/3). -/
theorem one_div_le_rate {n : ℕ} (hn : 1 ≤ n) : 1/(n:ℝ) ≤ (n:ℝ)^(-(2/3):ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

section Tame
universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

/-- **Part 3 of Theorem 14.** -/
theorem FlatBound.tame (hlam : 0 ≤ lam) (hK : 0 < K) (h4 : FlatBound lam K B) (hL : TameBins.OMinimal L)
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : MemLp f 2 (volume.restrict (Ioc 0 1))) (hne : ¬ PiecewiseConstant f) :
    RateAt B f fun n => M f n + unseen f (Real.log n / n) := by
  have h : L2Dens f := ⟨(tamePieces L hL f hf).1, h0, h2, h1⟩
  have hS := Infinite.cut_sDens h
  have hM : 0 < TameRate.M f 1 := by
    have := TameRate.M_one_pos hS (TameRate.pieces_cut (tamePieces L hL f hf).2.1) fun h => hne (TameRate.const_cut h)
    rwa [TameRate.M_cut] at this
  refine h4.rate hlam h hM ?_ (FloorTame.tame_floor hL hf h hne hK)
  filter_upwards [eventually_ge_atTop 3, FloorTame.log_div_zero.eventually_le_const (show (0:ℝ) < 1 by norm_num)]
    with n hn h3
  have a1 := TameRate.M_ge hS (by omega : 0 < n)
  rw [TameRate.M_cut, TameRate.M_cut] at a1
  have hl := one_le_log hn
  have a2 := FloorTame.peak_pos h (t := Real.log n / n) (by positivity) h3
  have a3 := mul_le_mul_of_nonneg_left (one_div_le_rate (by omega : 1 ≤ n)) hM.le
  change _ ≤ TameRate.M f n + FloorTame.peak f (Real.log n / n)
  linarith

/-- **Part 4 of Theorem 14**, also for piecewise constant f. That ∫f² is finite follows. -/
theorem FlatBound.finite (hlam : 0 ≤ lam) (hK : 0 < K) (h4 : FlatBound lam K B) (hL : TameBins.OMinimal L)
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hJ : FiniteJ f) :
    RateAt B f fun n => (n:ℝ)^(-(2/3):ℝ) := by
  refine h4.rate hlam (FloorTame.finite_l2 hL hf h0 h1 hJ) one_pos ?_ (FloorTame.finite_floor hL hf h0 h1 hJ hK)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul]; exact one_div_le_rate hn

end Tame

/-- **Piecewise constant densities**, the last part of Theorem 14. -/
theorem FlatBound.const (hlam : 0 ≤ lam) (hK : 0 < K) (h4 : FlatBound lam K B) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hc : PiecewiseConstant f) : RateAt B f fun n => Real.log n / n := by
  obtain ⟨F, -, hF⟩ := FloorTame.const_bound hc
  have h : L2Dens f := ⟨hm, h0, MemLp.of_bound hm.aestronglyMeasurable F
    (hF.mono fun x hx => by rwa [Real.norm_of_nonneg (h0 x)]), h1⟩
  refine h4.rate hlam h one_pos ?_ (FloorTame.const_tree h hc hK)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have := one_le_log hn
  rw [one_mul]; gcongr

/-- **The pole (1-β) x^(-β).** No o-minimal structure is used. -/
theorem FlatBound.pole (hlam : 0 ≤ lam) (hK : 0 < K) (h4 : FlatBound lam K B) {β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) :
    (β < 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
    (β = 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n) ∧
    (1/4 < β → RateAt B (pole β) fun n => (Real.log n / n)^((1-2*β)/(1-β))) := by
  have h := Shape.pow_dens h1
  obtain ⟨p1, p2, p3⟩ := FloorTame.pole_floor h0 h1 hK
  refine ⟨fun hb => h4.rate hlam h one_pos ?_ (p1 hb), fun hb => h4.rate hlam h one_pos ?_ (p2 hb),
    fun hb => h4.rate hlam h one_pos ?_ (p3 hb)⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul]; exact one_div_le_rate hn
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [one_mul]
    exact (one_div_le_rate (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_log hn))
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hl := one_le_log hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hb0 : 0 < 1-β := by linarith
    rw [one_mul]
    calc 1/(n:ℝ) = (1/(n:ℝ))^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (1/(n:ℝ))^((1-2*β)/(1-β)) := Real.rpow_le_rpow_of_exponent_ge (by positivity)
          ((div_le_one (by linarith)).mpr hn1) ((div_le_one hb0).mpr (by linarith))
      _ ≤ _ := by
          have : 0 ≤ (1-2*β)/(1-β) := div_nonneg (by linarith) hb0.le
          gcongr

/-- **Tame densities with a constant price.** Let lam ≥ 2500 and K ≥ 100. There is a rule B as in `Survey.flat_tree` with the
following mean loss. Let f be a density on [0,1] that is definable in an o-minimal structure on the reals.

* If ∫f² is finite and f is not piecewise constant, at most C (Mₙ + unseen(f, log n / n)) for large n.
* If J(f) is finite, at most C n^(-2/3) for large n. Here f can be piecewise constant.
* If f is piecewise constant, at most C log n / n for large n.

At the pole (1-β) x^(-β) it is at most C n^(-2/3) for β < 1/4, C n^(-2/3) log n for β = 1/4, and
C (log n / n)^((1-2β)/(1-β)) for 1/4 < β < 1/2. By `Survey.best_poles` the best bins have these orders for β ≤ 1/4, and the
last one without log n for β > 1/4. The rule B knows nothing about f, and C depends on f. -/
theorem flat_tame.{u, v} {lam K : ℝ} (hlam : 2500 ≤ lam) (hK : 100 ≤ K) :
    ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule lam K B ∧
      (∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L → ∀ f, TameBins.DefinableFun L f →
        (∀ x, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 →
          (MemLp f 2 (volume.restrict (Ioc 0 1)) → ¬ PiecewiseConstant f →
            RateAt B f fun n => M f n + unseen f (Real.log n / n)) ∧
          (FiniteJ f → RateAt B f fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
          (PiecewiseConstant f → RateAt B f fun n => Real.log n / n)) ∧
      ∀ β : ℝ, 0 < β → β < 1/2 →
        (β < 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
        (β = 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n) ∧
        (1/4 < β → RateAt B (pole β) fun n => (Real.log n / n)^((1-2*β)/(1-β))) := by
  obtain ⟨B, h1, -, h3, h4⟩ := flat_tree hlam hK
  have hl : 0 ≤ lam := by linarith
  have hk : 0 < K := by linarith
  exact ⟨B, h1, h3, fun L _ hL f hf h0 hm => ⟨FlatBound.tame hl hk h4 hL hf h0 hm, FlatBound.finite hl hk h4 hL hf h0 hm,
    FlatBound.const hl hk h4 (tamePieces L hL f hf).1 h0 hm⟩, fun β h0 h1 => FlatBound.pole hl hk h4 h0 h1⟩

end Survey
