import Survey.FlatTame
import FloorTame.Seen
import FlatPrice.Class

/-! # One simple rule with a constant price

All upper bounds for the tree of `Survey.flat_tree` in one theorem. It is the partner of `Survey.simple_rule`, for the rule
with the price lam N / (n² |I|) that cuts only intervals with at least K log n observations. Each rate comes from one good
tree for f and the bound `Survey.FlatBound`. The tree for the smoothness classes is in `FlatPrice.Class`. That no estimator
has a better exponent on these classes is `Survey.class_bound`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.PrunedTree OracleCount.TameRisk

variable {lam K : ℝ} {B : ∀ n, Sample n → Bins} {f : ℝ → ℝ}

/-- **Rough densities**, uniformly for a bounded roughness. -/
theorem FlatBound.rough (hlam : 0 ≤ lam) (hK : 1 ≤ K) (h4 : FlatBound lam K B) {p W : ℝ} (hp : 2/3 ≤ p) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, RoughOf p f → (roughness p fun x => f x ^ 2) ≤ W → ∀ n : ℕ, 2 ≤ n →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ) := by
  have hp0 : 0 < p := by linarith
  refine ⟨(lam * (20 * K + 48) + 72) * (1 + W^(2/(3*p)))^(3/2:ℝ), by positivity, fun f hf hle n hn => ?_⟩
  have h2 : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact hf.qdens.memLp
  have hV : ∀ S, RoughRisk.Family S → RoughRisk.rough (SquareRisk.sq f) S ≤ W^(2/(3*p)) := fun S hS => by
    rcases hp.eq_or_lt with rfl | hp1
    · refine (hf.le_two_thirds S hS).trans (hle.trans_eq ?_)
      norm_num
    · refine (Good.rough_power hp1 hf.le S hS).trans ?_
      have := Good.order_nonneg hf.le
      gcongr
  obtain ⟨T, hT, hTm, hc⟩ := Flat.rough_flat hf.qdens hV hn hK
  refine ((h4 f (fun x _ => hf.nonneg x) hf.mass h2 n hn).2 T hT ((massive_iff (by omega)).mp hTm)).trans ?_
  rw [flatCost_eq hT hf.mass h2]
  exact Flat.absorb_flat (by positivity) hn hlam (Good.square_bound hf.qdens hV) hc

/-- **Smoothness classes.** The exponent is the one of `Survey.class_bound`. -/
theorem FlatBound.class (hlam : 0 ≤ lam) (hK : 1 ≤ K) (h4 : FlatBound lam K B) {α p L b : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hp2 : p ≤ 2) (hL : 0 < L) (hb : b = 1/p - α) (hb0 : 0 < b) (hb1 : b < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
      ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) := by
  obtain ⟨C, hC, k, h⟩ := Flat.class_flat hα hp hp2 hL hb hb0 hb1 hK
  obtain ⟨F, hF, hF2⟩ := Good.class_square hα hp hp2 hL hb hb1
  refine ⟨5 * lam * C + 5 * lam + 16 * (1 + F), by positivity, k, ?_⟩
  filter_upwards [h, eventually_ge_atTop 3] with n h hn f hf
  obtain ⟨T, hT, hm, hc⟩ := h f (stepClass_iff.mp hf)
  obtain ⟨hi, hr⟩ := h4 f hf.nonneg hf.mass hf.square n (by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  rw [risk_lintegral hf.square hi]
  refine ENNReal.ofReal_le_ofReal ((hr T hT ((massive_iff (by omega)).mp hm)).trans ?_)
  rw [flatCost_eq hT hf.mass hf.square]
  set R := Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b))) with hR
  have hc' : bias f T + ∑ i ∈ T, Flat.noise f n i ≤ C * R := hc.trans_eq (mul_assoc _ _ _)
  have h1 : 1/(n:ℝ) ≤ R := by
    have a1 : 1/(n:ℝ) ≤ (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b))) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (Good.rate_le_one (α := α) hb0 hb1))
    exact a1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_log hn)))
  have h2 : 1/(n:ℝ)^2 ≤ R := by
    refine le_trans ?_ h1
    gcongr; nlinarith
  have h3 := hF2 f (stepClass_iff.mp hf)
  calc _ = 5 * lam * (bias f T + ∑ i ∈ T, Flat.noise f n i) + 5 * lam * (1/n) +
        16 * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * (1/(n:ℝ)^2) := by ring
    _ ≤ 5 * lam * (C * R) + 5 * lam * R + 16 * (1 + F) * R := by gcongr
    _ = _ := by rw [hR]; ring

section Tame
universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

/-- **What the floor can miss** is at most (log n)^(2/3) times the order of the best bins. -/
theorem unseen_le_M (hL : TameBins.OMinimal L) (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (h2 : MemLp f 2 (volume.restrict (Ioc 0 1))) (hne : ¬ PiecewiseConstant f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, unseen f (Real.log n / n) ≤ C * Real.log n ^ (2/3:ℝ) * M f n := by
  have h : L2Dens f := ⟨(tamePieces L hL f hf).1, h0, h2, h1⟩
  obtain ⟨E, hE⟩ := TameRate.places_tame hL hf h
  refine FloorTame.peak_log h hE ?_
  have := TameRate.M_one_pos (Infinite.cut_sDens h) (TameRate.pieces_cut (tamePieces L hL f hf).2.1)
    fun h => hne (TameRate.const_cut h)
  rwa [TameRate.M_cut] at this

/-- **Against the best bins after the data.** -/
theorem FlatBound.best (hlam : 0 ≤ lam) (hK : 0 < K) (h4 : FlatBound lam K B) (hL : TameBins.OMinimal L)
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : MemLp f 2 (volume.restrict (Ioc 0 1))) (hne : ¬ PiecewiseConstant f) :
    RateAt B f fun n => Real.log n ^ (2/3:ℝ) * bestRisk f n := by
  obtain ⟨C1, hC1, a1⟩ := h4.tame hlam hK hL hf h0 h1 h2 hne
  obtain ⟨C2, hC2, a2⟩ := unseen_le_M hL hf h0 h1 h2 hne
  have h : L2Dens f := ⟨(tamePieces L hL f hf).1, h0, h2, h1⟩
  obtain ⟨C, hC, a3⟩ := to_best (p := 2/3) (a := fun n => ∫ X, loss f (hist X (B n X)) ∂samples f n)
    (best_rate L hL hf h0 h2 h1 hne).1 ⟨C1*(1 + C2), by positivity, by
      filter_upwards [a1, a2, eventually_ge_atTop 3] with n a1 a2 hn
      have hM : 0 ≤ M f n := by
        change 0 ≤ TameRate.M f n
        rw [← TameRate.M_cut]; exact TameRate.low_int_nonneg (Infinite.cut_sDens h) n zero_le_one
      have hl : 1 ≤ Real.log n ^ (2/3:ℝ) := Real.one_le_rpow (one_le_log hn) (by norm_num)
      have a4 := le_mul_of_one_le_left hM hl
      calc _ ≤ C1 * (M f n + unseen f (Real.log n / n)) := a1
        _ ≤ C1 * (Real.log n ^ (2/3:ℝ) * M f n + C2 * Real.log n ^ (2/3:ℝ) * M f n) := by gcongr
        _ = _ := by ring⟩
  exact ⟨C, hC, a3.mono fun n h => h.trans_eq (mul_assoc _ _ _)⟩

end Tame

/-- **One simple rule.** There is a rule B that takes a tree with the largest gain minus 2500 times the price N / (n² |I|),
among the trees that cut only intervals with at least 100 log n observations. It knows nothing about f. Its histogram is
measurable in the sample and the place, and its mean loss has the bound of `Survey.flat_tree` for every density f with ∫f²
finite. So the mean loss exists, and it is at most as follows.

* Let p ≥ 2/3 and W > 0. For every n ≥ 2 and every f with V_p(f²) ≤ W: C (log n / n)^(2/3).
* Let 0 < α ≤ 1, 0 < p ≤ 2, L > 0 and 0 < b < 1/2 for b = 1/p - α. For large n and every f in the class:
  C (log n)^k n^(-r), with r the smaller one of 2α/(2α+1) and (1-2b)/(1-b).
* Let f be definable in an o-minimal structure on the reals. If J(f) is finite: C n^(-2/3) for large n. If ∫f² is finite and
  f is not piecewise constant: C (Mₙ + unseen(f, log n / n)) for large n, and also C (log n)^(2/3) times the mean loss of
  the best bins after the data. Here J(f) can be infinite.
* At the pole (1-β) x^(-β), for large n: C n^(-2/3) for β < 1/4, C n^(-2/3) log n for β = 1/4, and
  C (log n / n)^((1-2β)/(1-β)) for 1/4 < β < 1/2.

B is the same in all of them. In the first two C and k do not depend on f, in the others C does. -/
theorem flat_rule.{u, v} : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    (∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧ FlatBound 2500 100 B ∧
    (∀ p ≥ 2/3, ∀ W > 0, ∃ C : ℝ, 0 < C ∧ ∀ f, RoughOf p f → (roughness p fun x => f x ^ 2) ≤ W → ∀ n : ℕ, 2 ≤ n →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ)) ∧
    (∀ α p L b : ℝ, 0 < α → α ≤ 1 → 0 < p → p ≤ 2 → 0 < L → b = 1/p - α → 0 < b → b < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b))))) ∧
    (∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L → ∀ f, TameBins.DefinableFun L f →
      (∀ x, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 →
        (FiniteJ f → RateAt B f fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
        (MemLp f 2 (volume.restrict (Ioc 0 1)) → ¬ PiecewiseConstant f →
          RateAt B f (fun n => M f n + unseen f (Real.log n / n)) ∧
          RateAt B f fun n => Real.log n ^ (2/3:ℝ) * bestRisk f n)) ∧
    ∀ β : ℝ, 0 < β → β < 1/2 →
      (β < 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
      (β = 1/4 → RateAt B (pole β) fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n) ∧
      (1/4 < β → RateAt B (pole β) fun n => (Real.log n / n)^((1-2*β)/(1-β))) := by
  obtain ⟨B, h1, h2, h3, h4⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  have hl : (0:ℝ) ≤ 2500 := by norm_num
  have hK : (1:ℝ) ≤ 100 := by norm_num
  have hK0 : (0:ℝ) < 100 := by norm_num
  exact ⟨B, h1, h3, h2, h4, fun p hp W hW => h4.rough hl hK hp hW,
    fun α p L b hα _ hp hp2 hL hb hb0 hb1 => h4.class hl hK hα hp hp2 hL hb hb0 hb1,
    fun L _ hL f hf h0 h => ⟨h4.finite hl hK0 hL hf h0 h, fun hm hne =>
      ⟨h4.tame hl hK0 hL hf h0 h hm hne, h4.best hl hK0 hL hf h0 h hm hne⟩⟩, fun β h0 h => h4.pole hl hK0 h0 h⟩

end Survey
