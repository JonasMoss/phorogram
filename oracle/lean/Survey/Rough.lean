import Survey.Basic
import SquareRisk.Final

/-! # Rough densities

The limit C ∫ (f|f'|)^(2/3) of the least loss holds for densities without a bound and without bounded variation. What
counts is the roughness of f². Bounded variation (`Survey/Domains.lean`) and H¹ have the same limit. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey

/-- The mean of g on (l,r]. -/
def mean (g : ℝ → ℝ) (l r : ℝ) : ℝ := (∫ x in l..r, g x) / (r - l)

/-- The standard deviation of g(x) for x uniform on (l,r]. -/
def spread (g : ℝ → ℝ) (l r : ℝ) : ℝ := √((∫ x in l..r, (g x - mean g l r)^2) / (r - l))

/-- Finitely many disjoint intervals in [0,1]. -/
structure Disjoint01 (S : Finset (ℝ × ℝ)) : Prop where
  inside : ∀ I ∈ S, 0 ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1
  disjoint : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun I => Ioc I.1 I.2

/-- The roughness of order p is finite: the sums of (spread / length)^p · length are bounded. It stands for ∫|g'|^p. -/
def FiniteRoughness (p : ℝ) (g : ℝ → ℝ) : Prop := ∃ V, ∀ S, Disjoint01 S →
  ∑ I ∈ S, (spread g I.1 I.2 / (I.2 - I.1))^p * (I.2 - I.1) ≤ V

/-- A density on [0,1] with ∫f⁴ finite, and with a finite roughness of f² of some order p > 2/3. -/
structure Rough (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  four : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1)
  rough : ∃ p > 2/3, FiniteRoughness p fun x => f x ^ 2

/-- f has the slope d at x in the mean square sense. A derivative is such a slope. -/
def IsSlope (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (∫ y in (x-r)..(x+r), (f y - f x - d * (y-x))^2) / r^3) (𝓝[>] 0) (𝓝 0)

/-- The sums with the standard deviation, in the notation of the library. -/
theorem sum_bias {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) (p : ℝ) {S : Finset (ℝ × ℝ)} (hS : Disjoint01 S) :
    ∑ I ∈ S, (spread g I.1 I.2 / (I.2 - I.1))^p * (I.2 - I.1) =
      ∑ I ∈ S, (OracleCount.SharpRisk.bias g I.1 I.2 / (I.2 - I.1)) ^ (p/2) * (I.2 - I.1) ^ (1-p) := by
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨h0, h1, h2⟩ := hS.inside I hI
  have hL : 0 < I.2 - I.1 := sub_pos.mpr h1
  have hi (a b) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff.mpr (hg.mono_set (by
      rintro x ⟨hx1, hx2⟩
      exact ⟨(le_min ha.1 hb.1).trans_lt hx1, hx2.trans (max_le ha.2 hb.2)⟩)))
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m1 : I.1 ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le.trans h2⟩
  have m2 : I.2 ∈ Icc (0:ℝ) 1 := ⟨h0.trans h1.le, h2⟩
  have e : ∫ x in I.1..I.2, (g x - mean g I.1 I.2)^2 = OracleCount.SharpRisk.bias g I.1 I.2 := by
    rw [OracleCount.SharpRisk.bias, mean]
    have : ∫ x in I.1..I.2, g x = OracleCount.prim g I.2 - OracleCount.prim g I.1 :=
      (intervalIntegral.integral_interval_sub_left (hi _ _ m0 m2) (hi _ _ m0 m1)).symm
    rw [this]
  have hb : 0 ≤ OracleCount.SharpRisk.bias g I.1 I.2 / (I.2 - I.1) :=
    div_nonneg (by rw [← e]; exact intervalIntegral.integral_nonneg h1.le fun _ _ => sq_nonneg _) hL.le
  rw [spread, e, Real.div_rpow (Real.sqrt_nonneg _) hL.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hb,
    Real.rpow_sub hL, Real.rpow_one]
  rw [show (1/2:ℝ) * p = p/2 by ring]
  ring

theorem roughLE_iff {g : ℝ → ℝ} {p V : ℝ} (hg : IntegrableOn g (Ioc 0 1)) :
    OracleCount.RoughRisk.RoughLE g p V ↔ ∀ S, Disjoint01 S →
      ∑ I ∈ S, (spread g I.1 I.2 / (I.2 - I.1))^p * (I.2 - I.1) ≤ V := by
  constructor
  · intro h S hS
    rw [sum_bias hg p hS]
    exact h S ⟨hS.inside, hS.disjoint⟩
  · intro h S hS
    have hS' : Disjoint01 S := ⟨hS.sub, hS.disj⟩
    exact (sum_bias hg p hS').symm.le.trans (h S hS')

theorem Rough.qdens {f : ℝ → ℝ} (h : Rough f) : OracleCount.SquareRisk.QDens f where
  meas := h.meas
  nonneg := h.nonneg
  mass := h.mass
  four := by
    refine (integrable_norm_rpow_iff h.meas.aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
    refine Integrable.congr (f := fun x => f x ^ 4) h.four (ae_of_all _ fun x => ?_)
    change f x ^ 4 = ‖f x‖ ^ (4:ENNReal).toReal
    rw [Real.norm_of_nonneg (h.nonneg x), show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- **Rough densities.** One rule, computed from the sample alone, does the following for every density f on [0,1]
whose square has a finite roughness of some order p > 2/3. The density f has a slope d almost everywhere that it is
positive. The oracle has the risk C n^(-2/3) ∫ (f|d|)^(2/3), the integral is finite, and the rule has the same risk. -/
theorem rough : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ f, Rough f →
    ∃ d : ℝ → ℝ, (∀ᵐ x ∂volume.restrict (Ioc 0 1), 0 < f x → IsSlope f x (d x)) ∧
      IntegrableOn (fun x => (f x * |d x|)^(2/3:ℝ)) (Ioc 0 1) ∧
      HasRisk f (fun _ => oracle f) (C * ∫ x in (0:ℝ)..1, (f x * |d x|)^(2/3:ℝ)) ∧
      HasRisk f (fun n X => loss f (hist X (B n X))) (C * ∫ x in (0:ℝ)..1, (f x * |d x|)^(2/3:ℝ)) := by
  obtain ⟨B, h1, h2, h3⟩ := OracleCount.SquareRisk.square_rule
  refine ⟨B, isRule_iff.mpr ⟨h2, h1⟩, fun f h => ?_⟩
  obtain ⟨p, hp, V, hV⟩ := h.rough
  have hq := h.qdens
  have hi : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) := by
    refine ((integrable_const (1:ℝ)).add h.four).mono' (h.meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change _ ≤ 1 + f x ^ 4
    nlinarith [sq_nonneg (f x ^ 2 - 1), sq_nonneg (f x ^ 2)]
  have hr : OracleCount.RoughRisk.RoughLE (OracleCount.SquareRisk.sq f) p V := (roughLE_iff hi).mpr hV
  have hs := (OracleCount.SquareRisk.squareSlope f hq (hr.graded hp).noGather).1
  have he (n) : (oracle f : Sample n → ℝ) = OracleCount.GeneralPilot.oracleLoss f := funext (oracle_eq f)
  refine ⟨OracleCount.RoughRisk.slope f, hs.at_pos, hs.int, hasRisk_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [he]
    exact .of_forall fun n => hq.oracle_integrable n
  · simp only [oracle_eq]
    exact OracleCount.SquareRisk.squareBest_rough hq hp hr
  · simp only [loss_hist]
    exact hasRisk_iff.mpr (h3 f p V hq hp hr)

end Survey
