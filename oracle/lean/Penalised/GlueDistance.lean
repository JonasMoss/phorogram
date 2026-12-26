module
public import Penalised.ErrorGrid
public import Penalised.BoundaryBlocks
import Mathlib.Tactic

/-! A small global repair in squared distance transfers patch risk. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem glue_patch_int {n : ℕ} {B : Bins} {f : ℝ → ℝ} (hf : H1Density f)
    (h : FreePartition B) (X : Fin n → ℝ) :
    IntervalIntegrable (fun t => (f t - histogram X B t)^2) volume 0 1 := by
  have hm : MemLp (histogram X B) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (h.histogram_integrable X).1.aestronglyMeasurable).mpr
      (h.integrate X (fun c _ => c^2) (fun _ => continuous_const)).1.1
  have hn : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    have hc := hf.ac.continuousOn
    exact (memLp_two_iff_integrable_sq hc.intervalIntegrable.1.aestronglyMeasurable).mpr
      (hc.pow 2).intervalIntegrable.1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hn.sub hm).integrable_sq

theorem risk_of_fitDistSq (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {n : ℕ} {B D : Bins} {X : Fin n → ℝ} {f : ℝ → ℝ} {a b r : ℝ},
      H1Density f → FreePartition B → FreePartition D →
      0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ r → r * fitDistSq X D B ≤ τ →
      |r * (∫ t in a..b, (f t - histogram X D t)^2) - L| ≤ τ →
      |r * (∫ t in a..b, (f t - histogram X B t)^2) - L| ≤ ε := by
  let K := (|L|+1)/ε
  have hk : 0 < K := by unfold K; positivity
  have hke : K*ε = |L|+1 := div_mul_cancel₀ _ he.ne'
  let P := K*(K+1)
  have hp : 0 < P := by unfold P; positivity
  let τ := 1/(1+P+K)
  have ht : (1+P+K)*τ = 1 := mul_div_cancel₀ _ (by positivity)
  refine ⟨τ, by unfold τ; positivity, ?_⟩
  intro n B D X f a b r hf hB hD ha hab hb hr hdist hL
  have sub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hi := (glue_patch_int hf hB X).mono_set sub
  have hj := (glue_patch_int hf hD X).mono_set sub
  have hu := boundary_dist_int hD hB X
  have hz := hu.mono_set sub
  have hd : r * (∫ t in a..b, (histogram X D t - histogram X B t)^2) ≤ τ :=
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
      (ae_of_all _ (fun _ => sq_nonneg _)) hu) hr).trans hdist
  have bound (q : ℝ) (hq : q = K ∨ q = -K) :
      q * (r * (∫ t in a..b, (f t - histogram X B t)^2) -
        r * (∫ t in a..b, (f t - histogram X D t)^2)) ≤ L + τ + P*τ := by
    have hpt (u v z : ℝ) : q*((z-u)^2-(z-v)^2) ≤ (z-v)^2 + P*(v-u)^2 := by
      unfold P
      rcases hq with rfl | rfl
      · linarith only [sq_nonneg (z-v-K*(v-u))]
      · linarith only [sq_nonneg (z-v+K*(v-u)), mul_nonneg hk.le (sq_nonneg (v-u))]
    have h := intervalIntegral.integral_mono_on hab
      ((hi.sub hj).const_mul q) (hj.add (hz.const_mul P))
      (fun t _ => hpt (histogram X B t) (histogram X D t) (f t))
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hj,
      intervalIntegral.integral_add hj (hz.const_mul _),intervalIntegral.integral_const_mul] at h
    linarith only [mul_le_mul_of_nonneg_left h hr, (abs_le.mp hL).2,
      mul_le_mul_of_nonneg_left hd hp.le]
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hk).mp
    linarith only [bound (-K) (.inr rfl), mul_le_mul_of_nonneg_left (abs_le.mp hL).1 hk.le,
      ht, hke, le_abs_self L]
  · apply (mul_le_mul_iff_right₀ hk).mp
    linarith only [bound K (.inl rfl), mul_le_mul_of_nonneg_left (abs_le.mp hL).2 hk.le,
      ht, hke, le_abs_self L]

end OracleCount.Penalised.Local
