module
public import AllowedBins.Path
public import Penalised.FastCross
import Mathlib.Tactic

/-! The least squares score of a histogram, compared with a random constant that does not depend
on the bins. The error is a bias term and a noise term. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised SharpRisk Penalised.Extreme.Fast Penalised.Extreme.Fast.Bias

variable {f g T : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {C : Bins} {R : ℝ × ℝ → ℝ} {h κ : ℝ}

/-- The noise of the bins of C, from the bound R. -/
def noiseOf (R : ℝ × ℝ → ℝ) (C : Bins) : ℝ := ∑ c ∈ C, R c^2/(c.2-c.1)

/-- The integral of the squared slope. -/
def slopeEnergy (g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, g x^2

theorem slopeEnergy_nonneg (g : ℝ → ℝ) : 0 ≤ slopeEnergy g :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem noiseOf_nonneg (hC : FreePartition C) (R : ℝ × ℝ → ℝ) : 0 ≤ noiseOf R C :=
  Finset.sum_nonneg fun c hc => div_nonneg (sq_nonneg _) (sub_pos.2 (hC.proper c hc).2.1).le

/-- T is absolutely continuous, with slope at most κ times |g|. -/
structure Tame (T g : ℝ → ℝ) (κ : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval T 0 1
  slope : ∀ x ∈ Ioo (0:ℝ) 1, |deriv T x| ≤ κ*|g x|

theorem unit_sub {c : ℝ × ℝ} (h : Inside c) : uIcc c.1 c.2 ⊆ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le h.2.1.le, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc h.1 h.2.2

theorem sum_bins (hC : FreePartition C) (X : Fin n → ℝ) (T : ℝ → ℝ) :
    ∑ c ∈ C, ∑ i, (if c.1 ≤ X i ∧ X i < c.2 then T (X i) else 0) =
      ∑ i, if 0 ≤ X i ∧ X i < 1 then T (X i) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 ≤ X i ∧ X i < 1
  · obtain ⟨c, hc, hic⟩ := hC.covers _ hi
    rw [ite_eq_left hi, Finset.sum_eq_single c, ite_eq_left ⟨hic.1, hic.2⟩]
    · exact fun b hb hne => ite_eq_right fun h =>
        disjoint_left.1 (hC.disjoint hb hc hne) ⟨h.1, h.2⟩ hic
    · exact fun h => (h hc).elim
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun c hc => ite_eq_right fun h => hi ?_
    obtain ⟨h1, h2, h3⟩ := hC.proper c hc
    exact ⟨h1.trans h.1, h.2.trans_le h3⟩

/-- The centred term of the test function T, over all bins. -/
def crossSum (T f : ℝ → ℝ) (X : Fin n → ℝ) (C : Bins) (v : ℝ × ℝ → ℝ) : ℝ :=
  (∑ c ∈ C, localTerm T f X c.1 c.2 (v c))/n

theorem cross_le (hf : Dens f g) (hn : 0 < n) (hC : FreePartition C) (hR : Controls f X C R)
    (hT : Tame T g κ) (hκ : 0 ≤ κ) (hh : ∀ c ∈ C, c.2-c.1 ≤ h) {v : ℝ × ℝ → ℝ}
    (hv : ∀ c ∈ C, ∃ z ∈ Icc c.1 c.2, T z = v c) :
    |crossSum T f X C v| ≤ κ*(noiseOf R C + h^2*slopeEnergy g) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold crossSum noiseOf slopeEnergy
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', ← sum_integral_eq hC (hf.sq 0 1), Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  have hi : Inside c := hC.proper c hc
  have hw := sub_pos.2 hi.2.1
  obtain ⟨z, hz, hz'⟩ := hv c hc
  have hac := hT.ac.mono (unit_sub hi)
  have h1 := local_bound (X := X) hf hn hi hac hz (R := n*R c) fun t ht => by
    rw [Extreme.centered_eq hf hn X hi.1 ht.1 (ht.2.trans hi.2.2), abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left (hR c hc t ht) hn'.le
  rw [hz'] at h1
  have hR0 : 0 ≤ R c := (abs_nonneg _).trans (hR c hc _ (left_mem_Icc.2 hi.2.1.le))
  set V := ∫ t in c.1..c.2, |g t| with hV
  set G := ∫ t in c.1..c.2, g t^2 with hG
  have h2 : variationCost T c ≤ κ*V := by
    rw [hV, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hi.2.1.le hac.intervalIntegrable_deriv.abs
      ((hf.int _ _).abs.const_mul κ) fun x hx => hT.slope x ⟨hi.1.trans_lt hx.1, hx.2.trans_le hi.2.2⟩
  have h3 : V^2 ≤ (c.2-c.1)*G := by
    -- the mean of (|g| - V/w)^2 is nonnegative
    have h4 : 0 ≤ ∫ t in c.1..c.2, (|g t| - V/(c.2-c.1))^2 :=
      intervalIntegral.integral_nonneg_of_forall hi.2.1.le fun _ => sq_nonneg _
    have h5 : ∫ t in c.1..c.2, (|g t| - V/(c.2-c.1))^2 = G - V^2/(c.2-c.1) := by
      have e : (fun t => (|g t| - V/(c.2-c.1))^2) =
          fun t => g t^2 - 2*(V/(c.2-c.1))*|g t| + (V/(c.2-c.1))^2 := by
        funext t; rw [sub_sq, sq_abs]; ring
      rw [e, intervalIntegral.integral_add ((hf.sq _ _).sub ((hf.int _ _).abs.const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub (hf.sq _ _)
        ((hf.int _ _).abs.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, ← hV, ← hG]
      field_simp; ring
    rw [h5, sub_nonneg, div_le_iff₀ hw] at h4
    linarith
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall hi.2.1.le fun _ => sq_nonneg _
  have h4 : 2*(R c*V) ≤ R c^2/(c.2-c.1) + h^2*G := by
    have h5 : 2*(R c*V) ≤ R c^2/(c.2-c.1) + (c.2-c.1)*V^2 := by
      have : R c^2/(c.2-c.1) + (c.2-c.1)*V^2 - 2*(R c*V) = (R c-(c.2-c.1)*V)^2/(c.2-c.1) := by
        field_simp; ring
      have h6 : 0 ≤ (R c-(c.2-c.1)*V)^2/(c.2-c.1) := by positivity
      linarith
    have h6 : (c.2-c.1)*V^2 ≤ h^2*G := by
      calc _ ≤ (c.2-c.1)*((c.2-c.1)*G) := mul_le_mul_of_nonneg_left h3 hw.le
        _ = (c.2-c.1)^2*G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (hh c hc) 2) hG0
    linarith
  calc _ ≤ 2*(n*R c)*(κ*V) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = κ*(2*(R c*V))*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hκ) hn'.le

theorem bias_total (hf : Dens f g) (hC : FreePartition C) (hh : ∀ c ∈ C, c.2-c.1 ≤ h) :
    0 ≤ ∑ c ∈ C, SharpRisk.bias f c.1 c.2 ∧
      ∑ c ∈ C, SharpRisk.bias f c.1 c.2 ≤ h^2*slopeEnergy g := by
  refine ⟨Finset.sum_nonneg fun c hc => bias_nonneg (hC.proper c hc).2.1.le, ?_⟩
  unfold slopeEnergy
  rw [← sum_integral_eq hC (hf.sq 0 1), Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => (bias_le_energy hf (hC.proper c hc).2.1.le).trans ?_
  have hw := sub_pos.2 (hC.proper c hc).2.1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (hh c hc) 2)
    (intervalIntegral.integral_nonneg_of_forall (hC.proper c hc).2.1.le fun _ => sq_nonneg _)

theorem mass_total (hC : FreePartition C) (hR : Controls f X C R) :
    0 ≤ ∑ c ∈ C, massErr f X c.1 c.2^2/(c.2-c.1) ∧
      ∑ c ∈ C, massErr f X c.1 c.2^2/(c.2-c.1) ≤ noiseOf R C := by
  have hw (c) (hc : c ∈ C) := sub_pos.2 (hC.proper c hc).2.1
  refine ⟨Finset.sum_nonneg fun c hc => div_nonneg (sq_nonneg _) (hw c hc).le,
    Finset.sum_le_sum fun c hc => div_le_div_of_nonneg_right ?_ (hw c hc).le⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (hR c hc _ (right_mem_Icc.2 (hC.proper c hc).2.1.le)) 2

/-- The true loss of the histogram on C. -/
theorem ise_le (hf : Dens f g) (hC : FreePartition C) (hR : Controls f X C R)
    (hh : ∀ c ∈ C, c.2-c.1 ≤ h) : ise f X C ≤ h^2*slopeEnergy g + noiseOf R C := by
  have h1 : ise f X C = ∑ c ∈ C, SharpRisk.bias f c.1 c.2 +
      ∑ c ∈ C, massErr f X c.1 c.2^2/(c.2-c.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc => binLossOf_bias hf.cont X (hC.proper c hc).2.1
  rw [h1]
  exact add_le_add (bias_total hf hC hh).2 (mass_total hC hR).2

/-- A random constant that does not depend on the bins. -/
def base (T : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := 2*((∑ i, if 0 ≤ X i ∧ X i < 1 then T (X i) else 0)/n)

/-- **The least squares score.** Up to a constant it is noise minus bias minus the centred term. -/
theorem energy_eq (hf : Dens f g) (hn : 0 < n) (hC : FreePartition C) :
    energy X C = base f X - (∫ x in (0:ℝ)..1, f x^2) + (∑ c ∈ C, massErr f X c.1 c.2^2/(c.2-c.1) -
      ∑ c ∈ C, SharpRisk.bias f c.1 c.2 - 2*crossSum f f X C (avg f)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : IntervalIntegrable (fun x => f x^2) volume 0 1 := (hf.cont.pow 2).intervalIntegrable _ _
  unfold energy base crossSum
  rw [← sum_bins hC, ← sum_integral_eq hC hi, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hw := (sub_pos.2 (hC.proper c hc).2.1).ne'
  have ha : (c.2-c.1)*avg f c = prim f c.2 - prim f c.1 := mul_div_cancel₀ _ hw
  have hb : SharpRisk.bias f c.1 c.2 = (∫ x in c.1..c.2, f x^2) - (c.2-c.1)*avg f c^2 := by
    have h1 := centered hf.cont (φ := fun y => y^2) (show Continuous fun x => f x^2 from hf.cont.pow 2) (hC.proper c hc) (fun y => 2*y)
    unfold Bias.gap at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Bias.residual, avg]; ring
  have hs : sampleMass X c.1 c.2 = (c.2-c.1)*avg f c + massErr f X c.1 c.2 := by
    rw [ha, massErr]; ring
  rw [hb]
  unfold localTerm sampleHeight
  rw [hs]
  simp only [← pow_two]
  field_simp
  ring

/-- Both sides of the comparison for least squares. -/
theorem energy_near (hf : Dens f g) (ht : Tame f g 1) (hn : 0 < n) (hC : FreePartition C)
    (hR : Controls f X C R) (hh : ∀ c ∈ C, c.2-c.1 ≤ h) :
    |energy X C - (base f X - ∫ x in (0:ℝ)..1, f x^2)| ≤ 3*(noiseOf R C + h^2*slopeEnergy g) := by
  have h1 := abs_le.1 (cross_le hf hn hC hR ht zero_le_one hh (v := avg f) fun c hc => by
    obtain ⟨z, hz, hz'⟩ := avg_attained hf.cont (hC.proper c hc)
    exact ⟨z, Ioo_subset_Icc_self hz, hz'⟩)
  have h2 := bias_total hf hC hh
  have h3 := mass_total hC hR
  have h4 := noiseOf_nonneg hC R
  rw [energy_eq hf hn hC, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, slopeEnergy_nonneg g,
    mul_nonneg (sq_nonneg h) (slopeEnergy_nonneg g)]

end OracleCount.AllowedBins
