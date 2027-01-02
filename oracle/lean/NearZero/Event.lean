module
public import NearZero.Squares
public import NearZero.Gain
public import Penalised.DKW
import Mathlib.Tactic

/-! The event on which the bins of the density 2x near zero can be replaced, and its chance. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory ProbabilityTheory Penalised Real SharpRisk
open scoped Classical

variable {n k : ℕ} {X : Fin n → ℝ} {D E : Bins} {w t p σ η : ℝ}

/-- The numbers of an exceptional sample: large squared masses, a large distance between the
distribution functions, or an unusual mass near t or t/2. -/
def Bad (n k : ℕ) [NeZero n] (w t σ η : ℝ) : Set (Fin n → ℝ) :=
  {X | σ ≤ squares X w k} ∪ ({X | η ≤ discrepancy (densLaw ramp) X} ∪
    ⋃ x ∈ ({t-w,t+w,(t-w)/2,(t+w)/2} : Finset ℝ), {X | (t^2/1000)^2 ≤ massErr (ext ramp) X 0 x^2})

theorem bad_meas [NeZero n] : MeasurableSet (Bad n k w t σ η) := by
  refine (measurableSet_le measurable_const ?_).union
    ((measurableSet_le measurable_const (measurable_discrepancy _)).union
      (Finset.measurableSet_biUnion _ fun x _ => measurableSet_le measurable_const ?_))
  · exact Finset.measurable_sum _ fun j _ => (measurable_sampleMass n _ _).pow_const 2
  · exact ((measurable_sampleMass n _ _).sub_const _).pow_const 2

theorem markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {c m : ℝ}
    (h0 : ∀ x, 0 ≤ Y x) (hi : Integrable Y μ) (hc : 0 < c) (hm : (∫ x, Y x ∂μ) ≤ m) :
    μ.real {x | c ≤ Y x} ≤ m/c := by
  rw [le_div_iff₀ hc,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hi c).trans hm

theorem bad_small [NeZero n] (hw : 0 < w) (hwt : w ≤ t) (ht : 4*t ≤ 1) (hσ : 0 < σ) (hη : 0 < η)
    (hk : (k:ℝ)*w ≤ 3*t) :
    (iidLaw (densLaw ramp) n).real (Bad n k w t σ η) ≤
      (216*(t^3*w)+36*(t^2/n))/σ+(1/n)/η^2+4*((2*t)^2/n/(t^2/1000)^2) := by
  have hf := ramp_h1
  have := hf.prob
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := hw.trans_le hwt
  refine (measureReal_union_le _ _).trans ((add_le_add ?_ ((measureReal_union_le _ _).trans
    (add_le_add ?_ ?_))).trans_eq (add_assoc _ _ _).symm)
  · have hk1 : (k:ℝ)*w ≤ 1 := by linarith
    obtain ⟨h1,h2⟩ := squares_mean hf.dens hn hw hk1 (Q := 6*t*w) (by positivity)
      fun j hj => by
        have h3 : ((j+1:ℕ):ℝ)*w ≤ 3*t := le_trans (by gcongr; exact hj) hk
        have h4 : ((j+1:ℕ):ℝ)*w = j*w+w := by push_cast; ring
        have h5 : (0:ℝ) ≤ j*w := by positivity
        rw [ramp_prim h5 (by rw [h4]; linarith) (by linarith),h4]
        nlinarith
    rw [hf.law_ext] at h1 h2
    refine markov (fun X => squares_nonneg X w k) h1 hσ (h2.trans ?_)
    calc
      (k:ℝ)*(2*(6*t*w)^2+2*(6*t*w/n)) = k*w*(72*(t^2*w)+12*(t/n)) := by ring
      _ ≤ 3*t*(72*(t^2*w)+12*(t/n)) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  · have h1 := discrepancy_second (n := n) (densLaw ramp)
    have h2 : Integrable (fun X : Fin n → ℝ => discrepancy (densLaw ramp) X^2) (iidLaw (densLaw ramp) n) :=
      Integrable.of_bound ((measurable_discrepancy _).pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun X => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (kolmogorovSmirnovDist_nonneg _ _) (kolmogorovSmirnovDist_le_one _ _))
    refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans
      (markov (fun X => sq_nonneg _) h2 (by positivity : 0 < η^2) h1)
    exact pow_le_pow_left₀ hη.le hX 2
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      ((2*t)^2/n/(t^2/1000)^2) fun x hx => ?_).trans ?_)
    · have h1 : 0 ≤ x ∧ x ≤ 2*t := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> constructor <;> linarith
      obtain ⟨h2,h3⟩ := hf.dens.mass_var hn le_rfl h1.1 (by linarith)
      rw [hf.law_ext] at h2 h3
      refine markov (fun X => sq_nonneg _) h2 (by positivity) (h3.trans ?_)
      rw [ramp_prim le_rfl h1.1 (by linarith)]
      have : x^2 ≤ (2*t)^2 := pow_le_pow_left₀ h1.1 h1.2 2
      gcongr; linarith
    · rw [nsmul_eq_mul]
      gcongr
      have : ({t-w,t+w,(t-w)/2,(t+w)/2} : Finset ℝ).card ≤ 4 := Finset.card_le_four
      exact_mod_cast this

/-- What holds off the exceptional samples. -/
theorem good [NeZero n] (hw : 0 < w) (hwt : w ≤ t) (ht : 4*t ≤ 1) (hX : X ∉ Bad n k w t σ η) :
    squares X w k ≤ σ ∧ discrepancy (densLaw ramp) X ≤ η ∧
    ∀ x ∈ ({t-w,t+w,(t-w)/2,(t+w)/2} : Finset ℝ), |sampleMass X 0 x-x^2| ≤ t^2/1000 := by
  simp only [Bad,mem_union,mem_iUnion,not_or,not_exists] at hX
  refine ⟨(not_le.mp hX.1).le,(not_le.mp hX.2.1).le,fun x hx => ?_⟩
  have h1 : 0 ≤ x ∧ x ≤ 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> constructor <;> linarith
  have h2 := hX.2.2 x hx
  have h3 : massErr (ext ramp) X 0 x^2 < (t^2/1000)^2 := not_le.mp h2
  have h4 := (abs_lt_of_sq_lt_sq h3 (by positivity)).le
  rw [massErr,ramp_prim le_rfl h1.1 h1.2] at h4
  simpa using h4

/-- The increase of the penalty from a new cut at t. -/
theorem cut_cost [NeZero n] (hw : 0 < w) (hwt : w ≤ t) (hη : 0 ≤ η) (hk : 2*t ≤ k*w)
    (h1 : squares X w k ≤ σ) (h2 : discrepancy (densLaw ramp) X ≤ η)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hat : w ≤ t-a) (hbt : w ≤ b-t) :
    (t-a)/(b-a)*sampleHeight X t b ≤ √(3*σ)/w+2*t+η/t := by
  have hf := ramp_h1
  have := hf.prob
  have ht0 : 0 < t := hw.trans_le hwt
  have hq : 0 ≤ √(3*σ)/w := by positivity
  have hηt : 0 ≤ η/t := by positivity
  have hh := height_nn X (show t ≤ b by linarith)
  rcases le_total b (2*t) with h|h
  · have h3 : (t-a)/(b-a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 := height_sq (X := X) hw ht0.le hbt (h.trans hk)
    have h5 : √(3*squares X w k)/w ≤ √(3*σ)/w := by gcongr
    have h6 := mul_le_of_le_one_left hh h3
    linarith
  · have h3 : (t-a)/(b-a) ≤ t/b := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h4 := (abs_le.mp (sampleMass_sub_le_discrepancy (densLaw ramp) X (show t ≤ b by linarith))).2
    rw [← hf.law_ext,densLaw_Ico hf.dens ht0.le (by linarith) hb,
      ramp_prim ht0.le (by linarith) hb,hf.law_ext] at h4
    have h5 : sampleHeight X t b ≤ b+t+2*(η/t) := by
      rw [sampleHeight,div_le_iff₀ (by linarith)]
      have : 2*(η/t)*t ≤ 2*(η/t)*(b-t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : 2*(η/t)*t = 2*η := by field_simp
      nlinarith
    have hb0 : 0 < b := by linarith
    refine (mul_le_mul h3 h5 hh (by positivity)).trans ?_
    have h6 : t/b*(b+t+2*(η/t)) = t+t/b*t+t/b*2*(η/t) := by field_simp
    have h7 : t/b*2 ≤ 1 := by rw [div_mul_eq_mul_div,div_le_one hb0]; linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hηt
    have h9 : t/b*t ≤ t := mul_le_of_le_one_left ht0.le ((div_le_one hb0).mpr (by linarith))
    linarith

end OracleCount.NearZero
