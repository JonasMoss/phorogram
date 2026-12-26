module

public import RegularSecond.Aggregate.Remainder

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ}

theorem mean_remainder (hf : UnitH1 f f') {h : ℝ → ℝ} (hh : Feature h) :
    Remainder f (fun d => (emp d h - pop f h)^2) := by
  have : IsProbabilityMeasure (obs f) := hf.isProbability
  obtain ⟨B, hb⟩ := hh.bdd
  have hm : MemLp h 2 (obs f) := MemLp.of_bound hh.cont.aestronglyMeasurable B
    (.of_forall fun x => by simpa using hb x)
  let V := ∫ t, h t ^ 2 ∂obs f
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨fun _ => sq_nonneg _, V, hv, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h1, h2⟩ := devMean_sq_le hn hm
  refine ⟨h1, h2.trans ?_⟩
  rw [div_eq_mul_inv, ← rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by norm_num)) hv


/-- Uniform second moment of the within-bin residual of a fixed feature. -/
theorem residual_moment (hf : UnitH1 f f') (hh : Feature h) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
      ∀ m ∈ menu n, (emp ⟨n,X⟩ (dev m h))^2 ≤ Y ⟨n,X⟩ := by
  obtain ⟨L, hl, lip⟩ := hh.lip
  have hu (i) : Measurable (clipped h i) :=
    (measurable_const.mul (dev_meas hh.cont.measurable _)).indicator measurableSet_Ioc
  have hb (i : ℕ) (x) : |clipped h i x| ≤ L := by
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · rw [clipped, indicator_of_mem hx, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
      by_cases hi : i = 0
      · simpa [hi] using hl
      have hi' : 0 < i := Nat.pos_of_ne_zero hi
      rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < i)]
      exact dev_lip hi' (cont_memLp hh.cont) hl (fun x _ y _ => lip x y) hx
    · simpa [clipped, hx] using hl
  have hc : ∀ᶠ n : ℕ in atTop, ((Noise.menuF n).card : ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    filter_upwards [menu_ord, eventually_ge_atTop 1] with n ho hn
    have hsub : Noise.menuF n ⊆ Finset.Icc 1 ⌊(n:ℝ)^(1/2:ℝ)⌋₊ := fun m hm => by
      obtain ⟨⟨a, _⟩, b⟩ := Noise.mem_menuF.mp hm
      have := ((ho m b).2.1.mono (by exact_mod_cast hn) (by norm_num : (1/3+1/100:ℝ) ≤ 1/2)).2
      rw [one_mul] at this
      exact Finset.mem_Icc.mpr ⟨a, Nat.le_floor this⟩
    refine le_trans ?_ (Nat.floor_le (by positivity))
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this

  have : IsProbabilityMeasure (obs f) := hf.isProbability
  let V := fun (d : Draw) m => (emp d (clipped h m) - pop f (clipped h m))^2
  let S := fun d : Draw => ∑ m ∈ Noise.menuF d.n, V d m
  let B := slopeEnergy f' + L^2
  have ha := hf.nonuniform
  have hb0 : 0 ≤ B := add_nonneg ha.le (sq_nonneg _)
  let Y := fun d : Draw => 2*(N d)^(-(1/2):ℝ)*S d + 2*B^2*(N d)^(-1:ℝ)
  refine ⟨Y, ⟨fun d => ?_, 2*L^2 + 2*B^2, by positivity, ?_⟩, ?_⟩
  · have hs : 0 ≤ S d := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold Y N
    positivity
  · filter_upwards [hc, eventually_ge_atTop 1] with n hcard hn
    have := hf.isProbability_sample n
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h1 (m) : Integrable (fun X => V ⟨n,X⟩ m) (sampleLaw f n) ∧
        ∫ X, V ⟨n,X⟩ m ∂sampleLaw f n ≤ L^2 / n := by
      have hm : MemLp (clipped h m) 2 (obs f) :=
        MemLp.of_bound (hu m).aestronglyMeasurable L (.of_forall fun x => by simpa using hb m x)
      obtain ⟨hi,hj⟩ := devMean_sq_le hn hm
      refine ⟨hi, hj.trans (div_le_div_of_nonneg_right ?_ hn0.le)⟩
      refine (integral_mono hm.integrable_sq (integrable_const (L^2)) (fun x => ?_)).trans_eq
        (by simp)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb m x) 2
    have is : Integrable (fun X => S ⟨n,X⟩) (sampleLaw f n) :=
      integrable_finsetSum (Noise.menuF n) fun i _ => (h1 i).1
    have hs : ∫ X, S ⟨n,X⟩ ∂sampleLaw f n ≤ (n:ℝ)^(1/2:ℝ)*(L^2/n) := by
      unfold S
      erw [integral_finsetSum (Noise.menuF n) (fun i _ => (h1 i).1)]
      refine (Finset.sum_le_sum (s := Noise.menuF n) (fun i _ => (h1 i).2)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    have hi := is.const_mul (2*(n:ℝ)^(-(1/2):ℝ))
    refine ⟨hi.add (integrable_const (2*B^2*(n:ℝ)^(-1:ℝ))), ?_⟩
    unfold Y N
    erw [integral_add hi (integrable_const (2*B^2*(n:ℝ)^(-1:ℝ))), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ 2*(n:ℝ)^(-(1/2):ℝ))) _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
        (by norm_num : (-1:ℝ) ≤ -(5/6))) (by positivity))
    rw [rpow_neg hn0.le, rpow_neg_one]
    have : 0 < (n:ℝ)^(1/2:ℝ) := by positivity
    apply le_of_eq
    field_simp
  · filter_upwards [menu_ord, Noise.menu_facts, eventually_ge_atTop 1]
      with n ho hmf hn X hx m hm
    let d := Draw.mk n X
    have hn1 : 1 ≤ N d := by unfold N d; exact_mod_cast hn
    have h0 := (ho m hm).1
    have hm0 : (0:ℝ) < m := by exact_mod_cast h0
    have ep : emp d (clipped h m) = m * emp d (dev m h) := by
      unfold emp
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => indicator_of_mem (hx i) _
    have pp : pop f (clipped h m) = m * pop f (dev m h) := by
      rw [pop, obs_int hf, pop, obs_int hf, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [unit_ae] with x hx'
      rw [clipped, indicator_of_mem hx']; ring
    have hs : V d m ≤ S d := Finset.single_le_sum (f := V d) (fun i _ => sq_nonneg _)
      (Noise.mem_menuF.mpr ⟨hmf.2 m hm, hm⟩)
    have hq : (m:ℝ)⁻¹ ^ 2 ≤ N d ^ (-(1/2):ℝ) := by
      simpa only [one_mul, one_pow] using (((ho m hm).2.2.pow
        (by linarith : 0 < N d) 2).mono hn1 (by norm_num :
          -(1/3-1/100:ℝ)*2 ≤ -(1/2))).2
    have hu : (emp d (dev m h) - pop f (dev m h))^2 ≤ N d ^ (-(1/2):ℝ) * S d := by
      refine le_trans ?_ (mul_le_mul hq hs (sq_nonneg _) (by have hn0 : 0 ≤ N d := zero_le_one.trans hn1; exact Real.rpow_nonneg hn0 _))
      unfold V
      rw [ep, pp, ← mul_sub, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hm0.ne']
      simp
    have hv := pow_le_pow_left₀ (abs_nonneg _) ((bias_dev hf hh hl lip h0).trans
      (mul_le_mul_of_nonneg_left hq hb0)) 2
    rw [sq_abs, mul_pow, ← rpow_mul_natCast (by linarith : 0 ≤ N d),
      show -(1/2:ℝ)*(↑(2:ℕ)) = -1 by norm_num] at hv
    change _ ≤ Y d
    unfold Y
    change (emp d (dev m h))^2 ≤ _
    linarith only [hu,hv,sq_nonneg (emp d (dev m h) - 2 * pop f (dev m h))]

end OracleCount.RegularSecond.Aggregate
