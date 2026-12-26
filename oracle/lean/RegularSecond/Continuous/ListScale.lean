module

public import RegularSecond.Continuous.FarCost
public import RegularSecond.LineFormula.NearXi
public import RegularSecond.Select.Menu

/-! # Scaling the list noise bound with the far-piece cost -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineFormula Far

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {F h a s u t V B : ℝ}

variable {θ η κ D δ r L : ℝ}

theorem list_cost (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℤ, Disjoint I (mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊) →
      (log n) * (∑ i ∈ I, peak f i * pm f i) * factor θ (log n)^2 ≤ 2*δ ∧
      (∑ i ∈ I, pm f i) ≤ δ := by
  have hw := LineH1.weak hΩ hf
  have hs := summable_toll hf (by rcases hθ with rfl|rfl <;> norm_num) hm
  obtain ⟨N,hN⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  let M := N ∪ Finset.Icc (-2) (0:ℤ)
  filter_upwards [(tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/300)).eventually_ge_atTop
    ((∑ i ∈ M, (i.natAbs + 1) : ℕ):ℝ),eventually_log_ge 1,eventually_ge_atTop 1]
    with n hmn hL hn I hi
  set R := ⌈(n:ℝ)^(1/300:ℝ)⌉₊
  have hR : (∑ i ∈ M, (i.natAbs + 1) : ℕ) ≤ R := by
    exact_mod_cast hmn.trans (Nat.le_ceil _)
  have hM : M ⊆ mid R := by
    intro i hi
    have h1 := Finset.single_le_sum (f := fun i : ℤ => i.natAbs + 1) (fun _ _ => Nat.zero_le _) hi
    rw [mid, Finset.mem_Ico]
    constructor <;> omega
  have hIM := hi.mono_right hM
  have ht : (∑ i ∈ I, toll f v θ i) ≤ δ :=
    (le_norm_self _).trans (hN _ (hIM.mono_right Finset.subset_union_left)).le
  refine ⟨?_,(Finset.sum_le_sum fun i _ => pm_le_toll hw v θ i).trans ht⟩
  rw [Finset.mul_sum,Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hI => ?_
  have h0 := toll_nonneg hw v θ i
  have h1 : toll f v θ i ≤ 1 :=
    (Finset.single_le_sum (fun i _ => toll_nonneg hw v θ i) hI).trans (ht.trans hδ1)
  have ho : i ∉ mid R := Finset.disjoint_left.mp hi hI
  have hlg : log n ≤ 300 * lg i := by
    simp only [mid, Finset.mem_Ico] at ho
    have hri : (R:ℝ) ≤ |(i:ℝ)| := by
      exact_mod_cast (show (R:ℤ) ≤ |i| by rw [le_abs]; omega)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_le_log (by positivity : 0 < (n:ℝ)^(1/300:ℝ))
      ((Nat.le_ceil _).trans (hri.trans (by linarith : |(i:ℝ)| ≤ |(i:ℝ)|+2)))
    rw [log_rpow hn'] at h
    unfold lg; linarith
  have hb := main_bound hΩ hf hθ hL le_rfl hlg
    (fun h => Finset.disjoint_left.mp hIM hI (Finset.mem_union_right _ h))
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (hb.trans ?_)
  rw [mul_pow]
  have h3 : toll f v θ i ^ 5 ≤ toll f v θ i ^ 3 :=
    pow_le_pow_of_le_one h0 h1 (by norm_num)
  norm_num
  gcongr


theorem list_variance {P Q : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hη : 0 < η)
    (hL : 1 ≤ L) (hr : 0 < r) (hr2 : r^2 ≤ L) (hδ : 0 < δ)
    (hu : 0 < u) (hn : (n:ℝ) = u^6) (hh : κ/u^2 ≤ h)
    (hsmall : 56*D*δ ≤ κ*η^2) (hl : L^2 ≤ κ*u^4)
    (hP : L * P * r^2 ≤ 2*δ) (hQ : Q ≤ δ) :
    4*(D*L)*(6*n^2*h*P + 2*n*Q) ≤ n^4*h^2*(η*(u⁻¹^5/r))^2 := by
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h1 : κ ≤ h*u^2 := (div_le_iff₀ (by positivity)).mp hh
  have h2 : L*r^2 ≤ n*h := by
    calc _ ≤ L*L := by gcongr
      _ ≤ κ*u^4 := by rw [← sq]; exact hl
      _ ≤ (h*u^2)*u^4 := by gcongr
      _ = _ := by rw [hn]; ring
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  calc _ = 24*D*n^2*h*(L*P*r^2) + 8*D*n*(L*r^2)*Q := by ring
    _ ≤ 24*D*n^2*h*(2*δ) + 8*D*n*(L*r^2)*δ := by gcongr
    _ ≤ 24*D*n^2*h*(2*δ) + 8*D*n*(n*h)*δ := by gcongr
    _ = n^2*h*(56*D*δ) := by ring
    _ ≤ n^2*h*(κ*η^2) := by gcongr
    _ ≤ n^2*h*((h*u^2)*η^2) := by gcongr
    _ = _ := by rw [hn]; field_simp


theorem list_orders (hD : 0 < D) (hκ : 0 < κ) (hη : 0 < η)
    (hF : 1 ≤ F) :
    ∀ᶠ n : ℕ in atTop, let u := (n:ℝ)^(1/6:ℝ);
      let L := log (n:ℝ);
      0 < n ∧ 1 ≤ L ∧ 1 ≤ D*L ∧ 0 < u ∧ (n:ℝ) = u^6 ∧
      (n:ℝ)^(1/3:ℝ) = u^2 ∧ (n:ℝ)^(-(5/6):ℝ) = u⁻¹^5 ∧
      L^2 ≤ κ*u^4 ∧ ∀ h r : ℝ, κ/u^2 ≤ h → 0 < r → r^2 ≤ L →
      1 ≤ n*h*F ∧ 32*(D*L)^3*F ≤ n*(η*(u⁻¹^5/r)) := by
  have hf : 0 < F := by linarith
  filter_upwards [eventually_ge_atTop 1, eventually_log_ge (max 1 (1/D)),
    eventually_log_le 2 (by norm_num : (0:ℝ) < 2/3) hκ,
    eventually_log_le 4 (by norm_num : (0:ℝ) < 1/6) (show 0 < η/(32*D^3*F) by positivity)]
    with n hn hL h2 h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set u := (n:ℝ)^(1/6:ℝ)
  have hu : 0 < u := by positivity
  have hnu : (n:ℝ) = u^6 := by
    unfold u; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num
  rw [rpow_two,show (n:ℝ)^(2/3:ℝ) = u^4 by
    unfold u; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num] at h2
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,rpow_natCast] at h4
  have h1 := (le_max_left _ _).trans hL
  have h3 : 1 ≤ D * log n := by
    rw [mul_comm,← div_le_iff₀ hD]; exact (le_max_right _ _).trans hL
  refine ⟨hn,h1,h3,hu,hnu,?_,?_,h2,fun h r hh hr hr2 => ?_⟩
  · unfold u; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num
  · unfold u; rw [rpow_neg hn'.le,inv_pow,← rpow_natCast,← rpow_mul hn'.le]; norm_num
  · have hh' := (div_le_iff₀ (by positivity : 0 < u^2)).mp hh
    constructor
    · have hnh : 1 ≤ n*h := by
        calc _ ≤ (log n)^2 := one_le_pow₀ h1
          _ ≤ κ*u^4 := h2
          _ ≤ h*u^2*u^4 := by gcongr
          _ = _ := by rw [hnu]; ring
      exact one_le_mul_of_one_le_of_one_le hnh hF
    · have hrL : r ≤ log n := by nlinarith
      calc _ ≤ 32*(D*log n)^3*F*(log n/r) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hr).mpr hrL)
        _ = (32*D^3*F) * (log n)^4/r := by ring
        _ ≤ (32*D^3*F) * (η/(32*D^3*F)*u)/r := by gcongr
        _ = _ := by rw [hnu]; field_simp

end OracleCount.RegularSecond.Continuous
