module

public import CountClt.WindowClt
import Mathlib.Tactic

/-!
# The sum over some of the regions, and the data outside of them

`OracleCount.CLT.Windows` is about regions that fill the line. Here `s` is a set of these regions,
with a positive share of their number, and `Y a = 0` for the others. The joint characteristic
function of the sum and the number of data in the regions of `s` is close to a normal one in `L¹`
(`part_limit`). So for a fixed size of the sample the sum is nearly normal and nearly independent
of all data outside (`outside_limit`). The covariance with the size of the sample need not
converge to zero: it is enough that it is small.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c c' : ℝ} {n K : ℕ} {A : Fin K → Set ℝ}
  {Y : Fin K → Batch → ℝ} {s : Finset (Fin K)} {t u q : ℝ}

theorem card_le (s : Finset (Fin K)) : (s.card:ℝ) ≤ K := by
  have h := s.card_le_univ
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- Statistics of the data in disjoint sets are independent. -/
theorem fun_indep {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {U V : Set ℝ}
    (hd : Disjoint U V) {X : Batch → E} {Z : Batch → F} (hX : Measurable[countField U] X)
    (hZ : Measurable[countField V] Z) : IndepFun X Z (poissonSample μ n) :=
  (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (field_indep μ n hd) hZ.comap_le) hX.comap_le)

/-- The joint characteristic function of the sum over the regions of `s` and their size. -/
def part (μ : Measure ℝ) (n : ℕ) (A : Fin K → Set ℝ) (Y : Fin K → Batch → ℝ) (s : Finset (Fin K))
    (t u : ℝ) : ℂ :=
  ∏ a ∈ s, ∫ w, Complex.exp (Complex.I * piece μ n A Y t u a w) ∂poissonSample μ n

/-- The normal characteristic function. -/
def gau (V C q t u : ℝ) : ℂ := Complex.exp (-(t^2*V + 2*t*u*C + q*u^2)/2 : ℝ)

/-- The probability of the regions of `s`. -/
def mass (μ : Measure ℝ) (A : Fin K → Set ℝ) (s : Finset (Fin K)) : ℝ := ∑ a ∈ s, μ.real (A a)

section one
variable (h : Windows μ M c n A Y) (hY : ∀ a ∉ s, Y a = fun _ => 0)
include h hY

theorem part_sq (hc : 0 < c) (hn : 0 < n) (t u : ℝ) :
    ∑ a ∈ s, ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n =
      t^2*varP μ n Y + 2*t*u*covP μ n Y + mass μ A s*u^2 := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := h.sum_sq hc hn t u
  rw [← Finset.sum_add_sum_compl s] at h1
  have h2 : ∑ a ∈ sᶜ, ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n =
      ∑ a ∈ sᶜ, u^2*μ.real (A a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [piece, hY a (Finset.mem_compl.mp ha), mul_zero, zero_add, mul_pow, div_pow,
      Real.sq_sqrt hn'.le]
    rw [integral_const_mul, (cen_moments (h.meas a)).2.2.1]
    field_simp
  have h3 := h.sum_mass
  rw [← Finset.sum_add_sum_compl s] at h3
  rw [h2, ← Finset.mul_sum, quad] at h1
  have e : ∑ a ∈ sᶜ, μ.real (A a) = 1 - mass μ A s := by rw [mass]; linarith
  rw [e] at h1
  linarith

theorem part_point (hc : 0 < c) (hn : 0 < n) (t u : ℝ) :
    ‖part μ n A Y s t u - gau (varP μ n Y) (covP μ n Y) (mass μ A s) t u‖ ≤
      5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c*(1/√((n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨hT, -, -, -, hsq, hs1⟩ := units hn
  have hK : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := h.high
  set T := (n:ℝ)^(1/3:ℝ)
  set B := 8*(t^4*M+u^4*(3/c^4+1/c^2))
  have h1 (a) := char_normal (h.piece_meas t u a).aestronglyMeasurable
    (h.piece_four hc hn t u a).1 (h.piece_four hc hn t u a).2.2 (show 0 < 1/√T by positivity)
    ((div_le_one (by positivity)).mpr hs1) (B := B)
    (by have := (h.four_unit hc hn a).1; positivity) (h.piece_four hc hn t u a).2.1
  have e : gau (varP μ n Y) (covP μ n Y) (mass μ A s) t u =
      ∏ a ∈ s, Complex.exp (-(∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n)/2 : ℝ) := by
    rw [gau, ← Complex.exp_sum, ← Complex.ofReal_sum, ← part_sq h hY hc hn, ← Finset.sum_div,
      Finset.sum_neg_distrib]
  rw [part, e]
  refine (prod_sub_le _ (fun a _ => norm_phase) fun a _ => ?_).trans
    ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n :=
      integral_nonneg fun w => sq_nonneg _
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hs : (s.card:ℝ) ≤ T/c := (card_le s).trans hK
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans (le_of_eq ?_)
    have e2 : (1/√T)^3 = 1/T*(1/√T) := by
      have : (1/√T)^2 = 1/T := by rw [div_pow, hsq, one_pow]
      rw [pow_succ, this]
    rw [e2]; field_simp

omit hY in
/-- **Domination**, as in `Windows.domination`. -/
theorem part_dom (hc : 0 < c) (hn : 0 < n) (hc' : 0 < c') (hs : c'*(n:ℝ)^(1/3:ℝ) ≤ s.card)
    (hu : |u| ≤ Real.pi*√n) : ‖part μ n A Y s t u‖ ≤
    Real.exp ((4*(1+M+1/c^2)^2/min 1 (2/Real.pi^2*c^2) + 3*(1+M+1/c^2))*t^2/c) *
      (10*(1+6/(c'*min 1 (2/Real.pi^2*c^2)/4)^3)) * (1+u^2)⁻¹ := by
  obtain ⟨hT, h3, -, hsn, hsq, hs1⟩ := units hn
  have hK2 : (s.card:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := (card_le s).trans h.high
  have hun (a) := h.four_unit hc hn a
  have hra (a) := h.rates hc hn a
  simp only at hun hra
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  have hsT : 0 < √T := by linarith
  set κ := min 1 (2/Real.pi^2*c^2) with hκd
  have hκ : 0 < κ := lt_min one_pos (by have := Real.pi_pos; positivity)
  set B := 1+M+1/c^2
  set ε := 1/√T with hεd
  have hε : 0 < ε := by positivity
  have hε2 : ε^2 = 1/T := by rw [hεd, div_pow, hsq, one_pow]
  set m := min 1 (|u| * ε)
  set C := (4*B^2/κ + 3*B)*t^2 with hCd
  have hB (a : Fin K) : 0 ≤ B := by have := (hun a).1; positivity
  have h1 (a) : ‖∫ w, Complex.exp (Complex.I * piece μ n A Y t u a w) ∂poissonSample μ n‖ ≤
      Real.exp (-(κ/4*m^2) + C*ε^2) := by
    obtain ⟨hM, i1, m1, i2, m2, m3⟩ := hun a
    have hYm : Measurable fun w => Y a w/T := (h.Y_meas a).div_const _
    have hUm : Measurable fun w => cen μ n (A a) w/T := (cen_meas (h.meas a)).div_const _
    obtain ⟨-, j2, -, k1, k2, -⟩ := low_moments hYm.aestronglyMeasurable i1 one_pos (B := M)
      (by simpa using m1)
    obtain ⟨-, l2, -⟩ := low_moments hUm.aestronglyMeasurable i2 one_pos (B := 3/c^4+1/c^2)
      (by simpa using m2)
    have hc2 : 0 ≤ 1/c^2 := by positivity
    have h2 := char_modulus (t := t) (u := u) hYm.aestronglyMeasurable hUm.aestronglyMeasurable
      j2 l2 (by rw [integral_div, h.mean, zero_div]) (B := B) (κ := κ) (ε := ε)
      (by rw [one_mul] at k1; linarith) (by rw [one_pow, one_mul] at k2; linarith)
      (by have : 0 ≤ M := hM
          linarith) hκ (min_le_left _ _) hε ?_
    · refine le_trans (le_of_eq ?_) h2
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [piece]
      congr 3
      rw [hsn, hεd]; field_simp
    · have hv : |u/√n| ≤ Real.pi := by
        rw [abs_div, abs_of_pos (show 0 < √(n:ℝ) by rw [hsn]; positivity),
          div_le_iff₀ (by rw [hsn]; positivity)]
        exact hu
      have h4 := cen_phase (μ := μ) (n := n) (h.meas a) hv
      have e (w : Batch) : u*ε*(cen μ n (A a) w/T) = u/√n*cen μ n (A a) w := by
        rw [hsn, hεd]; field_simp
      simp only [e]
      refine h4.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have h5 := mul_le_mul_of_nonneg_right (hra a).1
        (show 0 ≤ 2/Real.pi^2*(u/√n)^2 by positivity)
      refine le_trans ?_ h5
      have e5 : c^2*T^2*(2/Real.pi^2*(u/√n)^2) = 2/Real.pi^2*c^2*(|u| * ε)^2 := by
        rw [mul_pow |u|, sq_abs, hε2, hsn, div_pow, mul_pow T, hsq]; field_simp
      rw [e5]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [part, norm_prod]
  refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => h1 a).trans ?_
  rw [Finset.prod_const, ← Real.exp_natCast_mul]
  have hKp : 0 < s.card := by
    have : (0:ℝ) < s.card := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast this
  have hC0 : 0 ≤ C := by have := hB (Finset.card_pos.mp hKp).choose; positivity
  have h6 : (s.card:ℝ)*(-(κ/4*m^2) + C*ε^2) ≤ C/c + -(c'*κ/4*m^2/ε^2) := by
    have a1 := mul_le_mul_of_nonneg_right hs (show 0 ≤ κ/4*m^2 by positivity)
    have a2 := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ C*ε^2 by positivity)
    have e1 : T/c*(C*ε^2) = C/c := by rw [hε2]; field_simp
    have e2 : c'*κ/4*m^2/ε^2 = c'*T*(κ/4*m^2) := by rw [hε2]; field_simp
    rw [e2]; linarith
  have h7 : |u| * ε^3 ≤ Real.pi := by
    have e1 : ε^3 = 1/√n := by rw [pow_succ, hε2, hsn, hεd]; field_simp
    rw [e1, mul_one_div, div_le_iff₀ (by rw [hsn]; positivity)]; exact hu
  refine (Real.exp_le_exp.mpr h6).trans ?_
  rw [Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail_weight (by positivity) hε h7) (Real.exp_pos _).le

/-- The mean of a function of the sum, times a statistic of the data outside. -/
theorem part_mean {Φ : Batch → ℂ} (hΦ : Measurable[countField (⋃ a ∈ s, A a)ᶜ] Φ)
    (hΦ1 : ∀ w, ‖Φ w‖ ≤ 1) (z : ℂ) (t u : ℝ) :
    ‖∫ w, ((Complex.exp (Complex.I * (t*(total Y w/√n) : ℝ)) - z) * Φ w) *
      Complex.exp (Complex.I * (u*((w.1 - n)/√n) : ℝ)) ∂poissonSample μ n‖ ≤
      ‖part μ n A Y s t u - z*part μ n A Y s 0 u‖ := by
  classical
  set P := poissonSample μ n
  set U := ⋃ a ∈ s, A a
  -- the part of the regions of s
  let F (t : ℝ) (w : Batch) : ℂ := Complex.exp (Complex.I * (∑ a ∈ s, piece μ n A Y t u a w : ℝ))
  let G (w : Batch) : ℂ := Φ w * Complex.exp (Complex.I * (∑ a ∈ sᶜ, piece μ n A Y 0 u a w : ℝ))
  have hF (t) : Measurable[countField U] (F t) := by
    have h1 (a) (ha : a ∈ s) : Measurable[countField U] (piece μ n A Y t u a) :=
      (h.piece_field t u a).mono (countField_mono (subset_biUnion_of_mem (u := A) ha)) le_rfl
    let _ : MeasurableSpace Batch := countField U
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ h1)).const_mul _)
  have hG : Measurable[countField Uᶜ] G := by
    have h1 (a) (ha : a ∈ sᶜ) : Measurable[countField Uᶜ] (piece μ n A Y 0 u a) := by
      refine (h.piece_field 0 u a).mono (countField_mono (subset_compl_iff_disjoint_left.mpr
        (disjoint_iUnion₂_left.mpr fun b hb => h.disj fun e => ?_))) le_rfl
      exact Finset.mem_compl.mp ha (e ▸ hb)
    let _ : MeasurableSpace Batch := countField Uᶜ
    exact hΦ.mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ h1)).const_mul _))
  have hFm (t) : Measurable (F t) := (hF t).mono (countField_le _) le_rfl
  have hGm : Measurable G := hG.mono (countField_le _) le_rfl
  have hF1 (t w) : ‖F t w‖ ≤ 1 := by simp only [F]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hG1 (w) : ‖G w‖ ≤ 1 := by
    simp only [G]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hΦ1 w
  have hi (t) : ∫ w, F t w * G w ∂P = part μ n A Y s t u * ∫ w, G w ∂P := by
    have h1 := (fun_indep (μ := μ) (n := n) (disjoint_compl_right (a := U)) (hF t) hG).integral_fun_mul_eq_mul_integral (hFm t).aestronglyMeasurable
        hGm.aestronglyMeasurable
    rw [h1]
    congr 1
    have h2 := ((h.indep_of (h.piece_field t u)).precomp
      (Subtype.val_injective (p := fun a => a ∈ s))).comp
      (fun _ (x : ℝ) => Complex.exp (Complex.I * x)) (fun _ => by fun_prop)
    have h3 := h2.integral_fun_prod_eq_prod_integral fun a => by
      have := h.piece_meas t u a.1
      exact Measurable.aestronglyMeasurable (by fun_prop)
    simp only [Function.comp_apply] at h3
    rw [part, ← Finset.prod_coe_sort]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h3
    simp only [F]
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
      Finset.sum_coe_sort s fun a => piece μ n A Y t u a w]
  have i1 (t) : Integrable (fun w => F t w * G w) P :=
    Integrable.of_bound ((hFm t).mul hGm).aestronglyMeasurable 1 (ae_of_all _ fun w => by
      rw [norm_mul]; exact (mul_le_mul (hF1 t w) (hG1 w) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
  have e : ∫ w, ((Complex.exp (Complex.I * (t*(total Y w/√n) : ℝ)) - z) * Φ w) *
      Complex.exp (Complex.I * (u*((w.1 - n)/√n) : ℝ)) ∂P =
      (part μ n A Y s t u - z*part μ n A Y s 0 u) * ∫ w, G w ∂P := by
    rw [sub_mul, mul_assoc, ← hi, ← hi, ← integral_const_mul, ← integral_sub (i1 t)
      ((i1 0).const_mul z)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have e1 (t) : ∑ a ∈ s, piece μ n A Y t u a w + ∑ a ∈ sᶜ, piece μ n A Y 0 u a w =
        t*(total Y w/√n) + u*((w.1 - n)/√n) := by
      rw [← h.sum_piece, ← Finset.sum_add_sum_compl s]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [piece, hY a (Finset.mem_compl.mp ha), mul_zero]
    have e2 (t) : F t w * G w = Φ w * (Complex.exp (Complex.I * (t*(total Y w/√n) : ℝ)) *
        Complex.exp (Complex.I * (u*((w.1 - n)/√n) : ℝ))) := by
      simp only [F, G]
      rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add,
        ← Complex.ofReal_add, ← Complex.ofReal_add, e1]
    simp only [e2]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    ring
  rw [e, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ hG1)).trans (by simp)

end one

end TameBins.Normal
