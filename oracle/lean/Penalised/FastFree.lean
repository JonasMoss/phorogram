module
public import Penalised.FastHalf
import Mathlib.Tactic

/-! A centred error bound independent of the number of selected bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter
open scoped Classical

variable {f g : ℝ → ℝ} {a A γ d L K H w : ℝ} {Z : Finset ℝ}
  {n : ℕ} {X : Fin n → ℝ} {D : Bins}

def freeCost (a A K H : ℝ) (Z : Finset ℝ) (B : ℝ) :=
  4*√(A*priceL a A)*K + 4*globalFactor a A*(K+1)*Z.card +
    (1+2*globalFactor a A)*H*B + A*(priceL a A+2)

private theorem free_young {p y z j k : ℝ} (hd : 0 < d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hA : 0 < A) (hp : 0 ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z) (hj : 0 ≤ j) (hk : j ≤ k) :
    2*(d*√(A*p)+√(d^3*L*A*z*log L*(p+y)))*(z*j) ≤
      crossRate L*L*(4*d*√(A*p)*k*z + d^3*j^2*z^3 + A*(p*d*z+y)) := by
  have hl' := zero_lt_one.trans_le hl
  have hg' := zero_lt_one.trans_le hg
  have hq : 0 ≤ crossRate L*L := by unfold crossRate; positivity
  have he : (crossRate L*L)^2 = L*log L := by
    rw [mul_pow,crossRate,sq_sqrt (by positivity)]
    field_simp
  have hq' : 1 ≤ crossRate L*L := by nlinarith [one_le_mul_of_one_le_of_one_le hl hg]
  have hkk := hj.trans hk
  rcases le_total 1 (d*z) with h|h
  · refine (young hd hl hg hA hp hy hz hj hk).trans (mul_le_mul_of_nonneg_left ?_ hq)
    linarith only [show 0 ≤ d*√(A*p)*k*z by positivity,
      mul_le_mul_of_nonneg_left h (show 0 ≤ A*p by positivity)]
  let U := d^3*L*A*z*log L
  have hu : 0 ≤ U := by unfold U; positivity
  have hs : √(U*(p+y)) ≤ crossRate L*L*(d*√(A*p)) + √(U*y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),add_sq,mul_pow,he,mul_pow,sq_sqrt (by positivity),
      sq_sqrt (by positivity)]
    have hh : U*p ≤ L*log L*(d^2*(A*p)) := by
      unfold U
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ L*log L*d^2*A*p by positivity)]
    linarith only [hh,show 0 ≤ crossRate L*L*(d*√(A*p))*√(U*y) by positivity]
  have hy' := young hd hl hg hA (le_refl 0) hy hz hj hk
  simp only [mul_zero,sqrt_zero,zero_mul,zero_add] at hy'
  have hk' := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ crossRate L*L*d*√(A*p)*z by positivity)
  have hh := mul_le_mul_of_nonneg_right hq' (show 0 ≤ d*√(A*p)*z*j by positivity)
  unfold U at hs
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ z*j by positivity),hy',hk',hh,
    show 0 ≤ crossRate L*L*A*p*d*z by positivity]

theorem free_budget {P : ℝ} (hP : 1 ≤ P)
    (hp : PrefixBudget (densLaw f) X w (longPrice a A (6*L)) (d*P) ∧
      PrefixBudget (densLaw f) X (splitAt d L) (longPrice a A (14*log L)) (d*P))
    (hq : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
      |centered (densLaw f) X l r| ≤ √P * globalFactor a A * d * √d * (crossRate L*L))
    (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A)
    (hd : 1 ≤ d) (hl : 1 ≤ L) (hlog : 1 ≤ log L) (hn' : (n:ℝ) = d^3*L)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hD : Valid w D)
    (hg : 0 ≤ γ) (h : Geometry f γ K H Z) :
    |cross γ f X d L D| ≤ crossRate L *
      (freeCost a A K H Z (Bias.scaledBias f γ d D) +
        (4*globalFactor a A*(K+1)*Z.card + 2*A)*(P-1)) := by
  have hP' : 0 < P := by linarith
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have hlog' : 0 < log L := by linarith
  have hk := h.k
  have hh := h.h
  have ht : 0 ≤ crossRate L := by unfold crossRate; positivity
  have hprice : 0 < priceL a A := by unfold priceL longPrice; positivity
  let G := globalFactor a A
  have hG : 0 < G := by unfold G globalFactor; positivity
  let F := Bias.gap f (Bias.phi γ)
  let V := variationCost (Bias.psi γ ∘ f)
  let N := fun e => ((interiorCuts Z e).card:ℝ)
  obtain ⟨Y,hy,hY,hb⟩ := budget_envelope hp hf hn hs ha hA hd' hl hlog hn' hD
  let R := fun e : ℝ × ℝ => min
    (d*√(A*priceL a A) + √(d^3*L*A*(e.2-e.1)*log L*(priceL a A+Y e)))
    (√P*G*d*√d*(crossRate L*L))
  have hr (e) (he : e ∈ D) (t) (h' : t ∈ Icc e.1 e.2) :
      |centered (densLaw f) X e.1 t| ≤ R e :=
    le_min (hb _ he _ h') (hq _ _ (hD.1.proper _ he).1 h'.1 (h'.2.trans (hD.1.proper _ he).2.2))
  have pt (e) (he : e ∈ D) :
      2*R e*V e ≤ crossRate L*L*(4*d*√(A*priceL a A)*K*(e.2-e.1) +
        4*G*d*P*(K+1)*N e + (1+2*G)*d^3*H*F e + A*(priceL a A*d*(e.2-e.1)+Y e)) := by
    have he' : Bias.Inside e := hD.1.proper e he
    have hw := sub_pos.mpr he'.2.1
    have hv : 0 ≤ V e := intervalIntegral.integral_nonneg he'.2.1.le fun _ _ => abs_nonneg _
    have hf' : 0 ≤ F e := nonneg_gap h hf.cont hg _ he'
    have hy' := hy e he
    have hn0 : 0 ≤ N e := Nat.cast_nonneg _
    by_cases hz : interiorCuts Z e = ∅
    · obtain ⟨h1,h2⟩ := h.local_bound e he' hz
      let j := V e/(e.2-e.1)
      have hj : 0 ≤ j := div_nonneg hv hw.le
      have hj' : j ≤ K := (div_le_iff₀ hw).mpr h1
      have heq : (e.2-e.1)*j = V e := mul_div_cancel₀ _ hw.ne'
      have hle : j^2*(e.2-e.1)^3 ≤ H*F e := by
        change (V e)^2*(e.2-e.1) ≤ H*F e at h2
        rw [← heq] at h2
        linarith only [h2]
      have hu := free_young hd' hl hlog hA hprice.le hy' hw.le hj hj'
      rw [heq] at hu
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by norm_num : (0:ℝ) ≤ 2)) hv).trans (hu.trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ d^3 by positivity),
        show 0 ≤ 2*G*d^3*H*F e by positivity,show 0 ≤ 4*G*d*P*(K+1)*N e by positivity]
    have hne : 1 ≤ N e := by
      unfold N
      exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hz)
    have hu := h.junction_weighted (Real.one_le_sqrt.mpr hP) hf.cont hg hd e he'
    rw [sq_sqrt hP'.le] at hu
    change √P*√d*V e ≤ P*(K+1)*(N e+1)+d^2*H*F e at hu
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by norm_num : (0:ℝ) ≤ 2)) hv).trans ?_
    rw [show 2*(√P*G*d*√d*(crossRate L*L))*V e =
      crossRate L*L*(2*G*d*(√P*√d*V e)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*G*d by positivity),
      mul_le_mul_of_nonneg_left hne (show 0 ≤ 2*G*d*P*(K+1) by positivity),
      show 0 ≤ 4*d*√(A*priceL a A)*K*(e.2-e.1) by positivity,
      show 0 ≤ d^3*H*F e by positivity,show 0 ≤ A*(priceL a A*d*(e.2-e.1)+Y e) by positivity]
  refine (cross_bound hf (by omega) hX hD.1 γ h.ac hr hd' hl').trans ?_
  rw [div_le_iff₀ (mul_pos hd' hl')]
  refine (Finset.sum_le_sum pt).trans ?_
  have hlen : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := (1:ℝ)))
  have hz : (∑ e ∈ D, N e) ≤ Z.card := cuts_sum hD.1 Z
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,hlen]
  unfold freeCost Bias.scaledBias total
  unfold F G at *
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hY (show 0 ≤ crossRate L*A by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ crossRate L*4*globalFactor a A*d*P*(K+1) by positivity)]

theorem free_estimate (hp : PrefixOK f X a A w L d) (hq : GlobalPrefix f X a A L d)
    (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A)
    (hd : 1 ≤ d) (hl : 1 ≤ L) (hlog : 1 ≤ log L) (hn' : (n:ℝ) = d^3*L)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hD : Valid w D)
    (hg : 0 ≤ γ) (h : Geometry f γ K H Z) :
    |cross γ f X d L D| ≤ crossRate L *
      freeCost a A K H Z (Bias.scaledBias f γ d D) := by
  simpa using free_budget (P := 1) le_rfl (by simpa [PrefixOK] using hp)
    (by simpa [GlobalPrefix] using hq) hf hn hs ha hA hd hl hlog hn' hX hD hg h

end OracleCount.Penalised.Extreme.Fast
