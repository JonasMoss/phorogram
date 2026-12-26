module
public import Penalised.FastPrefix
public import Penalised.FastCross
import Mathlib.Tactic

/-! A single prefix envelope over all bins of a selected partition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter
open scoped Classical NNReal

variable {n : ℕ} {X : Fin n → ℝ} {a A d L w : ℝ} {f g : ℝ → ℝ} {D : Bins}

def priceL (a A : ℝ) := longPrice a A 14

theorem budget_envelope {P : ℝ}
    (h : PrefixBudget (densLaw f) X w (longPrice a A (6*L)) (d*P) ∧
      PrefixBudget (densLaw f) X (splitAt d L) (longPrice a A (14*log L)) (d*P))
    (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hn' : (n:ℝ) = d^3*L) (hD : Valid w D) :
    ∃ Y : ℝ × ℝ → ℝ, (∀ e ∈ D, 0 ≤ Y e) ∧ (∑ e ∈ D, Y e) ≤ 2*(d*P) ∧
      ∀ e ∈ D, ∀ t ∈ Icc e.1 e.2, |centered (densLaw f) X e.1 t| ≤
        d*√(A*priceL a A) + √(d^3*L*A*(e.2-e.1)*log L*(priceL a A+Y e)) := by
  let u := splitAt d L
  have sub : longs D u ⊆ D := Finset.filter_subset _ _
  obtain ⟨Z,hz,hZ,hshort⟩ := h.1 D
    (fun e he => ⟨(hD.1.proper _ he).1,(hD.1.proper _ he).2.2,hD.2 _ he⟩) hD.1.disjoint
  obtain ⟨W,hw,hW,hlong⟩ := h.2 (longs D u) (by
    intro e he
    have hp := hD.1.proper _ (sub he)
    exact ⟨hp.1,hp.2.2,le_of_not_ge (Finset.mem_filter.mp he).2⟩)
    (fun _ he _ hf hne => hD.1.disjoint (sub he) (sub hf) hne)
  let Y := fun e : ℝ × ℝ => Z e + if ¬ e.2-e.1 ≤ u then W e else 0
  have hy (e) (he : e ∈ D) : Z e ≤ Y e := by
    apply le_add_of_nonneg_right
    split
    · exact hw _ (Finset.mem_filter.mpr ⟨he,by assumption⟩)
    exact le_rfl
  refine ⟨Y,fun e he => (hz e he).trans (hy e he),?_,?_⟩
  · unfold Y
    rw [Finset.sum_add_distrib,← Finset.sum_filter,two_mul]
    exact add_le_add hZ hW
  intro e he t ht
  have hl' : 0 < L := by linarith
  have hg' : 0 < log L := by linarith
  have hp : 0 < priceL a A := by unfold priceL longPrice; positivity
  have hy' := (hz e he).trans (hy e he)
  obtain ⟨h₁,h₂,h₃⟩ := hD.1.proper e he
  have hw' := sub_pos.mpr h₂
  let m := d^3*L*A*(e.2-e.1)
  have hm : 0 ≤ m := by unfold m; positivity
  have hmean : mean (densLaw f) n (Ico e.1 e.2) ≤ m := by
    rw [mass_eq hf hn h₁ h₂.le h₃,hn']
    unfold m
    rw [mul_assoc (d^3*L)]
    exact mul_le_mul_of_nonneg_left (hs _ _ h₁ h₂.le h₃).2 (by positivity)
  have hsq : (centered (densLaw f) X e.1 t)^2 ≤
      d^2*(A*priceL a A) + m*log L*(priceL a A+Y e) := by
    by_cases hle : e.2-e.1 ≤ u
    · have hu : m*L ≤ d^2*A := by
        unfold u splitAt at hle
        rw [le_div_iff₀ (by positivity : 0 < d*L^6)] at hle
        have hpow : L^2 ≤ L^6 := pow_le_pow_right₀ hl (by decide)
        unfold m
        linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ d^2*A by positivity),
          mul_le_mul_of_nonneg_left hpow (show 0 ≤ d^3*A*(e.2-e.1) by positivity)]
      have hb := (hshort e he t ht).trans (mul_le_mul_of_nonneg_left hmean
        (add_nonneg (by unfold longPrice; positivity) (hz _ he)))
      have hp' : longPrice a A (6*L) ≤ priceL a A*L := by
        unfold priceL longPrice
        nlinarith only [show 0 ≤ (4*A/a+2)*L by positivity]
      linarith only [hb,mul_le_mul_of_nonneg_right hu hp.le,
        mul_le_mul_of_nonneg_left hp' hm,mul_le_mul_of_nonneg_left (hy e he) hm,
        mul_le_mul_of_nonneg_left hg (mul_nonneg hm hy'),
        show 0 ≤ m*log L*priceL a A by positivity]
    have hle' : e ∈ longs D u := Finset.mem_filter.mpr ⟨he,hle⟩
    have hb := (hlong e hle' t ht).trans (mul_le_mul_of_nonneg_left hmean
      (add_nonneg (by unfold longPrice; positivity) (hw _ hle')))
    have hwe : W e ≤ Y e := by
      simp only [Y,hle,not_false_eq_true,↓reduceIte]
      exact le_add_of_nonneg_left (hz e he)
    rw [show longPrice a A (14*log L) = priceL a A*log L by unfold priceL longPrice; ring] at hb
    linarith only [hb,mul_le_mul_of_nonneg_left hwe hm,
      mul_le_mul_of_nonneg_left hg (mul_nonneg hm hy'),
      show 0 ≤ d^2*(A*priceL a A) by positivity]
  rw [← sq_abs] at hsq
  change _ ≤ d*√(A*priceL a A) + √(m*log L*(priceL a A+Y e))
  apply le_of_sq_le_sq (hsq.trans _) (by positivity)
  rw [add_sq,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [show 0 ≤ 2*(d*√(A*priceL a A))*√(m*log L*(priceL a A+Y e)) by positivity]

theorem PrefixOK.envelope (h : PrefixOK f X a A w L d)
    (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hn' : (n:ℝ) = d^3*L) (hD : Valid w D) :
    ∃ Y : ℝ × ℝ → ℝ, (∀ e ∈ D, 0 ≤ Y e) ∧ (∑ e ∈ D, Y e) ≤ 2*d ∧
      ∀ e ∈ D, ∀ t ∈ Icc e.1 e.2, |centered (densLaw f) X e.1 t| ≤
        d*√(A*priceL a A) + √(d^3*L*A*(e.2-e.1)*log L*(priceL a A+Y e)) := by
  simpa using budget_envelope (P := 1) (by simpa [PrefixOK] using h) hf hn hs ha hA hd hl hg hn' hD

def crossRate (L : ℝ) := √(log L/L)

theorem young {p y z j k : ℝ} (hd : 0 < d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hA : 0 < A) (hp : 0 ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z) (hj : 0 ≤ j) (hk : j ≤ k) :
    2*(d*√(A*p)+√(d^3*L*A*z*log L*(p+y)))*(z*j) ≤
      crossRate L*L*(2*d*√(A*p)*k*z + d^3*j^2*z^3 + A*(p+y)) := by
  have hl' : 0 < L := by linarith
  have hg' : 0 < log L := by linarith
  have hq : 0 ≤ crossRate L*L := by unfold crossRate; positivity
  have he : (crossRate L*L)^2 = L*log L := by
    rw [mul_pow,crossRate,sq_sqrt (by positivity)]
    field_simp
  have hq' : 1 ≤ crossRate L*L := by nlinarith [one_le_mul_of_one_le_of_one_le hl hg]
  have h1 : 2*(d*√(A*p))*(z*j) ≤ crossRate L*L*(2*d*√(A*p)*k*z) := by
    have hkk := hj.trans hk
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*d*√(A*p)*z by positivity),
      mul_le_mul_of_nonneg_right hq' (show 0 ≤ 2*d*√(A*p)*k*z by positivity)]
  have h2 : 2*√(d^3*L*A*z*log L*(p+y))*(z*j) ≤
      crossRate L*L*(d^3*j^2*z^3 + A*(p+y)) := by
    apply le_of_sq_le_sq _ (mul_nonneg hq (by positivity))
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),mul_pow (crossRate L*L),he]
    linarith only [mul_nonneg (mul_pos hl' hg').le (sq_nonneg (d^3*j^2*z^3-A*(p+y)))]
  linarith only [h1,h2]

def roughness (D : Bins) (J : ℝ × ℝ → ℝ≥0) (d : ℝ) :=
  d^2 * ∑ e ∈ D, (J e:ℝ)^2*(e.2-e.1)^3

def crossCost (a A K d : ℝ) (D : Bins) (J : ℝ × ℝ → ℝ≥0) :=
  2*√(A*priceL a A)*K + roughness D J d + A*(priceL a A*D.card/d + 2)

theorem PrefixOK.cross (h : PrefixOK f X a A w L d)
    (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hn' : (n:ℝ) = d^3*L) (hD : Valid w D) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (γ : ℝ) {K : ℝ≥0} (hK : LipschitzOnWith K (Bias.psi γ ∘ f) (Icc (0:ℝ) 1))
    {J : ℝ × ℝ → ℝ≥0} (hj : ∀ e ∈ D, LipschitzOnWith (J e) (Bias.psi γ ∘ f) (Icc e.1 e.2))
    (hk : ∀ e ∈ D, J e ≤ K) :
    |Fast.cross γ f X d L D| ≤ crossRate L * crossCost a A K d D J := by
  obtain ⟨Y,hy,hY,hb⟩ := h.envelope hf hn hs ha hA hd hl hg hn' hD
  have hl' : 0 < L := by linarith
  have hg' : 0 < log L := by linarith
  have hp : 0 < priceL a A := by unfold priceL longPrice; positivity
  have hq : 0 ≤ crossRate L := by unfold crossRate; positivity
  refine (lip_cross hf (by omega) hX hD.1 γ hK hj hb hd hl').trans ?_
  rw [div_le_iff₀ (mul_pos hd hl')]
  have hpt (e) (he : e ∈ D) := young hd hl hg hA hp.le (hy _ he)
    (sub_nonneg.mpr (hD.1.proper _ he).2.1.le) (J e).coe_nonneg
    (show (J e:ℝ) ≤ K from hk e he)
  refine (Finset.sum_le_sum hpt).trans ?_
  have hlen : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := (1:ℝ)))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hlen,
    mul_assoc (d^3) _ (( _ - _)^3)]
  unfold crossCost roughness
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hY (show 0 ≤ crossRate L*A by positivity)]

end OracleCount.Penalised.Extreme.Fast
