module
public import Penalised.FastShapeResidual
public import Penalised.FastShapePacking
public import Penalised.FastShapePatch
import Mathlib.Tactic

/-! Bounds valid even for atypical tiles. Only the global height envelope
is used, so no individual bin needs its squared score capped. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeTile
open ShapeReplace Real Set Filter Topology MeasureTheory ShapeResidual ScanPower ScanSampleRate

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {D : Bins}
  {b U l r v α z h w M L K p q J : ℝ}

theorem relative_height (hb : 0 < b)
    (hg : ShapeHeight.Heights f X w b U K)
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (hv : b/2 ≤ v) (hm : |avg f l r-v| ≤ M*h) :
    |sampleHeight X l r / v-1| ≤ relative n w K b M h := by
  have hv' := (half_pos hb).trans_le hv
  have h₁ := (abs_sub_le (sampleHeight X l r) (avg f l r) v).trans
    (add_le_add (hg l r hl hr he).2.1 hm)
  rw [div_sub_one hv'.ne',abs_div,abs_of_pos hv']
  exact div_le_div₀ ((abs_nonneg _).trans h₁) h₁ (half_pos hb) hv

theorem uncapped (hrd : ShapeResidual.Ready n w K α b M h L)
    (ha : 0 ≤ α) (hv : 0 < v) (he : l < r) (hz : z ∈ Icc 0 (2*L))
    (ht : |sampleHeight X l r / v-1| ≤ relative n w K b M h) :
    ShapeMerge.cost α z v X l r ≤ 101/100*increment v X l r ^ 2 + 1 := by
  have hh := (abs_nonneg _).trans ht
  have hd := (abs_le.mp (cell (by have := hrd.size; omega) ha hv he hrd.radius ht z)).2
  rw [abs_of_nonneg hz.1] at hd
  have hc := mul_nonneg (mod_nonneg (α-1)) hh
  have hL := hrd.level
  have hv₁ := mul_nonneg hc (show 0 ≤ L by linarith)
  have hv₂ := mul_nonneg (mul_nonneg (mod_nonneg α) hh) (show 0 ≤ L by linarith)
  have hf : modulus (α-1)*relative n w K b M h ≤ 1/100 := by
    linarith only [hrd.error,hv₂,mul_le_mul_of_nonneg_left hL hc]
  unfold ShapeMerge.cost
  linarith only [hd,hrd.error,hv₁,mul_le_mul_of_nonneg_right hz.2 (mul_nonneg (mod_nonneg α) hh),
    mul_le_mul_of_nonneg_right hf (sq_nonneg (increment v X l r))]

theorem noise (hrd : ShapeResidual.Ready n w K α b M h L) (hf : Dens f g) (hs : Slopes f b U)
    (hb : 0 < b) (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (hv : b/2 ≤ v) (hm : |avg f l r-v| ≤ M*h) (X : Fin n → ℝ) :
    increment v X l r ^ 2 ≤
      11/10*score (densLaw f) (Ico l r) X ^ 2 + 21*drift b M*n*h^2*(r-l) := by
  have hv' := (half_pos hb).trans_le hv
  have hw := sub_pos.mpr he
  have h₀ : avg f l r ≤ 101/100*v := by
    have h₁ := mul_le_mul_of_nonneg_right hrd.level ((abs_nonneg _).trans hm)
    linarith only [h₁,hrd.shift,hv,hv', (abs_le.mp hm).2]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (score (densLaw f) (Ico l r) X))
  rw [← score_eq hf hs hb hrd.size hl he hr] at h₁
  have h₂ : (n:ℝ)*(r-l)*(avg f l r-v)^2 ≤ drift b M*n*h^2*(r-l)*v := by
    calc
      _ ≤ (n:ℝ)*(r-l)*(M*h)^2 := by rw [← sq_abs (avg f l r-v)]; gcongr
      _ = drift b M*n*h^2*(r-l)*(b/2) := by rw [drift]; field_simp
      _ ≤ _ := by have := drift_nonneg hb M; gcongr
  apply le_of_mul_le_mul_right _ hv'
  rw [← increment_eq hrd.size he hv' X]
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg (score (densLaw f) (Ico l r) X)) hv'.le,
    mul_le_mul_of_nonneg_left (young (by norm_num : (0:ℝ)<20) (sampleHeight X l r) (avg f l r) v)
      (mul_nonneg (Nat.cast_nonneg n) hw.le)]

theorem cell_bound (hrd : ShapeResidual.Ready n w K α b M h L) (hf : Dens f g)
    (hs : Slopes f b U) (hg : ShapeHeight.Heights f X w b U K)
    (ha : 0 ≤ α) (hb : 0 < b) (hw : 0 < w) (hz : z ∈ Icc 0 (2*L))
    (hl : 0 ≤ l) (he : w ≤ r-l) (hr : r ≤ 1)
    (hv : b/2 ≤ v) (hm : |avg f l r-v| ≤ M*h) :
    ShapeMerge.cost α z v X l r ≤ 6/5*score (densLaw f) (Ico l r) X ^ 2 +
      22*drift b M*n*h^2*(r-l)+1 := by
  have hw' := hw.trans_le he
  have he' := sub_pos.mp hw'
  have h₁ := noise hrd hf hs hb hl he' hr hv hm X
  have h₂ := uncapped hrd ha ((half_pos hb).trans_le hv) he' hz
    (relative_height hb hg hl hr he hv hm)
  have h₃ : 0 ≤ drift b M*n*h^2*(r-l) := by have := drift_nonneg hb M; positivity
  linarith only [h₁,h₂,h₃,sq_nonneg (score (densLaw f) (Ico l r) X)]

theorem averages (hf : Continuous f) (hl : p ≤ l) (he : l < r) (hr : r ≤ q)
    (hM : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ M*h)
    {a d : ℝ} (ha : p ≤ a) (had : a < d) (hd : d ≤ q) :
    |avg f a d-avg f l r| ≤ M*h := by
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (prim f) f had
    (prim_cont hf).continuousOn fun x _ => prim_deriv hf x
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope (prim f) f he
    (prim_cont hf).continuousOn fun x _ => prim_deriv hf x
  have h₁ := hM x (Icc_subset_Icc ha hd (Ioo_subset_Icc_self hx))
    y (Icc_subset_Icc hl hr (Ioo_subset_Icc_self hy))
  rw [hx',hy'] at h₁
  exact h₁

theorem sum {E : Bins} (hrd : ShapeResidual.Ready n w K α b M h L) (hf : Dens f g)
    (hs : Slopes f b U) (hg : ShapeHeight.Heights f X w b U K)
    (ha : 0 ≤ α) (hb : 0 < b) (hw : 0 < w) (hz : z ∈ Icc 0 (2*L))
    (hd : Valid w D) (hsub : E ⊆ D) (he : Piece l r E)
    (hl : p ≤ l) (hlr : l < r) (hr : r ≤ q)
    (hv : b/2 ≤ avg f l r) (hM : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ M*h) :
    (∑ e ∈ E, ShapeMerge.cost α z (avg f l r) X e.1 e.2) ≤
      6/5*(∑ e ∈ E, score (densLaw f) (Ico e.1 e.2) X ^ 2) +
      22*drift b M*n*h^2*(r-l)+E.card := by
  have h₁ (e) (hh : e ∈ E) : ShapeMerge.cost α z (avg f l r) X e.1 e.2 ≤
      6/5*score (densLaw f) (Ico e.1 e.2) X ^ 2 + 22*drift b M*n*h^2*(e.2-e.1)+1 := by
    have h₀ := hd.1.proper e (hsub hh)
    have h₂ := he.proper e hh
    exact cell_bound hrd hf hs hg ha hb hw hz h₀.1 (hd.2 _ (hsub hh)) h₀.2.2 hv
      (averages hf.cont hl hlr hr hM (hl.trans h₂.1) h₂.2.1 (h₂.2.2.trans hr))
  have hh := Finset.sum_le_sum h₁
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,ShapePatch.sum_length he hlr,
    Finset.sum_const,nsmul_eq_mul,mul_one] using hh

/-- Compatible with arbitrarily wide flat tiles by taking M = 0. -/
theorem bound (hrd : ShapeResidual.Ready n w K α b M h L) (hf : Dens f g)
    (hs : Slopes f b U) (hg : ShapeHeight.Heights f X w b U K)
    (ha : 0 ≤ α) (hb : 0 < b) (hw : 0 < w) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : NearMax w 1 (criterion α z X) D) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hM : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ M*h)
    (hJ : 0 ≤ J) (hspan : drift b M*(q-p) ≤ J*h) (hunit : 1/(b/2)^α ≤ L) :
    (98/100*L-1)*((insideBins D p q).card : ℝ) ≤
      6/5*(∑ e ∈ insideBins D p q, score (densLaw f) (Ico e.1 e.2) X ^ 2) + (4+22*J)*L := by
  have hL := hrd.level
  have hL' : 0 < L := by linarith
  have hz' : z ∈ Icc 0 (2*L) := ⟨by linarith [hz.1],hz.2⟩
  rcases (insideBins D p q).eq_empty_or_nonempty with hem|hne
  · simp only [hem,Finset.card_empty,Nat.cast_zero,mul_zero,Finset.sum_empty,zero_add]
    positivity
  obtain ⟨l,r,hl,hr,hlr,he,hpiece⟩ := ShapePacking.patch hfit.valid hne
  have hv : b ≤ avg f l r :=
    (le_div_iff₀ (sub_pos.mpr hlr)).mpr (hs l r (hp.trans hl) hlr.le (hr.trans hq)).1
  have hv' := (half_le_self hb.le).trans hv
  have hsub : insideBins D p q ⊆ D := Finset.filter_subset _ _
  have hc := sum hrd hf hs hg ha hb hw hz' hfit.valid hsub hpiece hl hlr hr hv' hM
  have ht := ShapePatch.merge hfit hsub hpiece hw he (hb.trans_le hv)
  have hu := (div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos (half_pos hb) α)
    (rpow_le_rpow (half_pos hb).le hv' ha)).trans hunit
  have hm := (ShapeResidual.envelope hrd ha hb hw hg (hp.trans hl) (hr.trans hq) he hv'
    (averages hf.cont hl hlr hr hM hl hlr hr) hz').1
  have h₁ := (mul_le_mul_of_nonneg_left (sub_le_sub hr hl) (drift_nonneg hb M)).trans hspan
  have h₂ : drift b M*n*h^2*(r-l) ≤ J*L := by
    rw [← hrd.cube]
    linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (n:ℝ)*h^2 by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg (α := ℝ) (insideBins D p q).card)
  linarith only [ht,hm,hc,hu,hL,h₂,hz.2,h₃]

end OracleCount.Penalised.Extreme.Fast.ShapeTile
