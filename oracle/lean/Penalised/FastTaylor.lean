module
public import Penalised.FastBiasRate
import Mathlib.Tactic

/-! Uniform replacement of the empirical power divergence by weighted squared counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Bias MeasureTheory Real Set Filter Topology

variable {f g : ℝ → ℝ} {a A γ w r K : ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}

def empiricalGap (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  (n:ℝ)*(e.2-e.1)*residual (phi γ) (psi γ) (sampleHeight X e.1 e.2) (avg f e)

theorem relative_curvature {x y : ℝ} (hg : 0 ≤ γ) (hy : 0 < y)
    (hk : 0 ≤ K) (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : |x/y-1| ≤ r) :
    |residual (phi γ) (psi γ) x y - y^(γ-1)*(x-y)^2| ≤ K*r*(y^(γ-1)*(x-y)^2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hr0 := (abs_nonneg _).trans hx
  have hx' : 0 < x := by
    have hpos : 0 < x/y := by linarith
    rwa [lt_div_iff₀ hy,zero_mul] at hpos
  have bounds (z) (hz : z ∈ uIcc x y) :
      (1-K*r)*y^(γ-1) ≤ z^(γ-1) ∧ z^(γ-1) ≤ (1+K*r)*y^(γ-1) := by
    have ht : |z/y-1| ≤ r := by
      rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hy,div_le_iff₀ hy]
      rw [le_sub_iff_add_le,le_div_iff₀ hy] at hl
      rw [sub_le_iff_le_add,div_le_iff₀ hy] at hu
      exact ⟨(le_min hl (by nlinarith)).trans hz.1,hz.2.trans (max_le hu (by nlinarith))⟩
    have h := (hp _ (ht.trans hr)).trans (mul_le_mul_of_nonneg_left ht hk)
    have hz' := (lt_min hx' hy).trans_le hz.1
    rw [div_rpow hz'.le hy.le,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
      le_div_iff₀ (rpow_pos_of_pos hy _),div_le_iff₀ (rpow_pos_of_pos hy _)] at h
    constructor <;> linarith only [h.1,h.2]
  have h1 := curvature hg hx' hy (fun z hz => (bounds z hz).1)
  have h2 := upper_curvature hg hx' hy (fun z hz => (bounds z hz).2)
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

theorem taylor_cell (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hn : 2 ≤ n) (hg : 0 ≤ γ) (hk : 0 ≤ K)
    (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D) (e) (he : e ∈ D) :
    let Z := powerWeight f γ e * score (densLaw f) (Ico e.1 e.2) X ^ 2
    |empiricalGap γ f X e - Z| ≤ K*r*Z := by
  obtain ⟨hl,hlr,hu⟩ := hD.1.proper e he
  let y := avg f e
  let x := sampleHeight X e.1 e.2
  have hw := sub_pos.mpr hlr
  have hm := (mul_pos ha hw).trans_le (hs _ _ hl hlr.le hu).1
  have hy : 0 < y := div_pos hm hw
  have heq : sampleMass X e.1 e.2 / (prim f e.2-prim f e.1) = x/y := by
    unfold x y avg sampleHeight
    field_simp
  have hrel := hx e.1 e.2 hl hu (hD.2 e he)
  rw [heq] at hrel
  have hz := relative_sq hf hn ha hs X hl hu hlr
  rw [heq,mass_eq hf hn hl hlr.le hu,show prim f e.2 - prim f e.1 = (e.2-e.1)*y from
    (mul_div_cancel₀ _ hw.ne').symm] at hz
  intro Z
  have hZ : Z = n*(e.2-e.1)*(y^(γ-1)*(x-y)^2) := by
    change y^γ * _ = _
    rw [← hz,rpow_sub hy,rpow_one]
    field_simp
  rw [hZ,empiricalGap,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(e.2-e.1))]
  exact (mul_le_mul_of_nonneg_left (relative_curvature hg hy hk hp hr hrel)
    (by positivity : 0 ≤ (n:ℝ)*(e.2-e.1))).trans_eq (by ring)

def TaylorOK (f : ℝ → ℝ) (X : Fin n → ℝ) (w r : ℝ) (K : ℝ → ℝ) :=
  ∀ γ : ℝ, 0 ≤ γ → ∀ D, Valid w D →
    let N := noise (densLaw f) X D (powerWeight f γ)
    |total D (empiricalGap γ f X) - N| ≤ K γ*r*N

theorem Dense.taylor_bound {w : ℕ → ℝ} (h : Dense w) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A) :
    ∃ (K : ℝ → ℝ) (B : ℝ), (∀ γ, 0 ≤ K γ) ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ TaylorOK f X (w n) (relativeRate w n) K} ≤ B/n^2 := by
  have := hf.prob
  obtain ⟨C,B,hC,hB,hb⟩ := h.relative hf hs ha hA
  choose K hk hp using power_modulus
  refine ⟨fun γ => K (γ-1)*C,B,fun γ => mul_nonneg (hk _) hC.le,hB,?_⟩
  have hlim : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using h.relative_zero.const_mul C
  filter_upwards [hb,eventually_ge_atTop 2,hlim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hb hn hr
  refine (measureReal_mono ?_).trans hb
  intro X hbad hx
  apply hbad
  intro γ hg D hd N
  unfold N noise total
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e he
  rw [mul_assoc (K (γ-1)) C]
  exact taylor_cell hf hs ha hn hg (hk _) (hp _) hr.le hx hd e he

end OracleCount.Penalised.Extreme.Fast
