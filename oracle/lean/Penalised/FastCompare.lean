module
public import Penalised.FastScore
public import Penalised.FastMatchRate
import Mathlib.Tactic

/-! Comparing an empirical near maximizer with a matched, all-long partition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open MeasureTheory Real Set Filter Topology
open scoped Asymptotics

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {D E P : Bins}
  {a A γ ρ d L w r δ V J ε R c M η b B : ℝ} {K C : ℝ → ℝ}

def Compared (f : ℝ → ℝ) (X : Fin n → ℝ) (γ w d L R ε : ℝ) :=
  ∀ ρ ∈ Icc (0:ℝ) R, ∀ δ D, NearMax w δ (criterion γ (ρ*L) X) D →
    ∀ E, Valid w E →
      proxy γ ρ f X d L D ≤ Bias.scaledBias f γ d E + ρ*tally γ f d E +
        (cross γ f X d L E - cross γ f X d L D) +
        ε*(2+tally γ f d D+tally γ f d E) + δ/(d*L)

theorem allowance_bound (hf : Continuous f) (hA : 0 < A)
    (hd : 0 < d) (hl : 0 < L)
    (hJ : 0 ≤ J) (hv : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t ^ γ ∧ f t ^ γ ≤ V)
    (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hr : 0 ≤ r) (hk : 0 ≤ K γ) (hc : 0 ≤ C γ)
    (hc' : Controls (densLaw f) X w L d V J ε) (he : ε ≤ 1) (hρ : ρ ∈ Icc (0:ℝ) R)
    (F : Bins) (hF : Valid w F) :
    0 ≤ fluctuation γ f X d L F ∧
    allowance A r K C γ ρ f X d L F ≤
      ((2*K γ+R*C γ)*r+R*A^γ/d)*(1+tally γ f d F) := by
  have hR := hρ.1.trans hρ.2
  obtain ⟨hz,had⟩ := power_weights hf hF.1 hJ hv hj
  have ht : 0 ≤ tally γ f d F :=
    div_nonneg (Finset.sum_nonneg fun e he => (hz e he).1) hd.le
  have hu := hc' F hF _ hz had 1
  rw [Price.noiseCap,ite_eq_right_iff.mpr (fun h => (lt_irrefl _ h).elim)] at hu
  have hu' := hu.trans (add_le_add (min_le_right _ _)
    (mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one ht)))
  rw [← add_div,add_comm (total (longs F _) _),split_total] at hu'
  have hn' : fluctuation γ f X d L F ≤ 2*(1+tally γ f d F) := by
    unfold fluctuation tally
    unfold tally at ht
    linarith only [hu',ht]
  refine ⟨div_nonneg (Finset.sum_nonneg fun e h => mul_nonneg (hz e h).1 (sq_nonneg _))
    (mul_pos hd hl).le,?_⟩
  unfold allowance
  rw [abs_of_nonneg hρ.1]
  have hp := mul_le_mul_of_nonneg_right hρ.2
    (show 0 ≤ C γ*r*tally γ f d F+A^γ/d by positivity)
  have h1 := mul_le_mul_of_nonneg_left hn' (mul_nonneg hk hr)
  have h2 : 0 ≤ R*C γ*r+R*(A^γ/d)*tally γ f d F := by positivity
  simp only [div_eq_mul_inv] at hp h2 ⊢
  linarith only [hp,h1,h2]

theorem compared (hf : Continuous f) (hg : 0 ≤ γ) (hA : 0 < A)
    (hd : 0 < d) (hl : 0 < L) (hn : (n:ℝ) = d^3*L)
    (hJ : 0 ≤ J) (hv : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t ^ γ ∧ f t ^ γ ≤ V)
    (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hr : 0 ≤ r) (hk : 0 ≤ K γ) (hc : 0 ≤ C γ)
    (hs : ScoreOK f X w A r K C) (hc' : Controls (densLaw f) X w L d V J ε)
    (he : ε ≤ 1) :
    Compared f X γ w d L R ((2*K γ+R*C γ)*r + R*A^γ/d) := by
  intro ρ hρ δ D hD E hE
  have bound := allowance_bound (X := X) (K := K) (C := C) hf hA hd hl hJ hv hj hr hk hc hc' he hρ
  have hcomp := compare_fit hf hg hd hl hn hs hD hE
  obtain ⟨hnE,haE⟩ := bound E hE
  have heq : proxy γ ρ f X d L E =
      Bias.scaledBias f γ d E - fluctuation γ f X d L E + ρ*tally γ f d E := rfl
  linarith only [hcomp,hnE,haE,(bound D hD.valid).2,heq]

theorem Compared.matched (h : Compared f X γ w d L R ε) (he : 0 ≤ ε)
    (hp : ρ ∈ Icc (0:ℝ) R) (hD : NearMax w δ (criterion γ (ρ*L) X) D)
    (hE : Valid w E) (hshort : shorts E (splitAt d L) = ∅)
    (hu : |Bias.priceCount f γ L d E - c*M| ≤ η)
    (hb : |Bias.scaledBias f γ d E - M/(12*c^2)| ≤ η) :
    proxy γ ρ f X d L D ≤ M/(12*c^2) + ρ*(c*M) +
      (cross γ f X d L E - cross γ f X d L D) +
      ε*(2+tally γ f d D+c*M+η) + (1+ρ)*η + δ/(d*L) := by
  have ht : tally γ f d E = Bias.priceCount f γ L d E := by
    unfold tally Bias.priceCount
    rw [← split_total E (splitAt d L),hshort]
    simp [total]
  have h1 := (abs_le.mp hu).2
  rw [← ht] at h1
  linarith only [h ρ hp δ D hD E hE,(abs_le.mp hb).2,
    mul_le_mul_of_nonneg_left h1 hp.1,mul_le_mul_of_nonneg_left h1 he]

variable {w : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)

theorem scale_identity (n : ℕ) (hl : 0 < Λ n) : (n:ℝ) = (scale n)^3 * Λ n := by
  unfold countScale
  rw [← rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)/Λ n)]
  norm_num
  rw [div_mul_cancel₀ _ hl.ne']

theorem Dense.comparison (hw : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hg : 0 ≤ γ) (hR : 0 ≤ R) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t ^ γ ∧ f t ^ γ ≤ V)
    (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l)) :
    ∃ H F G : ℝ, 0 ≤ H ∧ 0 < F ∧ 0 < G ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Compared f X γ (w n) (scale n) (Λ n) R
        (H*relativeRate w n+R*A^γ/(scale n))} ≤ F/n^2 + G/Λ n := by
  have := hf.prob
  obtain ⟨K,C,F,hkc,hF,hsc⟩ := hw.score_bound hf hs ha hA
  obtain ⟨T,G,ht,hG,hco⟩ := hw.uniform_rate ha hA hf hs hV hJ
  obtain ⟨hk,hc⟩ := hkc γ
  refine ⟨2*K γ+R*C γ,F,G,by positivity,hF,hG,?_⟩
  have hlim : Tendsto (fun n => T*rate w n) atTop (𝓝 0) := by
    simpa using hw.rate_zero.const_mul T
  filter_upwards [hsc,hco,hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hsc hco hl hd ht'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hsc hco))
  intro X hx
  apply or_iff_not_imp_left.mpr
  intro hn hctrl
  exact hx (compared hf.cont hg hA hd hl (scale_identity n hl) hJ hv hj (sqrt_nonneg _) hk hc
    (not_not.mp hn) hctrl ht'.le)

theorem Dense.match_fit (hw : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hg : 0 ≤ γ) (hR : 0 ≤ R) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    {U c₀ c₁ : ℝ} {k : ℕ} (h : Bias.Regular f g γ V U) (hP : Bias.Layout f g γ b B P k)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁) (hm : M = ∫ x in (0:ℝ)..1, Bias.profile f g γ x)
    (hm' : 0 ≤ M) :
    ∃ (H F G : ℝ) (e : ℕ → ℝ), 0 ≤ H ∧ 0 < F ∧ 0 < G ∧ e =o[atTop] Bias.draftRate w ∧
      ∀ᶠ n in atTop, ∀ c ∈ Icc c₀ c₁, ∃ E, Valid (w n) E ∧ shorts E (splitAt (scale n) (Λ n)) = ∅ ∧
        (law (densLaw f) n).real {X | ¬ ∀ ρ ∈ Icc (0:ℝ) R, ∀ δ D,
          NearMax (w n) δ (criterion γ (ρ*Λ n) X) D →
          proxy γ ρ f X (scale n) (Λ n) D ≤ M/(12*c^2) + ρ*(c*M) +
            (cross γ f X (scale n) (Λ n) E - cross γ f X (scale n) (Λ n) D) +
            (H*relativeRate w n+R*A^γ/(scale n))*(2+tally γ f (scale n) D+c*M+e n) +
            (1+ρ)*e n + δ/(scale n*Λ n)} ≤ F/n^2 + G/Λ n := by
  have := hf.prob
  obtain ⟨H,F,G,hH,hF,hG,hcomp⟩ := hw.comparison hf hs ha hA hg hR hV hJ
    (fun x hx => ⟨rpow_nonneg (h.pos _ hx).le _,h.weight _ hx⟩) hj
  obtain ⟨e,he,hmatch⟩ := Bias.matching hw h hg hV hP hc₀ hc₁ hm hm'
  refine ⟨H,F,G,e,hH,hF,hG,he,?_⟩
  filter_upwards [hcomp,hmatch,hw.scales.count_top.eventually (eventually_gt_atTop 0)]
    with n hn hmatch hd
  intro c hc
  obtain ⟨E,hE,hs',hu,hb⟩ := hmatch c hc
  refine ⟨E,hE,hs',(measureReal_mono ?_).trans hn⟩
  intro X hx hgood
  apply hx
  intro ρ hρ δ D hD
  have hr : 0 ≤ relativeRate w n := sqrt_nonneg _
  exact Compared.matched hgood (by positivity) hρ hD hE hs' hu hb

end OracleCount.Penalised.Extreme.Fast
