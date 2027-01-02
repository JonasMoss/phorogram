module
public import HistogramAIC.LikelihoodScoreRates
import Mathlib.Tactic

/-! Simultaneous concentration for the scheduled likelihood mesh.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

variable {V W M γ ε : ℝ}

theorem height_pos (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 0 < height n W M γ := by
  filter_upwards [sizes,premium hm γ] with n hs h
  have hn := hs.pos
  have hl := log_pos hs.sample
  have hj : 0 < scanLevel n := scanLevel_pos (by exact_mod_cast hn)
  have hw' : 0 < W := by linarith
  have hsc : 0 < scale n := by unfold scale root factor; positivity
  have hp : 0 < Pair.price n := by unfold Pair.price; positivity
  have hd : 0 < floorPrice n M γ - Pair.price n := by rw [h]; positivity
  have hf : 0 < floorPrice n M γ := by linarith
  obtain ⟨hc,_,ht⟩ := costs hs W hg M hm
  have hb : 0 < countBudget n W M γ := by
    unfold countBudget Pair.winnerCap
    apply div_pos _ hd
    unfold Pair.localCost Pair.coarseCount Pair.width Pair.cell Pair.cost rewardBound spanBound Rate.err
    positivity
  have hu : 0 < unitCost n W + upperPrice n W M γ := by linarith
  unfold height
  positivity

theorem card_rate (V : ℝ) (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) :
    Bound (fun n => ((MergePrice.mesh n V W M γ).card:ℝ)) 2 1 := by
  have hi : Bound (fun n => (Pair.spacing n)⁻¹) 2 0 := by
    simpa [Pair.spacing,one_div] using Growth.sample.sq.fit (r:=2) (s:=0) (by norm_num)
  apply Bound.smaller ((((top_rate hw hm γ).div hi).fit (by norm_num)).add
    ((Growth.const 2).fit (by norm_num)))
  filter_upwards [sizes] with n hs
  obtain ⟨_,hp,ht⟩ := costs hs W hg M hm
  have hu := hp.trans ht
  have hn := hs.pos
  have hq := Nat.ceil_lt_add_one (div_nonneg hu
    (show 0 ≤ Pair.spacing n by unfold Pair.spacing; positivity))
  refine ⟨Nat.cast_nonneg _,?_⟩
  have hcard : (MergePrice.mesh n V W M γ).card ≤
      ⌈upperPrice n W M γ/Pair.spacing n⌉₊ + 1 :=
    (Finset.card_filter_le _ _).trans (prices_card _ _ _ _)
  apply (Nat.cast_le (α:=ℝ) |>.mpr hcard).trans
  push_cast
  linarith

theorem atom_rate : Bound (fun n => (atom n)⁻¹) (1/2) 0 := by
  obtain ⟨C,hC,h⟩ := atom_bound
  apply Bound.smaller ((Growth.sample.sqrt.scale C).fit (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha : 0 < atom n := pos_of_mul_pos_right (zero_lt_one.trans_le (h n hn))
    (mul_nonneg (by linarith) (sqrt_nonneg _))
  exact ⟨by positivity,(inv_le_iff_one_le_mul₀ ha).mpr (h n hn)⟩


def variance (n : ℕ) (W M γ : ℝ) :=
  2*((↑(Pair.joins n+1:ℕ):ℝ)*(2*(2*height n W M γ))^2)

theorem exponent (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      exp (-(duration n * (ε*root n))^2 / variance n W M γ) ≤ ((n:ℝ)^10)⁻¹ := by
  have hr : Bound (fun n => (duration n * root n)⁻¹) (3/50-1/3) 0 := by
    apply (monoBound (3/50-1/3) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp only [mon,duration,root,Real.rpow_zero,mul_one,one_mul,mul_inv,inv_inv,
      Real.rpow_sub hn.1,div_eq_mul_inv]
  have hl : Bound (fun n => log n) 0 1 := by simpa [mon] using monoBound 0 1
  have hv : Bound (fun n => variance n W M γ) (1/3+2/25) (5/3) :=
    ((blocks_rate.mul (((height_rate hw hm γ).scale 2).scale 2).sq).scale 2).fit (by norm_num)
  have lim := (((hl.scale 10).mul hv).mul hr.sq).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds (pow_pos he 2)),height_pos hw hm hg,
    Growth.pos] with n h hn hp
  have := hp.1
  have hv' : 0 < variance n W M γ := by unfold variance; positivity
  have ht : 0 < duration n * root n := by unfold duration root; positivity
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos ht)] at h
  rw [← exp_log (pow_pos hp.1 10),← exp_neg,exp_le_exp,log_pow,neg_div,neg_le_neg_iff,
    le_div_iff₀ hv']
  push_cast
  exact h.trans_eq (by ring)


theorem tail (V : ℝ) (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((MergePrice.mesh n V W M γ).card:ℝ)*3*
        tailCost (Pair.joins n+1) (2*(2*height n W M γ)) (atom n)
          (duration n*(ε*root n)) ≤ 1/(n:ℝ)^4 := by
  have hi : Bound (fun n => ((n:ℝ)^10)⁻¹) (-10) 0 := by
    apply (monoBound (-10) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le]
  have hs : Bound (fun n => (n:ℝ)^4) 4 0 := by simpa [mon] using monoBound 4 0
  have lim := (((((card_rate V hw hm hg).scale 6).mul hi).mul atom_rate).mul hs).vanish
    (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one),exponent hw hm hg he,
    Growth.pos] with n h hx hn
  have := hn.1
  have ha : 0 ≤ atom n := measureReal_nonneg
  apply le_trans (b:=6*((MergePrice.mesh n V W M γ).card:ℝ)*((n:ℝ)^10)⁻¹*(atom n)⁻¹)
  · unfold tailCost
    unfold variance at hx
    rw [div_eq_mul_inv (2*exp _) (atom n)]
    calc
      _ ≤ ((MergePrice.mesh n V W M γ).card:ℝ)*3*(2*((n:ℝ)^10)⁻¹*(atom n)⁻¹) := by gcongr
      _ = _ := by ring
  exact (le_div_iff₀ (by positivity)).mpr h

def Concentrated {n : ℕ} (Z : BlocksAt n) (X : Sample n) (e : ℝ) :=
  (∀ p ∈ Z.mesh, |Z.base X p-Z.w p| ≤ Z.step*e) ∧
  (∀ p ∈ Z.mesh, Z.plus X p ≤ Z.wp p+Z.step*e) ∧
  (∀ p ∈ Z.mesh, Z.minus X p ≤ Z.wm p+Z.step*e)

theorem concentration (V : ℝ) (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ E D C P (h : Scale n E)
      (ne : (MergePrice.mesh n V W M γ).Nonempty),
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ F, Concentrated ((scores (config h D C P ne)).blocks (pathCap n W)) X
        (ε*root n) := by
  filter_upwards [tail V hw hm hg he] with n ht
  intro inst E D C P h ne
  obtain ⟨F,hF,pF,g⟩ := ((scores (config h D C P ne)).family (pathCap n W)).concentrate n
    (NeZero.pos n) (show 0 ≤ ε*root n by unfold root; positivity)
  exact ⟨F,hF,pF.trans ht,g⟩


theorem joint {a c : ℝ} {E D C P : ℕ}
    (hc : 0 < c) (hcM : c ≤ M) (hV : 1 ≤ V) (hv : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (ha : 0 < a) (hu : a ≤ 1/2) (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E,
      ∃ ne : (MergePrice.mesh n V W M γ).Nonempty, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ R/(log n)^4 ∧
      ∀ X ∉ F, let Z := (scores (config h D C P ne)).blocks (pathCap n W)
        Concentrated Z X (ε*root n) ∧ ∀ k, windowAt c M n k → Z.Local X k (ε*root n) := by
  obtain ⟨r,hr,ev⟩ := fitted hc hcM hV hv hW ha hu haM hγ hγ' hγa hC hD hE hP he
  refine ⟨r+1,by positivity,?_⟩
  filter_upwards [ev,concentration V (by linarith : 1 ≤ W) (hc.trans_le hcM) hγ he]
    with n en conc
  obtain ⟨h,ne,en⟩ := en
  refine ⟨h,ne,?_⟩
  intro inst
  obtain ⟨F,hF,pF,f⟩ := en
  obtain ⟨G,hG,pG,g⟩ := conc E D C P h ne
  refine ⟨F ∪ G,hF.union hG,?_,?_⟩
  · have hn := h.base.pos
    have hl := log_pos h.base.sample
    have hu' : 1/(n:ℝ)^4 ≤ 1/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos hn]
    exact (measureReal_union_le _ _).trans ((add_le_add pF (pG.trans hu')).trans_eq (by ring))
  intro X hx
  exact ⟨g X (fun e => hx (.inr e)),fun k hk => f X (fun e => hx (.inl e)) k hk.1 hk.2⟩

end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
