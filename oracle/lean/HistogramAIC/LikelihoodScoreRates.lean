module
public import HistogramAIC.LikelihoodScoreBudget
import Mathlib.Tactic

/-! Scheduled winner counts, clipping heights and fitted local comparison.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

variable {W M γ : ℝ}

theorem allowance_rate :
    Bound (fun n => (Pair.allowance n (Pair.blockCap n (Pair.joins n)):ℝ)+2) (2/25) 0 := by
  apply Bound.smaller ((block_upper.mul scale_bound).fit (by norm_num))
  filter_upwards [Pair.geometry (show (1:ℝ) ≤ 1 by norm_num),Mean.scales.2.1.eventually_ge_atTop 1,
    (Pair.relative_zero 1).eventually (ge_mem_nhds zero_lt_one),
    Pair.scale_top.eventually_gt_atTop 0] with n g hf hr hs
  have h := (g.pair_fraction le_rfl hf).trans hr
  refine ⟨by positivity,?_⟩
  unfold Broad.block Pair.width
  simp only [Pair.cell,Nat.cast_add,Nat.cast_one] at h
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  field_simp at h
  linarith

theorem unit_rate (hw : 1 ≤ W) :
    Bound (fun n => unitCost n W) 0 1 ∧
    Bound (fun n => Rate.err (pathCap n W) (scanLevel n)) (1/3) (2/3) := by
  have hk := Growth.path hw
  have he : Bound (fun n => Rate.err (pathCap n W) (scanLevel n)) (1/3) (2/3) := by
    unfold Rate.err
    exact ((((Growth.level.sqrt.scale 2).mul hk.sqrt).fit (by norm_num)).add
      (Growth.level.fit (by norm_num))).add ((Growth.const 2).fit (by norm_num))
  have hs : Bound (fun n => spanBound n (pathCap n W) (scanLevel n)) (-(1/3)) (1/3) :=
    (((hk.add (he.fit (by norm_num))).scale 2).div invSample).fit (by norm_num)
  refine ⟨?_,he⟩
  apply Bound.rewrite ((Growth.level.add (((he.scale 4).mul hs).fit (by norm_num))).add
    (((Growth.sample.mul (hs.sq.mul hs)).scale (1/2)).fit (by norm_num)))
  filter_upwards with n
  unfold unitCost Pair.cost rewardBound
  ring

theorem price_rate : Bound Pair.price 0 1 := by
  have hl : Bound (fun n => log n) 0 1 := by simpa [mon] using monoBound 0 1
  apply hl.smaller
  filter_upwards [Pair.price_small zero_lt_one] with n hn
  unfold Pair.center at hn
  exact ⟨by unfold Pair.price; positivity,by linarith⟩

theorem premium (hm : 0 < M) (γ : ℝ) :
    ∀ᶠ n : ℕ in atTop, floorPrice n M γ - Pair.price n =
      (γ/(1152*M^3))*log n := by
  filter_upwards [eventually_gt_atTop 1,Pair.scale_top.eventually_gt_atTop 0] with n hn hs
  rw [floorPrice,Pair.bottom,add_sub_cancel_left,Pair.slope_eq hn hm,Pair.center]
  field_simp
  ring

theorem floor_rate (hm : 0 < M) (γ : ℝ) :
    Bound (fun n => floorPrice n M γ) 0 1 := by
  have hl : Bound (fun n => log n) 0 1 := by simpa [mon] using monoBound 0 1
  apply (price_rate.add (hl.scale (γ/(1152*M^3)))).rewrite
  filter_upwards [premium hm γ] with n h
  linarith

theorem top_rate (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) :
    Bound (fun n => upperPrice n W M γ) 0 1 :=
  ((unit_rate hw).1.scale 3).add ((floor_rate hm γ).scale 2)


theorem count_rate (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) :
    Bound (fun n => countBudget n W M γ) (2/25) 0 := by
  obtain ⟨hc,he⟩ := unit_rate hw
  have hl : Bound (fun n => Pair.localCost n (pathCap n W)
      (Pair.blockCap n (Pair.joins n)) (block n)) (2/25) 1 :=
    (((he.scale 4).mul block_upper).fit (by norm_num)).add
      (((hc.scale 2).mul allowance_rate).fit (by norm_num))
  have hco : Bound (fun n => Pair.coarseCount (Pair.joins n) (Pair.cell n W)) (2/25) 0 := by
    have hi : Bound (fun n => (Pair.cell n W)⁻¹) (1/3) (-(1/3)) := by
      apply (scale_bound.scale W⁻¹).rewrite
      filter_upwards with n
      simp [Pair.cell,div_eq_mul_inv,mul_comm]
    exact ((block_upper.div hi).fit (by norm_num)).add ((Growth.const 1).fit (by norm_num))
  have hi : Bound (fun n => (floorPrice n M γ - Pair.price n)⁻¹) 0 (-1) := by
    have hinv : Bound (fun n => (log n)⁻¹) 0 (-1) := by simpa using invLogPower 1
    apply (hinv.scale (γ/(1152*M^3))⁻¹).rewrite
    filter_upwards [premium hm γ] with n h
    rw [h,mul_inv]
  have hp : Bound (fun n => |Pair.price n|) 0 1 := Asymptotics.IsBigO.abs_left price_rate
  have num := ((hl.add (hc.fit (by norm_num))).add (hp.fit (by norm_num))).add
    (((hc.add (floor_rate hm γ)).mul hco).fit (by norm_num))
  exact (num.div hi).fit (by norm_num)

theorem height_rate (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) :
    Bound (fun n => height n W M γ) (2/25) 1 := by
  have hc : Bound (fun n => |countBudget n W M γ|) (2/25) 0 :=
    Asymptotics.IsBigO.abs_left (count_rate hw hm γ)
  have ht : Bound (fun n => |unitCost n W + upperPrice n W M γ|) 0 1 :=
    Asymptotics.IsBigO.abs_left ((unit_rate hw).1.add (top_rate hw hm γ))
  exact (hc.mul ht).fit (by norm_num)

theorem blocks_rate : Bound (fun n => (↑(Pair.joins n+1:ℕ):ℝ)) (1/3-2/25) (-(1/3)) := by
  simpa [Broad.block,Pair.width,one_div] using block_lower

theorem joins_rate : Bound (fun n => (Pair.joins n:ℝ)) (1/3-2/25) (-(1/3)) := by
  apply blocks_rate.smaller
  filter_upwards with n
  simp

theorem overhead_rate (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) :
    Bound (fun n => overhead n W M γ) (1/3-2/25) (2/3) ∧
    Bound (fun n => upperPrice n W M γ * Pair.joins n) (1/3-2/25) (2/3) := by
  have hc := Blocks.cost_rate hw
  have hb := count_rate hw hm γ
  have ht := ((top_rate hw hm γ).mul joins_rate).fit (r:=1/3-2/25) (s:=2/3) (by norm_num)
  have hd : Bound Pair.spacing (-2) 0 := by
    apply invSample.sq.fit (r:=-2) (s:=0) (by norm_num) |>.rewrite
    filter_upwards with n
    simp [Pair.spacing,one_div]
  refine ⟨?_,ht⟩
  unfold overhead
  exact ((((((joins_rate.scale 3).mul hc).fit (by norm_num)).add
    (((hc.scale 3).mul ((hb.fit (by norm_num)).add joins_rate)).fit (by norm_num))).add
    (((joins_rate.scale 9).mul hc).fit (by norm_num))).add ht).add
    ((hd.mul (blocks_rate.mul hb)).fit (by norm_num))


theorem within {f : ℕ → ℝ} (hf : Bound f (1/3-2/25) (2/3)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, f n ≤ duration n * (ε*root n) := by
  have hi : Bound (fun n => (duration n * root n)⁻¹) (3/50-1/3) 0 := by
    apply (monoBound (3/50-1/3) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp only [mon,duration,root,Real.rpow_zero,mul_one,one_mul,mul_inv,inv_inv,
      Real.rpow_sub hn.1,div_eq_mul_inv]
  have lim := (hf.div hi).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds he),Growth.pos] with n h hn
  have := hn.1
  have hp : 0 < duration n * root n := by unfold duration root; positivity
  exact ((div_le_iff₀ hp).mp h).trans_eq (by ring)

theorem fitted {a c ε : ℝ} {D C P : ℕ}
    (hc : 0 < c) (hcM : c ≤ M) (hV : 1 ≤ V) (hv : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (ha : 0 < a) (hu : a ≤ 1/2) (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E,
      ∃ ne : (MergePrice.mesh n V W M γ).Nonempty, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ R/(log n)^4 ∧
      ∀ X ∉ F, ∀ k : ℕ, c*scale n ≤ (↑(k+1:ℕ):ℝ) → (↑(k+1:ℕ):ℝ) ≤ M*scale n →
        ((scores (config h D C P ne)).blocks (pathCap n W)).Local X k (ε*root n) := by
  have hm := hc.trans_le hcM
  obtain ⟨r,hR,ev⟩ := local_event hc hcM hV hv hW ha hu haM hγ hγ' hγa hC hD hE hP he
  obtain ⟨h₁,h₂⟩ := overhead_rate (show 1 ≤ W by linarith) hm γ
  refine ⟨r,hR,?_⟩
  filter_upwards [ev,within h₁ he,within h₂ he] with n en b₁ b₂
  obtain ⟨h,ne,en⟩ := en
  refine ⟨h,ne,?_⟩
  intro inst
  obtain ⟨F,hF,pF,a⟩ := en
  exact ⟨F,hF,pF,fun X hx k lo hi => a X hx k lo hi b₁ b₂⟩

end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
