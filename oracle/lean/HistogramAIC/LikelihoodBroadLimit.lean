module
public import HistogramAIC.LikelihoodBroadComparison
import Mathlib.Tactic

/-! Rates for the broad likelihood comparison.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

open Rate Asymptotics
namespace Growth

def mon (p q : ℝ) := fun n : ℕ => (n:ℝ)^p * (log n)^q
def Bound (f : ℕ → ℝ) (p q : ℝ) := f =O[atTop] mon p q

variable {f g : ℕ → ℝ} {p q r s : ℝ}

theorem pos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < log n := by
  filter_upwards [sizes] with n h
  exact ⟨h.pos,log_pos h.sample⟩

theorem vanishes (h : p < 0 ∨ p = 0 ∧ q < 0) : Tendsto (mon p q) atTop (𝓝 0) := by
  rcases h with hp|⟨rfl,hq⟩
  · have H := ((isLittleO_log_rpow_rpow_atTop q (neg_pos.mpr hp)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))).tendsto_div_nhds_zero
    apply H.congr'
    filter_upwards [pos] with n hn
    simp [mon,rpow_neg hn.1.le,div_eq_mul_inv,mul_comm]
  have H := ((tendsto_rpow_atTop (neg_pos.mpr hq)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).inv_tendsto_atTop
  apply H.congr'
  filter_upwards [pos] with n hn
  simp [mon,rpow_neg hn.2.le]

theorem Bound.fit (h : Bound f p q) (hpr : p < r ∨ p = r ∧ q ≤ s) : Bound f r s := by
  apply IsBigO.trans h
  by_cases he : p = r ∧ q = s
  · obtain ⟨rfl,rfl⟩ := he
    exact isBigO_refl _ _
  have ht := vanishes (p:=p-r) (q:=q-s) (by grind)
  apply IsBigO.of_bound 1
  filter_upwards [pos,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hle
  have hn₁ := hn.1
  have hn₂ := hn.2
  rw [mon,rpow_sub hn₁,rpow_sub hn₂,div_mul_div_comm,
    div_lt_one (by positivity)] at hle
  unfold mon
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  exact hle.le

theorem Bound.mul (hf : Bound f p q) (hg : Bound g r s) :
    Bound (fun n => f n*g n) (p+r) (q+s) := by
  apply (IsBigO.mul hf hg).congr' EventuallyEq.rfl
  filter_upwards [pos] with n hn
  simp only [mon,rpow_add hn.1,rpow_add hn.2]
  ring

theorem Bound.add (hf : Bound f p q) (hg : Bound g p q) :
    Bound (fun n => f n+g n) p q := IsBigO.add hf hg

theorem Bound.scale (hf : Bound f p q) (a : ℝ) :
    Bound (fun n => a*f n) p q := IsBigO.const_mul_left hf a

theorem Bound.pow (hf : Bound f p q) {a : ℝ} (ha : 0 ≤ a) :
    Bound (fun n => f n ^ a) (p*a) (q*a) := by
  have hp : 0 ≤ᶠ[atTop] mon p q := by
    filter_upwards [pos] with n hn
    change 0 ≤ mon p q n
    unfold mon
    have := hn.2
    positivity
  apply (IsBigO.rpow ha hp hf).congr' EventuallyEq.rfl
  filter_upwards [pos] with n hn
  unfold mon
  rw [mul_rpow (by positivity) (rpow_nonneg hn.2.le _),rpow_mul hn.1.le,rpow_mul hn.2.le]

theorem Bound.sqrt (hf : Bound f p q) : Bound (fun n => √(f n)) (p/2) (q/2) := by
  simp only [sqrt_eq_rpow,div_eq_mul_one_div p,div_eq_mul_one_div q]
  exact hf.pow (by norm_num)

theorem Bound.sq (hf : Bound f p q) : Bound (fun n => f n^2) (p+p) (q+q) := by
  simp only [pow_two]
  exact hf.mul hf

theorem Bound.vanish (hf : Bound f p q) (h : p < 0 ∨ p = 0 ∧ q < 0) :
    Tendsto f atTop (𝓝 0) := IsBigO.trans_tendsto hf (vanishes h)


theorem Bound.div (hf : Bound f p q) (hg : Bound (fun n => (g n)⁻¹) r s) :
    Bound (fun n => f n/g n) (p+r) (q+s) := by
  simp only [div_eq_mul_inv]
  exact hf.mul hg

theorem Bound.smaller (hg : Bound g p q)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Bound f p q := by
  apply IsBigO.trans _ hg
  apply IsBigO.of_bound 1
  filter_upwards [h] with n hn
  rw [one_mul,Real.norm_of_nonneg hn.1,Real.norm_of_nonneg (hn.1.trans hn.2)]
  exact hn.2

theorem Bound.rewrite (hg : Bound g p q) (h : ∀ᶠ n in atTop, g n = f n) : Bound f p q :=
  IsBigO.congr' hg h EventuallyEq.rfl

theorem monoBound (p q : ℝ) : Bound (fun n => mon p q n) p q := isBigO_refl _ _

theorem const (a : ℝ) : Bound (fun _ => a) 0 0 := by
  simpa [mon] using (monoBound 0 0).scale a

theorem sample : Bound (fun n => (n:ℝ)) 1 0 := by simpa [mon] using monoBound 1 0
theorem invSample : Bound (fun n => (n:ℝ)⁻¹) (-1) 0 := by
  apply (monoBound (-1) 0).rewrite
  filter_upwards [pos] with n hn
  simp [mon,rpow_neg hn.1.le]
theorem logPower (k : ℕ) : Bound (fun n => (log n)^k) 0 k := by
  simpa [mon] using monoBound 0 k
theorem invLogPower (k : ℕ) : Bound (fun n => ((log n)^k)⁻¹) 0 (-k) := by
  apply (monoBound 0 (-k)).rewrite
  filter_upwards [pos] with n hn
  simp [mon,rpow_neg hn.2.le]

theorem level : Bound scanLevel 0 1 := by
  apply ((show Bound (fun n => log n) 0 1 by simpa [mon] using monoBound 0 1).scale 12).smaller
  filter_upwards [sizes] with n h
  exact ⟨zero_le_one.trans h.level.1,h.level.2⟩

theorem time : Bound duration (-(3/50)) 0 := by
  apply (monoBound (-(3/50)) 0).rewrite
  filter_upwards [pos] with n hn
  simp [mon,duration,rpow_neg hn.1.le,one_div]

theorem invScale : Bound (fun n => (scale n)⁻¹) (-(1/3)) (1/3) := by
  apply ((monoBound (-(1/3)) (1/3)).scale ((2/3:ℝ)^(1/3:ℝ))).rewrite
  filter_upwards [pos] with n hn
  simp only [mon,scale,root,factor,inv_div,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3)
    hn.2.le,rpow_neg hn.1.le]
  ring

theorem scale_bound : Bound scale (1/3) (-(1/3)) := by
  apply ((monoBound (1/3) (-(1/3))).scale (((2/3:ℝ)^(1/3:ℝ))⁻¹)).rewrite
  filter_upwards [pos] with n hn
  simp only [mon,scale,root,factor,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3)
    hn.2.le,rpow_neg hn.2.le]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cell (W : ℝ) : Bound (fun n => Pair.cell n W) (-(1/3)) (1/3) := by
  simpa only [Pair.cell,div_eq_mul_inv] using invScale.scale W


theorem block_upper : Bound block (-(1/3)+2/25) (1/3) := by
  have pow : Bound (fun n => (n:ℝ)^(2/25:ℝ)) (2/25) 0 := by
    simpa [mon] using monoBound (2/25) 0
  apply Bound.smaller ((invScale.mul pow).fit (by norm_num))
  filter_upwards [pos,Pair.scale_top.eventually_gt_atTop 0] with n hn hs
  have hp : 0 < (n:ℝ)^(2/25:ℝ) := Real.rpow_pos_of_pos hn.1 _
  have he := Nat.lt_floor_add_one (scale n / (n:ℝ)^(2/25:ℝ))
  refine ⟨(Sizes.length_mem n).1.le,?_⟩
  unfold block Pair.width Pair.joins
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) hs]
  linarith [(div_lt_iff₀ hp).mp he]

theorem block_lower : Bound (fun n => (block n)⁻¹) (1/3-2/25) (-(1/3)) := by
  have pow : Bound (fun n => ((n:ℝ)^(2/25:ℝ))⁻¹) (-(2/25)) 0 := by
    apply (monoBound (-(2/25)) 0).rewrite
    filter_upwards [pos] with n hn
    simp [mon,rpow_neg hn.1.le]
  have H := (scale_bound.mul pow).fit (r:=1/3-2/25) (s:=-(1/3)) (by norm_num)
  apply (H.add ((const 1).fit (by norm_num))).smaller
  filter_upwards [pos,Pair.scale_top.eventually_gt_atTop 0] with n hn hs
  refine ⟨inv_nonneg.mpr (Sizes.length_mem n).1.le,?_⟩
  simp only [block,Pair.width,Pair.joins,one_div,inv_inv,← div_eq_mul_inv]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem cap : Bound (fun n => (cutoff n:ℝ)) (2/3+2/25) (1/3) := by
  apply Bound.smaller (((sample.scale 3).mul block_upper).fit (by norm_num))
  filter_upwards with n
  have := (Sizes.length_mem n).1
  exact ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩

theorem group : Bound (fun n => (groupSize n:ℝ)) (2/3) (1/3-100) := by
  apply Bound.smaller (((sample.mul (cell 1)).mul (invLogPower 100)).fit (by norm_num))
  filter_upwards [Pair.geometry le_rfl] with n g
  have := g.pos
  rw [← div_eq_mul_inv]
  exact ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩

theorem floor_inv : Bound (fun n => (floorWeight n)⁻¹) (-(2/3)) (100-1/3) := by
  have H := ((logPower 100).mul (invSample.mul scale_bound)).scale (16/fraction)
  apply Bound.smaller (H.fit (by norm_num))
  filter_upwards [sizes,Pair.scale_top.eventually_gt_atTop 0] with n h hs
  have hn := h.pos
  have hl := log_pos h.sample
  have hf := fraction_pos
  have hg : 1 ≤ (groupSize n:ℝ) := by
    exact_mod_cast (show 1 ≤ groupSize n by linarith [h.four])
  have hg' : 0 < (groupSize n:ℝ) := by linarith
  have he : (n:ℝ)*(1/scale n)/(log n)^100 ≤ 2*groupSize n := by
    have := Nat.lt_floor_add_one ((n:ℝ)*Pair.cell n 1/(log n)^100)
    change (n:ℝ)*(1/scale n)/(log n)^100 < (groupSize n:ℝ)+1 at this
    linarith
  refine ⟨inv_nonneg.mpr h.floor_pos.le,?_⟩
  unfold floorWeight
  field_simp at he ⊢
  linarith

theorem path {W : ℝ} (hW : 1 ≤ W) :
    Bound (fun n => (pathCap n W:ℝ)) (2/3) (1/3) := by
  apply Bound.smaller (((sample.scale 10).mul (cell W)).fit (by norm_num))
  filter_upwards [Pair.geometry hW] with n g
  refine ⟨Nat.cast_nonneg _,?_⟩
  unfold pathCap
  push_cast
  linarith [g.cap_bounds.2]

theorem width_inv : Bound (fun n => (longWidth n)⁻¹) (1/3) (8-1/3) := by
  apply Bound.rewrite ((((logPower 8).scale 2).mul scale_bound).fit (by norm_num))
  filter_upwards with n
  simp [longWidth,Pair.cell]


variable {k : ℕ → ℕ}

theorem err (hk : Bound (fun n => (k n:ℝ)) p q) (hp : 0 < p) :
    Bound (fun n => error (k n) (scanLevel n)) (p/2) (1/2+q/2) := by
  unfold error
  refine Bound.add (Bound.add ?_ ?_) ?_
  · exact ((level.sqrt.scale 2).mul hk.sqrt).fit (.inr ⟨by ring,le_rfl⟩)
  · exact (level.scale 6).fit (.inl (by linarith))
  · exact (const 4).fit (.inl (by linarith))

theorem span_rate (hk : Bound (fun n => (k n:ℝ)) p q) (hp : 0 < p) :
    Bound (fun n => span n (k n) (scanLevel n)) (p-1) q := by
  have he := hk.add ((err hk hp).fit (.inl (by linarith)))
  exact ((he.scale 2).div invSample).fit (.inr ⟨by ring,by linarith⟩)

theorem noise_rate (hk : Bound (fun n => (k n:ℝ)) p q) (hp : 0 < p) :
    Bound (fun n => noise n (k n) (scanLevel n)) (p/2-1) (1/2+q/2) := by
  exact (((err hk hp).scale 2).div invSample).fit (.inr ⟨by ring,by linarith⟩)

theorem block_noise : Bound (fun n => noise n (cutoff n) (scanLevel n))
    (-(2/3)+1/25) (2/3) :=
  (noise_rate cap (by norm_num)).fit (by norm_num)

theorem amp : Bound amplitude (-(2/3)+1/25) (2/3) := block_noise.scale 2

theorem twice_group : Bound (fun n => ((2*groupSize n:ℕ):ℝ)) (2/3) (1/3-100) := by
  push_cast
  exact group.scale 2

theorem drift : Bound (fun n => noise n (cutoff n) (scanLevel n)/block n)
    (-(1/3)-1/25) (1/3) :=
  (block_noise.div block_lower).fit (by norm_num)

theorem inc : Bound increment (-(2/3)) (-(148/3)) := by
  have ha := ((block_noise.scale 2).fit (r:=-(1/3)-1/25) (s:=1/3) (by norm_num)).add drift
  exact Bound.add ((noise_rate twice_group (by norm_num)).fit (by norm_num))
    ((ha.mul (span_rate twice_group (by norm_num))).fit (by norm_num))

theorem perturbed (C : ℝ) :
    Bound (fun n => increment n+C*amplitude n*duration n) (-(2/3)) (-(148/3)) :=
  inc.add (((amp.scale C).mul time).fit (by norm_num))

theorem dilation : Bound (fun n =>
    stretch n (floorWeight n) (amplitude n) (increment n) (duration n)) (-(1/3)) (151/3) := by
  have half : Bound (fun n => (n:ℝ)/2) 1 0 := by
    simpa only [div_eq_inv_mul] using sample.scale (2:ℝ)⁻¹
  exact (((perturbed 36).div floor_inv).mul half).fit (by norm_num)

variable {W : ℝ}

theorem height (hw : 1 ≤ W) : Bound (fun n =>
    longHeight n (pathCap n W) (scanLevel n) (longWidth n)) (-(1/3)) 9 := by
  have hinv : Bound (fun n => ((n:ℝ)*longWidth n)⁻¹) (-1+1/3) (0+(8-1/3)) := by
    simp only [mul_inv]
    exact invSample.mul width_inv
  exact Bound.add ((((err (path hw) (by norm_num)).scale 2).div hinv).fit (by norm_num))
    ((span_rate (path hw) (by norm_num)).fit (by norm_num))

theorem local_rate (hw : 1 ≤ W) : Bound (fun n =>
    localError n (cutoff n) (scanLevel n) (block n) (span n (pathCap n W) (scanLevel n))
      (increment n + 18*amplitude n*duration n)) (-(2/3)) (-(148/3)) := by
  have ha := (block_noise.fit (r:=-(1/3)-1/25) (s:=1/3) (by norm_num)).add (drift.scale 2)
  exact Bound.add ((perturbed 18).scale 4)
    ((ha.mul (span_rate (path hw) (by norm_num))).fit (by norm_num))


theorem freeze_rate (hw : 1 ≤ W) : Bound (fun n =>
    freezeCost n (pathCap n W) (stretch n (floorWeight n) (amplitude n) (increment n)
      (duration n)) (amplitude n) (duration n)) 0 (-40) := by
  exact Bound.add (((((path hw).scale 2).mul dilation.sq).mul time).fit (by norm_num))
    ((((sample.scale 24).mul amp.sq).mul time).fit (by norm_num))

theorem long_rate (hw : 1 ≤ W) :
    Bound (fun n => longCost n (pathCap n W) (longWidth n)) 0 (-40) := by
  have hk := path hw
  have he := err hk (by norm_num)
  have hs := span_rate hk (by norm_num)
  have ha := height hw
  have hu := amp.scale 2
  have hr := local_rate hw
  have h₁ := hr.add ((hs.mul hu).fit (by norm_num))
  have h₂ := (hr.scale 4).add (((hu.scale 12).mul hs).fit (by norm_num))
  have h₃ := he.add ((const 1).fit (by norm_num))
  have h₄ := he.sq.add (hk.fit (by norm_num))
  refine Bound.add (freeze_rate hw) (Bound.add (Bound.add ?_ ?_)
    (Bound.add ?_ (Bound.add ?_ ?_)))
  · exact ((sample.mul ha).mul h₁).fit (by norm_num)
  · exact (hk.mul h₂).fit (by norm_num)
  · exact ((h₃.scale 8).mul hs.sq).fit (by norm_num)
  · exact (he.mul (ha.sq.scale 2)).fit (by norm_num)
  · exact ((h₄.scale 2).div invSample).fit (by norm_num)

theorem long_limit (hw : 1 ≤ W) :
    Tendsto (fun n => longCost n (pathCap n W) (longWidth n)) atTop (𝓝 0) :=
  (long_rate hw).vanish (by norm_num)

end Growth

open PoissonGrid MeasureTheory

theorem long_uniform {W : ℝ} (hW : 1 ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n h.floor_pos X ∧
      ∀ i : Fin (Pair.joins n+1),
        let Y := decode n (record i (draw n X))
        let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le h.floor_pos Y
        ∀ l r, start i ≤ l → r ≤ stop i → Bin Y l r → binCount Y l r ≤ pathCap n W →
          2*n*longWidth n ≤ Rate.mass n l r →
          allowed Y (start i) (stop i) l → allowed Y (start i) (stop i) r →
          ∀ s ∈ Icc (-(duration n)) (duration n),
            |slope Y (T.motion Y) (speedAt T Y) l r s-binGap Y l r| ≤ ε := by
  filter_upwards [long_event hW,(Growth.long_limit hW).eventually (ge_mem_nhds hε)]
    with n he hcost
  obtain ⟨hs,he⟩ := he
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨F,hF,hp,ha⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready,cmp⟩ := ha X hx
  refine ⟨reg,scan,ready,?_⟩
  intro i Y T l r hl hr e hk large a b s ht
  exact (cmp i l r hl hr e hk large a b s ht).trans hcost

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
