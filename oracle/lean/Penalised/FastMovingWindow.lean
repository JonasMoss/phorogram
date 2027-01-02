module
public import Penalised.FastWindow
public import Penalised.FastTransition
import Mathlib.Tactic

/-! Widening candidate bins by a logarithmic factor keeps the likelihood
bound sharp when the target deficit tends to zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {v b : ℕ → ℝ} {c : ℝ}
local notation "Λ" => Fast.gap v
local notation "d" => countScale (Fast.gap v)

def wide (v : ℕ → ℝ) (n : ℕ) := (Fast.gap v n)^2 * v n

theorem Margin.deficit (hb : Margin v b) (hw : Dense v) (hc : 0 < c) :
    ∀ᶠ n in atTop, 0 < c*b n ∧ c*b n ≤ 1/100 ∧ 100*log (Λ n) ≤ (c*b n)^2*Λ n := by
  have he := hb.dominates.bound (by positivity : 0 < c/10)
  have ht := hb.zero.const_mul c
  rw [mul_zero] at ht
  filter_upwards [he,hb.pos,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    hw.gap_top.eventually (eventually_ge_atTop 1)] with n hn hp hs hl
  refine ⟨mul_pos hc hp,hs,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn v n),abs_of_pos hp] at hn
  have hL := zero_lt_one.trans_le hl
  have h : √(log (Λ n)/Λ n) ≤ c/10*b n :=
    (le_add_of_nonneg_right (show 0 ≤ relativeRate v n from sqrt_nonneg _)).trans hn
  have hu := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (div_nonneg (log_nonneg hl) hL.le),div_le_iff₀ hL] at hu
  linarith only [hu]

private theorem wide_grid {L D w δ : ℝ} (hD : 0 < D) (hw : 0 < w) (hL : 2 ≤ L)
    (hid : D * exp (L/2) * w * L^(1/3:ℝ) = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hδ : 100*log L ≤ δ^2*L) :
    (⌈exp ((1-δ/2)*L/2)⌉₊ : ℝ) * (L^2*w) ≤ 1/(D * L ^ 7) := by
  have hl : 0 < L := by linarith
  have hl' : 1 ≤ L := by linarith
  let z := (1-δ/2)*L/2
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (by linarith) hl.le) (by norm_num)
  have hc : (⌈exp z⌉₊ : ℝ) ≤ 2*exp z := by
    linarith [Nat.ceil_lt_add_one (exp_pos z).le,add_one_le_exp z]
  have hb : (⌈exp z⌉₊ : ℝ)*L^9 ≤ exp (L/2) := by
    calc
      _ ≤ 2*exp z*L^9 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ L*exp z*L^9 := by gcongr
      _ = exp (z + 10*log L) := by
        rw [exp_add,show (10:ℝ) = (10:ℕ) by norm_num,exp_natCast_mul,exp_log hl]
        ring
      _ ≤ _ := exp_le_exp.mpr (by
        have hh : δ^2 ≤ δ := by nlinarith
        unfold z
        linarith [mul_le_mul_of_nonneg_right hh hl.le,log_nonneg hl'])
  rw [le_div_iff₀ (by positivity : 0 < D * L ^ 7)]
  calc
    _ = D * ((⌈exp z⌉₊ : ℝ)*L^9) * w := by unfold z; ring
    _ ≤ D * exp (L/2) * w := by gcongr
    _ ≤ D * exp (L/2) * w * L^(1/3:ℝ) :=
      le_mul_of_one_le_right (by positivity) (one_le_rpow hl' (by norm_num))
    _ = 1 := hid

theorem Dense.wide_width (hw : Dense v) :
    ∀ᶠ n in atTop, v n ≤ wide v n ∧ wide v n ≤ window v n := by
  have ht := log_ratio hw.gap_top
  filter_upwards [hw.gap_top.eventually (eventually_ge_atTop 2),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),hw.scales.identity,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (1/100)^2/100))]
    with n hl hd hn ht
  have hl' : 1 ≤ Λ n := by linarith
  have hL := zero_lt_one.trans_le hl'
  have hv := hn.1
  refine ⟨le_mul_of_one_le_left hv.le (one_le_pow₀ hl'),?_⟩
  have hg := wide_grid hd hv hl hn.2.2 (by norm_num : (0:ℝ)<1/100) le_rfl
    (by linarith only [(div_le_iff₀ hL).mp ht])
  exact (le_mul_of_one_le_left (by unfold wide; positivity : 0 ≤ wide v n)
    (by exact_mod_cast (Nat.ceil_pos.mpr (exp_pos ((1-1/100/2)*Λ n/2)) : 1 ≤ ⌈exp ((1-1/100/2)*Λ n/2)⌉₊))).trans hg

theorem Dense.wide_slack (hw : Dense v) :
    ∀ᶠ n in atTop, wide v n + window v n ≤ splitAt (d n) (Λ n) := by
  filter_upwards [hw.wide_width,hw.gap_top.eventually (eventually_ge_atTop 2),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n h hl hd
  have hL : 0 < Λ n := by linarith
  apply (add_le_add_left h.2 _).trans
  unfold splitAt window
  field_simp
  linarith

variable {f g : ℝ → ℝ} {a A : ℝ}
private theorem moving_miss (hb : Margin v b) (hw : Dense v) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t + window v n ≤ 1 →
      (law (densLaw f) n).real (Miss (densLaw f) n t (wide v n) (window v n)
        ((1-6*(c*b n))*Λ n)) ≤ 5/(Λ n)^2 := by
  have := hf.prob
  filter_upwards [hb.deficit hw hc,hw.wide_width,hw.scales.identity,eventually_ge_atTop 2,
    hw.gap_top.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1),
    hw.scales.mass_top.eventually (eventually_ge_atTop (10000/a)),
    hw.scales.count_top.eventually (eventually_ge_atTop (100*A))]
    with n hdef hwid hid hn hl hlog hmass hd₀
  let δ := c*b n
  obtain ⟨hd,hd',hδ⟩ : 0 < δ ∧ δ ≤ 1/100 ∧ 100*log (Λ n) ≤ δ^2*Λ n := hdef
  change 1 ≤ log (Λ n) at hlog
  have h1 : 1 ≤ δ^2*Λ n := by linarith
  have hL : 1 ≤ Λ n := by linarith
  have hL' : 0 < Λ n := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdpos : 0 < d n := lt_of_lt_of_le (by positivity) hd₀
  have hgrid := wide_grid hdpos hid.1 hl hid.2.2 hd hd' hδ
  have hv := hid.1.trans_le hwid.1
  let y := (1-δ/2)*Λ n/2
  let k := ⌈exp y⌉₊
  have hk : exp y ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : 0 < k := by exact_mod_cast (exp_pos y).trans_le hk
  have hwidth : A*wide v n ≤ δ^2/100 := by
    have hle : 1/(d n * Λ n^7) ≤ 1/(d n*Λ n) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hdpos.le)
    refine (mul_le_mul_of_nonneg_left (hwid.2.trans hle) hA.le).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 hdpos.le,hd₀]
  intro t ht ht'
  refine le_trans (Fast.window_miss (Q := densLaw f) (n := n) (t := t) hv hk' hgrid hL' hd hd' ?_) ?_
  · intro x hx hx'
    have hl := ht.trans hx
    have hr := hx'.trans ht'
    have hmean := mass_eq hf hn hl (le_add_of_nonneg_right hv.le) hr
    have hq := hs _ _ hl (le_add_of_nonneg_right hv.le) hr
    rw [add_sub_cancel_left] at hq
    have hm : 0 < mean (densLaw f) n (Ico x (x+wide v n)) := by
      rw [hmean]
      exact mul_pos hn' ((mul_pos ha hv).trans_le hq.1)
    refine ⟨hm,?_,?_⟩
    · unfold mean at hmean
      exact (mul_left_cancel₀ hn'.ne' hmean).le.trans (hq.2.trans hwidth)
    change √(Λ n)/√(mean (densLaw f) n (Ico x (x+wide v n))) ≤ δ^2/100
    rw [div_le_iff₀ (sqrt_pos.mpr hm)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hL'.le,mul_pow,sq_sqrt hm.le,hmean]
    have hh := (div_le_div_iff₀ ha hL').mp hmass
    have hh' := pow_le_pow_left₀ zero_le_one h1 2
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq.1 hn'.le) (sq_nonneg _))
    unfold wide
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (δ^2*Λ n)),
      mul_le_mul_of_nonneg_right hh' hL'.le]
  have he : exp (-2*log (Λ n)) = 1/(Λ n)^2 := by
    rw [neg_mul,exp_neg,two_mul,exp_add,exp_log hL',one_div,sq]
  have hh : δ^2 ≤ δ := by nlinarith
  have htail : exp (-(δ^2*Λ n)/4) ≤ 1/(Λ n)^2 := by
    rw [← he,exp_le_exp]; linarith
  have hr : exp ((1-δ)*Λ n/2)/k ≤ 1/(Λ n)^2 := by
    refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos y) hk).trans ?_
    rw [← exp_sub,← he,exp_le_exp]
    unfold y
    linarith [mul_le_mul_of_nonneg_right hh hL'.le]
  rw [show 5/(Λ n)^2=5*(1/(Λ n)^2) by ring]
  linarith only [htail,hr]

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {n : ℕ} {w H : ℝ}
omit [IsProbabilityMeasure Q] in
private theorem moving_few {K : Finset ℝ} {ε T : ℝ} (X : Fin n → ℝ)
    (h : ((K.filter fun t => X ∈ Miss Q n t w H T).card:ℝ) ≤ ε*K.card) :
    Hits Q K w H T ε X := by
  let G := K.filter fun t => X ∉ Miss Q n t w H T
  have he : K \ G = K.filter fun t => X ∈ Miss Q n t w H T := by
    ext t
    by_cases ht : t ∈ K <;> simp [G,ht]
  refine ⟨G,Finset.filter_subset _ _,he.symm ▸ h,?_⟩
  have hx (t) (ht : t ∈ G) : ∃ y, t ≤ y ∧ y+w ≤ t+H ∧
      T ≤ score Q (Ico y (y+w)) X ^ 2 := by
    by_contra! hh
    exact (Finset.mem_filter.mp ht).2 hh
  choose! x hx' using hx
  exact ⟨x,hx'⟩

theorem Margin.moving_hits (hb : Margin v b) (hw : Dense v) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ K : Finset ℝ, (∀ t ∈ K, 0 ≤ t ∧ t + window v n ≤ 1) →
      (law (densLaw f) n).real {X | ¬ Hits (densLaw f) K (wide v n) (window v n)
        ((1-6*(c*b n))*Λ n) (c*b n) X} ≤ 5/(Λ n) := by
  have := hf.prob
  filter_upwards [moving_miss hb hw hf hs ha hA hc,hb.deficit hw hc,
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1),
    hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hdef hlog hL
  let δ := c*b n
  obtain ⟨he,hd',hδ⟩ : 0 < δ ∧ δ ≤ 1/100 ∧ 100*log (Λ n) ≤ δ^2*Λ n := hdef
  change 1 ≤ log (Λ n) at hlog
  have h1 : 1 ≤ δ*Λ n := by
    linarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hL.le]
  intro K hK
  refine le_trans (b := (5/(Λ n)^2)/δ) ?_ (by field_simp; linarith)
  let A := fun t => Miss (densLaw f) n t (wide v n) (window v n) ((1-6*δ)*Λ n)
  have hsub : {X | ¬ Hits (densLaw f) K (wide v n) (window v n) ((1-6*δ)*Λ n) δ X} ⊆
      {X | δ*K.card < ((K.filter fun t => X ∈ A t).card:ℝ)} :=
    fun X hx => lt_of_not_ge fun h => hx (moving_few X h)
  refine (measureReal_mono hsub).trans ?_
  rcases K.eq_empty_or_nonempty with hz|hk
  · subst K
    simp only [Finset.filter_empty,Finset.card_empty,Nat.cast_zero,mul_zero,
      lt_self_iff_false,ofPred_false,measureReal_empty]
    positivity
  have hh := miss_fraction (A := A) (ν := law (densLaw f) n) hk he
    (fun t ht => hn t (hK t ht).1 (hK t ht).2)
  refine le_trans (measureReal_mono ?_) hh
  intro X hx
  exact le_of_lt (show δ*K.card < ((K.filter fun t => X ∈ A t).card:ℝ) from hx)

end OracleCount.Penalised.Extreme.Fast
