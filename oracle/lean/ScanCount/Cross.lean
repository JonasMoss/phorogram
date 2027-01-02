import ScanCount.Chop
import Mathlib.Tactic

/-! # The centred cross term of all partitions is small next to the squared bias -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

theorem Reg.lipOn (h : Reg f g c F K) : LipschitzOnWith ⟨K, h.K_pos.le⟩ f (Icc 0 1) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq]; exact h.lip hx hy

theorem Reg.variation (h : Reg f g c F K) {e : ℝ × ℝ} (he : Bias.Inside e) :
    AbsolutelyContinuousOnInterval f e.1 e.2 ∧ variationCost f e ≤ K*(e.2-e.1) := by
  obtain ⟨h0, h1, h2⟩ := he
  have hs : uIcc e.1 e.2 ⊆ Icc 0 1 := by rw [uIcc_of_le h1.le]; exact Icc_subset_Icc h0 h2
  have ha : AbsolutelyContinuousOnInterval f e.1 e.2 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (h.lipOn.mono hs)
  refine ⟨ha, ?_⟩
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo h1.le ha.intervalIntegrable_deriv.abs
    (intervalIntegrable_const (c := K)) fun x hx => by
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hx.1, hx.2.trans_le h2⟩
      exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx'.1 hx'.2) h.lipOn
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h3
  exact h3

theorem sqrt_le_add {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : √x ≤ s + x/(4*s) := by
  have h1 := Real.sq_sqrt hx
  have h2 : s + x/(4*s) - √x = (√x - 2*s)^2/(4*s) := by
    field_simp; nlinarith
  have : 0 ≤ (√x - 2*s)^2/(4*s) := by positivity
  linarith

/-- One bin, given its budget. -/
theorem Reg.cen_le (h : Reg f g c F K) (hn : 0 < n) {e : ℝ × ℝ} (he : Bias.Inside e) {T L d s : ℝ}
    (hT : 0 ≤ T) (hL : 0 < L) (hd : 0 < d) (hs : 0 < s) (hnd : (n:ℝ) = L*d^3)
    (hb : ∀ t ∈ Icc e.1 e.2, (centered (densLaw f) X e.1 t)^2 ≤ T*mean (densLaw f) n (Ico e.1 e.2)) :
    d^2*|cen f X e| ≤ 2*K*(e.2-e.1)*(s + F/(4*s)*((e.2-e.1)*d*(T/L))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr he.2.1
  have hF := h.F_pos
  have hm : mean (densLaw f) n (Ico e.1 e.2) ≤ n*(F*(e.2-e.1)) := by
    rw [mean, ShortBins.law_bin h.dens he.1 he.2.1.le he.2.2]
    exact mul_le_mul_of_nonneg_left (h.slopes _ _ he.1 he.2.1.le he.2.2).2 hn'.le
  set R := √(T*(n*(F*(e.2-e.1))))
  have hR : ∀ t ∈ Icc e.1 e.2, |centered (densLaw f) X e.1 t| ≤ R := fun t ht =>
    Real.abs_le_sqrt ((hb t ht).trans (mul_le_mul_of_nonneg_left hm hT))
  obtain ⟨y, hy, e1⟩ := avg_exists h.dens.cont he.2.1
  obtain ⟨v1, v2⟩ := h.variation he
  have h1 := local_bound (X := X) h.dens hn he v1 hy hR
  have h2 : |cen f X e| ≤ 2*R*(K*(e.2-e.1))/n := by
    rw [cen, lin, show avg f e = f y from e1, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right (h1.trans ?_) hn'.le
    exact mul_le_mul_of_nonneg_left v2 (by positivity)
  have h3 : d^2*R/n = √(F*((e.2-e.1)*d*(T/L))) := by
    have : d^2*R/n = √((d^2/n)^2*(T*(n*(F*(e.2-e.1))))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
    rw [this]; congr 1
    rw [hnd]; field_simp
  have h4 := sqrt_le_add (x := F*((e.2-e.1)*d*(T/L))) (by positivity) hs
  calc d^2*|cen f X e| ≤ d^2*(2*R*(K*(e.2-e.1))/n) := by gcongr
    _ = 2*K*(e.2-e.1)*(d^2*R/n) := by ring
    _ ≤ 2*K*(e.2-e.1)*(s + F*((e.2-e.1)*d*(T/L))/(4*s)) := by
      rw [h3]; have := h.K_pos; gcongr
    _ = _ := by ring

/-- The bins of a chain have total length one. -/
theorem Chain.length (h : Chain w a b l) : ShortBins.total (fun e => e.2-e.1) l = b - a := by
  induction h with
  | nil a => simp
  | cons h t ih => rw [ShortBins.total_cons, ih]; ring

/-- Budgets for a family of bins of length at most 1/d. -/
theorem Reg.family (h : Reg f g c F K) (hn : 0 < n) {L d s v ε T R : ℝ} (hv : 0 < v)
    (hL : 0 < L) (hd : 0 < d) (hs : 0 < s) (hT : 0 ≤ T) (hnd : (n:ℝ) = L*d^3)
    (hB : PrefixBudget (densLaw f) X v T R) (S : Bins)
    (hS : ∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ v ≤ e.2 - e.1)
    (hdis : (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2))
    (hsmall : ∀ e ∈ S, (e.2-e.1)*d ≤ 1 ∧ (e.2-e.1)*d*(T/L) ≤ ε) :
    ∑ e ∈ S, d^2*|cen f X e| ≤ 2*K*(s + F/(4*s)*ε)*(∑ e ∈ S, (e.2-e.1)) + 2*K*(F/(4*s))*(R/(L*d)) ∧
    ∑ e ∈ S, d^2*ShortBins.noise f X e ≤ F*(T*S.card + R)/(L*d) := by
  obtain ⟨Y, y0, y1, y2⟩ := hB S hS hdis
  have hK := h.K_pos
  have hF := h.F_pos
  have hin : ∀ e ∈ S, Bias.Inside e := fun e he => by
    obtain ⟨a, b, c⟩ := hS e he; exact ⟨a, by linarith, b⟩
  constructor
  · have h1 : ∀ e ∈ S, d^2*|cen f X e| ≤ 2*K*(s + F/(4*s)*ε)*(e.2-e.1) + 2*K*(F/(4*s))*(Y e/(L*d)) := by
      intro e he
      have hw := sub_pos.mpr (hin e he).2.1
      obtain ⟨s1, s2⟩ := hsmall e he
      refine (h.cen_le hn (hin e he) (T := T + Y e) (by linarith [y0 e he]) hL hd hs hnd (y2 e he)).trans ?_
      have h2 : (e.2-e.1)*d*((T+Y e)/L) ≤ ε + Y e/L := by
        have : (e.2-e.1)*d*((T+Y e)/L) = (e.2-e.1)*d*(T/L) + (e.2-e.1)*d*(Y e/L) := by ring
        rw [this]
        exact add_le_add s2 (mul_le_of_le_one_left (div_nonneg (y0 e he) hL.le) s1)
      have h3 : (e.2-e.1)*(Y e/L) ≤ Y e/(L*d) := by
        have h4 : e.2-e.1 ≤ 1/d := by rw [le_div_iff₀ hd]; exact s1
        calc _ ≤ 1/d*(Y e/L) := mul_le_mul_of_nonneg_right h4 (div_nonneg (y0 e he) hL.le)
          _ = _ := by field_simp
      calc _ ≤ 2*K*(e.2-e.1)*(s + F/(4*s)*(ε + Y e/L)) := by gcongr
        _ = 2*K*(s + F/(4*s)*ε)*(e.2-e.1) + 2*K*(F/(4*s))*((e.2-e.1)*(Y e/L)) := by ring
        _ ≤ _ := by gcongr
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
    gcongr
  · have h1 : ∀ e ∈ S, d^2*ShortBins.noise f X e ≤ F/(L*d)*(T + Y e) := by
      intro e he
      obtain ⟨i1, i2, i3⟩ := hin e he
      have hw := sub_pos.mpr i2
      have h2 := y2 e he e.2 (right_mem_Icc.mpr i2.le)
      rw [centered_eq h.dens hn X i1 i2.le i3, mean, ShortBins.law_bin h.dens i1 i2.le i3] at h2
      have h3 := (h.slopes _ _ i1 i2.le i3).2
      have h4 : (n*massErr f X e.1 e.2)^2 ≤ (T+Y e)*(n*(F*(e.2-e.1))) :=
        h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
          (by linarith [y0 e he]))
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have h5 : n*massErr f X e.1 e.2^2 ≤ (T+Y e)*(F*(e.2-e.1)) := by
        refine le_of_mul_le_mul_left ?_ hn'; linarith
      rw [ShortBins.noise, ← mul_div_assoc, div_le_iff₀ hw, show F/(L*d)*(T+Y e)*(e.2-e.1) =
        (T+Y e)*(F*(e.2-e.1))/(L*d) by ring, le_div_iff₀ (by positivity)]
      rw [hnd] at h5
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hF.le) (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
/-- **The centred cross term of all partitions.** -/
theorem cross_fact {w : ℕ → ℝ} (h : Reg f g c F K) (hw : Dense w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ η ∧ ∀ᵐ X ∂sampleLaw f n, ∀ l, Chain (w n) 0 1 l →
        |2*(dd w n^2*ShortBins.total (cen f X) l)| ≤
          η*(dd w n^2*ShortBins.total (ShortBins.bias f) l) + η + Y X := by
  have hc := h.c_pos
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨C, hC, hall⟩ := Dense.budgets hw h.dens h.slopes hc hF
  set L := Fast.gap w
  set d := countScale L
  have hsc : Fast.Scales w L d := hw.scales
  -- s and θ
  set s := η/(16*K) with hs
  have hs0 : 0 < s := by positivity
  set θ := η/2 with hθ
  have hθ0 : 0 < θ := by positivity
  set A := 2*K*(F/(4*s)) with hA
  have hA0 : 0 < A := by positivity
  set B := 1/(4*θ)*F with hB
  have hB0 : 0 < B := by positivity
  set Tl := fun n => longPrice c F (14*Real.log (L n)) with hTl
  set Ts := fun n => longPrice c F (6*L n) with hTs
  have l1 : Tendsto (fun n => Tl n/L n) atTop (𝓝 0) := by
    have hu := (log_ratio hsc.gap_top).const_mul (64*(4*F/c+2)*14)
    rw [mul_zero] at hu
    exact hu.congr fun n => by simp only [hTl, longPrice]; ring
  have l2 : Tendsto (fun n => 64*(4*F/c+2)*6/L n^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hsc.gap_top)
  have l3 : Tendsto (fun n => C/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsc.gap_top
  have l4 : Tendsto (fun n => (4*A + 2*B)*((1+0)/L n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hsc.gap_top).const_mul (4*A+2*B)
  have p1 : 0 < η/(16*A) := by positivity
  have p2 : 0 < η/(16*B) := by positivity
  filter_upwards [hall, hsc.ready hc hF, hsc.identity, eventually_ge_atTop 2,
    l1.eventually (gt_mem_nhds p1), l1.eventually (gt_mem_nhds p2), l2.eventually (gt_mem_nhds p1),
    l3.eventually (gt_mem_nhds one_pos),
    l4.eventually (gt_mem_nhds (show 0 < η/4 by positivity)), hsc.gap_top.eventually_ge_atTop 2]
    with n ⟨R, r0, ri, re, hu⟩ hn hi hn2 b1 b1' b2 b3 b4 hL2
  obtain ⟨hr, _⟩ := hn
  have hL : 0 < L n := by linarith
  have hd : 0 < d n := hr.count
  have hnd : (n:ℝ) = L n*d n^3 := dd_cube hL
  refine ⟨fun X => (4*A+2*B)/L n*R X, fun X => mul_nonneg (by positivity) (r0 X), ri.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (re.trans b3.le) (by positivity)).trans ?_
    have : (4*A+2*B)*((1+0)/L n) = (4*A+2*B)/L n*1 := by ring
    linarith
  filter_upwards [hu] with X hX l hl
  obtain ⟨⟨bs, bl⟩, _⟩ := hX
  have hn0 : 0 < n := by omega
  -- the width is at most a half unit
  have hwd : 2*w n ≤ 1/d n := by
    obtain ⟨w0, w1, wi⟩ := hi
    have e1 : (1:ℝ) ≤ L n^(1/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have e2 : 2 ≤ Real.exp (L n/2) := by have := Real.add_one_le_exp (L n/2); linarith
    rw [le_div_iff₀ hd]
    calc 2*w n*d n = d n*2*w n*1 := by ring
      _ ≤ d n*Real.exp (L n/2)*w n*L n^(1/3:ℝ) := by gcongr
      _ = 1 := wi
  obtain ⟨l', c1, c2, c3⟩ := Chain.chop hl hn0 hr.width h.dens.cont hθ0 hwd X
  obtain ⟨D, hD, hsum⟩ := Chain.bins c1 hr.width
  have hin : ∀ e ∈ D, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := fun e he => hD.1.proper e he
  have hlen : ∀ e ∈ D, (e.2-e.1)*d n ≤ 1 := fun e he => by
    rw [← le_div_iff₀ hd]; exact c2 e (Chain.bins_mem hsum e he)
  have hone : ∑ e ∈ D, (e.2-e.1) = 1 := by rw [hsum fun e => e.2-e.1, Chain.length c1, sub_zero]
  have hdisj : ∀ S ⊆ D, (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) :=
    fun S hS a ha b hb hab => hD.1.disjoint (hS ha) (hS hb) hab
  set u := splitAt (d n) (L n) with hu
  have hu0 : 0 < u := by rw [hu, splitAt]; positivity
  have hL6 : 2 ≤ L n^6 := by
    calc (2:ℝ) ≤ L n := hL2
      _ ≤ L n^6 := le_self_pow₀ (by linarith) (by norm_num)
  have hud : u*(d n*L n^6) = 1 := by rw [hu, splitAt]; field_simp
  have hu2 : u ≤ 1/d n/2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc u*(d n*2) ≤ u*(d n*L n^6) := by gcongr
      _ = 1 := hud
  have hTs0 : 0 ≤ Ts n := by simp only [hTs, longPrice]; positivity
  have hTl0 : 0 ≤ Tl n := by have := hr.log_min; simp only [hTl, longPrice]; positivity
  set Ss := D.filter fun e => e.2-e.1 < u
  set Sl := D.filter fun e => ¬ e.2-e.1 < u
  set Sb := D.filter fun e => 1/d n/2 ≤ e.2-e.1
  have mS := (h.family (T := Ts n) hn0 hr.width hL hd hs0 hTs0 hnd bs Ss (ε := η/(16*A))
    (fun e he => by
      obtain ⟨he, _⟩ := Finset.mem_filter.mp he
      exact ⟨(hin e he).1, (hin e he).2.2, hD.2 e he⟩) (hdisj _ (Finset.filter_subset _ _))
    (fun e he => by
      obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
      refine ⟨hlen e he, le_trans ?_ b2.le⟩
      have : 64*(4*F/c+2)*6/L n^6 = u*d n*(Ts n/L n) := by
        rw [hu, splitAt]; simp only [hTs, longPrice]; field_simp
      rw [this]
      gcongr)).1
  have mL := (h.family (T := Tl n) hn0 hu0 hL hd hs0 hTl0 hnd bl Sl (ε := η/(16*A))
    (fun e he => by
      obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
      exact ⟨(hin e he).1, (hin e he).2.2, not_lt.mp he'⟩) (hdisj _ (Finset.filter_subset _ _))
    (fun e he => by
      obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
      refine ⟨hlen e he, le_trans (mul_le_of_le_one_left (by positivity) (hlen e he)) b1.le⟩)).1
  have mB := (h.family (T := Tl n) hn0 hu0 hL hd hs0 hTl0 hnd bl Sb (ε := Tl n/L n)
    (fun e he => by
      obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
      exact ⟨(hin e he).1, (hin e he).2.2, hu2.trans he'⟩) (hdisj _ (Finset.filter_subset _ _))
    (fun e he => by
      obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
      refine ⟨hlen e he, mul_le_of_le_one_left (by positivity) (hlen e he)⟩)).2
  have hcard : (Sb.card:ℝ) ≤ 2*d n := by
    have h1 : Sb.card • (1/d n/2) ≤ ∑ e ∈ Sb, (e.2-e.1) :=
      Finset.card_nsmul_le_sum _ _ _ fun e he => (Finset.mem_filter.mp he).2
    have h2 : ∑ e ∈ Sb, (e.2-e.1) ≤ 1 := hone ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun e he _ => (sub_pos.mpr (hin e he).2.1).le
    rw [nsmul_eq_mul] at h1
    have h3 := h1.trans h2
    rw [div_div, mul_one_div, div_le_one (by positivity)] at h3
    linarith
  have hsplit : ∑ e ∈ Ss, (e.2-e.1) + ∑ e ∈ Sl, (e.2-e.1) = 1 := by
    rw [← hone]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hcen : d n^2*|ShortBins.total (cen f X) l'| ≤
      2*K*(s + F/(4*s)*(η/(16*A))) + 2*A*((1+R X)/L n) := by
    have h1 : d n^2*|ShortBins.total (cen f X) l'| ≤ ∑ e ∈ D, d n^2*|cen f X e| := by
      rw [← hsum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have h2 := Finset.sum_filter_add_sum_filter_not D (fun e => e.2-e.1 < u) fun e => d n^2*|cen f X e|
    have h3 : d n*(1+R X)/(L n*d n) = (1+R X)/L n := by field_simp
    rw [h3] at mS mL
    have h4 := congrArg (fun x => 2*K*(s + F/(4*s)*(η/(16*A)))*x) hsplit
    simp only [mul_add, mul_one] at h4 mS mL ⊢
    linarith
  have hnoise : 1/(4*θ)*(d n^2*ShortBins.total
      (fun e => if 1/d n/2 ≤ e.2-e.1 then ShortBins.noise f X e else 0) l') ≤
      B*(2*(Tl n/L n)) + B*((1+R X)/L n) := by
    rw [← hsum, ← Finset.sum_filter, Finset.mul_sum]
    have h1 : F*(Tl n*Sb.card + d n*(1+R X))/(L n*d n) ≤ F*(2*(Tl n/L n) + (1+R X)/L n) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : F*(2*(Tl n/L n) + (1+R X)/L n)*(L n*d n) = F*(Tl n*(2*d n) + d n*(1+R X)) := by
        field_simp
      rw [h2]; gcongr
    calc _ ≤ 1/(4*θ)*(F*(2*(Tl n/L n) + (1+R X)/L n)) :=
          mul_le_mul_of_nonneg_left (mB.trans h1) (by positivity)
      _ = _ := by rw [hB]; ring
  have e1 : 2*K*(s + F/(4*s)*(η/(16*A))) = η/8 + η/16 := by
    have h1 : 2*K*s = η/8 := by rw [hs]; field_simp; norm_num
    have h2 : 2*K*(F/(4*s)*(η/(16*A))) = A*(η/(16*A)) := by rw [hA]; ring
    have h3 : A*(η/(16*A)) = η/16 := by field_simp
    rw [mul_add, h1, h2, h3]
  have e2 : B*(2*(Tl n/L n)) ≤ η/8 := by
    calc B*(2*(Tl n/L n)) ≤ B*(2*(η/(16*B))) := by gcongr
      _ = η/8 := by field_simp; norm_num
  have e3 : (4*A+2*B)*((1+R X)/L n) ≤ η/4 + (4*A+2*B)/L n*R X := by
    have : (4*A+2*B)*((1+R X)/L n) = (4*A+2*B)*((1+0)/L n) + (4*A+2*B)/L n*R X := by ring
    linarith
  have h5 : d n^2*|ShortBins.total (cen f X) l| ≤ θ*(d n^2*ShortBins.total (ShortBins.bias f) l) +
      (B*(2*(Tl n/L n)) + B*((1+R X)/L n)) + (η/8 + η/16 + 2*A*((1+R X)/L n)) := by
    have h6 : |ShortBins.total (cen f X) l| ≤ |ShortBins.total (cen f X) l - ShortBins.total (cen f X) l'| +
        |ShortBins.total (cen f X) l'| := by
      have := abs_add_le (ShortBins.total (cen f X) l - ShortBins.total (cen f X) l') (ShortBins.total (cen f X) l')
      rwa [sub_add_cancel] at this
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add_left c3 _)) (sq_nonneg (d n))
    rw [e1] at hcen
    linarith
  change |2*(d n^2*_)| ≤ η*(d n^2*_) + η + _
  rw [abs_mul, abs_two, abs_mul, abs_of_nonneg (sq_nonneg (d n))]
  have h8 : η*(d n^2*ShortBins.total (ShortBins.bias f) l) = 2*(θ*(d n^2*ShortBins.total (ShortBins.bias f) l)) := by
    rw [hθ]; ring
  rw [h8]
  linarith

end OracleCount.ScanCount
