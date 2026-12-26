module
public import Penalised.FastScanSum
import Mathlib.Tactic

/-! Trimmed probability for the explicit two-sided radial bridge model. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTrim
open Filter Topology MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanLocal
open ScanRadial ScanBessel ScanPin ScanTail ScanSum OracleCount.Penalised.Local

abbrev law2 := pairLaw.prod wiener

def band (L x z c S T : ℝ) (v : Ends) (A B : ℝ) : Set (Pair × Local.Path) :=
  Prod.map Prod.fst id ⁻¹' side false L x z c S v.1 A B ∪
  Prod.map Prod.snd id ⁻¹' side true L x z c T v.2 A B

def middle (L x z H c S T : ℝ) (v : Ends) :=
  joint L x (z-H/L) (2*H) (bridges H c S T v)

def bandProbability (L x z c S T : ℝ) (v : Ends) (B : ℝ) :=
  law2.real (band L x z c S T v 0 B)

variable {L x z H c S T A B k : ℝ} {v : Ends}

theorem band_bound (h : Ready L x) (hz : S ≤ L*z) (hs : 0 ≤ S)
    (ha : 1 ≤ A) (hb : 2 ≤ B) (hk : 0 < k) (hc : 12*k ≤ c) (hv : ‖v‖ ≤ B) :
    law2.real (band L x z c S T v A B) ≤
      factor k * rare x * (12*(1/√A + 1/√B)) := by
  have hp := zero_lt_one.trans_le h.pos
  have hz' : 0 ≤ z := nonneg_of_mul_nonneg_right (hs.trans hz) hp
  rw [Prod.norm_def,max_le_iff] at hv
  have h₁ : MeasurePreserving (Prod.map Prod.fst id) law2 (law.prod wiener) :=
    measurePreserving_fst.prod (MeasurePreserving.id wiener)
  have h₂ : MeasurePreserving (Prod.map Prod.snd id) law2 (law.prod wiener) :=
    measurePreserving_snd.prod (MeasurePreserving.id wiener)
  unfold band
  refine (measureReal_union_le _ _).trans ?_
  simp only [measureReal_def,h₁.measure_preimage (side_meas ..).nullMeasurableSet,
    h₂.measure_preimage (side_meas ..).nullMeasurableSet]
  have hleft : ∀ j ∈ Icc A (S-B), 0 ≤ start false z L j := by
    intro j hj
    exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith [hj.2]))
  have hright : ∀ j ∈ Icc A (T-B), 0 ≤ start true z L j := by
    intro j hj
    exact add_nonneg hz' (div_nonneg (by linarith [hj.1]) hp.le)
  refine (add_le_add (away h false hleft ha hb hk hc hv.1)
    (away h true hright ha hb hk hc hv.2)).trans_eq ?_
  ring

theorem left_value (X : Pair) {t : ℝ} (ht : t ≤ H) :
    bridges H c S T v X t = c * ray X.1 (ScanPin.slope S v.1 X.1) (H-t) := by
  change field H ((X,c,slopes S T v X),t) = _
  simp [field,slopes,max_eq_left (sub_nonneg.mpr ht),max_eq_right (sub_nonpos.mpr ht),
    ray,sample,incr,radius,ScanRadial.sq]

theorem right_value (X : Pair) {t : ℝ} (ht : H ≤ t) :
    bridges H c S T v X t = c * ray X.2 (ScanPin.slope T v.2 X.2) (t-H) := by
  change field H ((X,c,slopes S T v X),t) = _
  simp [field,slopes,max_eq_left (sub_nonneg.mpr ht),max_eq_right (sub_nonpos.mpr ht),
    ray,sample,incr,radius,ScanRadial.sq]

theorem central_sub (hs : H ≤ S-B) (ht : H ≤ T-B) :
    middle L x z H c S T v ⊆ band L x z c S T v 0 B := by
  rintro p ⟨t,⟨ht₁,ht₂⟩,d,hd,he⟩
  rcases le_total t H with h|h
  · left
    refine ⟨H-t,⟨by linarith,by linarith⟩,d,hd,?_⟩
    rw [left_value p.1 h] at he
    have eq : z-H/L+t/L = z+orient false (H-t)/L := by simp [orient]; ring
    rw [eq] at he
    exact he
  right
  refine ⟨t-H,⟨by linarith,by linarith⟩,d,hd,?_⟩
  rw [right_value p.1 h] at he
  have eq : z-H/L+t/L = z+orient true (t-H)/L := by simp [orient]; ring
  rw [eq] at he
  exact he

theorem sub_union :
    band L x z c S T v 0 B ⊆ middle L x z H c S T v ∪ band L x z c S T v H B := by
  rintro p (⟨u,⟨hu,hu'⟩,d,hd,he⟩|⟨u,⟨hu,hu'⟩,d,hd,he⟩)
  · rcases le_total H u with h|h
    · exact Or.inr (Or.inl ⟨u,⟨h,hu'⟩,d,hd,he⟩)
    left
    refine ⟨H-u,⟨by linarith,by linarith⟩,d,hd,?_⟩
    rw [left_value p.1 (by linarith : H-u ≤ H),sub_sub_cancel,
      show z-H/L+(H-u)/L = z+orient false u/L by simp [orient]; ring]
    exact he
  rcases le_total H u with h|h
  · exact Or.inr (Or.inr ⟨u,⟨h,hu'⟩,d,hd,he⟩)
  left
  refine ⟨u+H,⟨by linarith,by linarith⟩,d,hd,?_⟩
  rw [right_value p.1 (by linarith : H ≤ u+H),add_sub_cancel_right,
    show z-H/L+(u+H)/L = z+orient true u/L by simp [orient]; ring]
  exact he


theorem high (h : Ready L x) (hz : S ≤ L*z) (hs : 0 ≤ S)
    (ha : 1 ≤ H) (hb : 2 ≤ B) (hh : H ≤ B)
    (hk : 0 < k) (hc : 12*k ≤ c) (hv : ‖v‖ ≤ B) :
    bandProbability L x z c S T v B / rare x ≤
      probability L x (z-H/L) H c S T v / rare x + 24*factor k/√H := by
  have hx : 0 < rare x := exp_pos _
  have hf := factor_pos hk
  have he := band_bound (T := T) h hz hs ha hb hk hc hv
  have hm : law2.real (band L x z c S T v 0 B) ≤
      law2.real (middle L x z H c S T v) + law2.real (band L x z c S T v H B) :=
    (measureReal_mono sub_union).trans (measureReal_union_le _ _)
  refine (div_le_div_of_nonneg_right hm hx.le).trans ?_
  rw [add_div]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right he hx.le).trans ?_)
  have hr := one_div_le_one_div_of_le (sqrt_pos.mpr (zero_lt_one.trans_le ha)) (sqrt_le_sqrt hh)
  rw [mul_right_comm, mul_div_cancel_right₀ _ hx.ne']
  nlinarith [mul_le_mul_of_nonneg_left hr hf.le, show 24*factor k/√H =
    24*(factor k*(1/√H)) by ring]

section Limits
variable {L x z S T C B : ℕ → ℝ} {v : ℕ → Ends}

structure Interior (L z S T : ℕ → ℝ) (v : ℕ → Ends) : Prop where
  left : Tendsto S atTop atTop
  right : Tendsto T atTop atTop
  room : ∀ᶠ n in atTop, S n ≤ L n*z n
  slope_left : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0)
  slope_right : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)

theorem centre (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hH : 0 < H) :
    Tendsto (fun n => probability (L n) (x n) (z n-H/L n) H (C n) (S n) (T n)
      (v n) / rare (x n)) atTop (𝓝 (coefficient H c)) := by
  refine compact_bridge hL hx hs ?_ hH hc hC i.left i.right i.slope_left i.slope_right
  filter_upwards [i.room,i.left.eventually (eventually_ge_atTop H),
    hL.eventually (eventually_gt_atTop 0)] with n hn hn' hp
  exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))

/-- Lower bound whenever the centre is well inside the scanned region.
B may be identically zero here. -/
theorem lower (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (hl : Tendsto (fun n => S n-B n) atTop atTop)
    (hr : Tendsto (fun n => T n-B n) atTop atTop) {a : ℝ} (ha : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, a < bandProbability (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) /
      rare (x n) := by
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop 0).and
    ((coefficient_limit hc).eventually (lt_mem_nhds ha))).exists
  filter_upwards [hl.eventually (eventually_ge_atTop H),
    hr.eventually (eventually_ge_atTop H),
    (centre i hL hx hs hc hC hH).eventually (lt_mem_nhds h)] with n hl' hr' hn
  exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right
    (measureReal_mono (central_sub hl' hr') (measure_ne_top law2 _)) (exp_pos _).le)

/-- The upper bound needs a growing trim but allows the centre outside it. -/
theorem upper (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ B n)
    {b : ℝ} (hb' : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, bandProbability (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) /
      rare (x n) < b := by
  let k := c/24
  have hk : 0 < k := by unfold k; positivity
  have hk' : 12*k < c := by unfold k; linarith
  have hr := (coefficient_limit hc).add
    ((tendsto_const_nhds (x := 24*factor k)).div_atTop tendsto_sqrt_atTop)
  rw [add_zero] at hr
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop 1).and (hr.eventually (gt_mem_nhds hb'))).exists
  have hm := (centre i hL hx hs hc hC (zero_lt_one.trans_le hH)).add_const (24*factor k/√H)
  filter_upwards [i.room,i.left.eventually (eventually_ge_atTop 0),ready hL hs,
    hb.eventually (eventually_ge_atTop 2),hb.eventually (eventually_ge_atTop H),
    hC.eventually (lt_mem_nhds hk'),hv,hm.eventually (gt_mem_nhds h)]
    with n hz h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact lt_of_le_of_lt (high h₂ hz h₁ hH h₃ h₄ hk h₅.le h₆) h₇

/-- Sharp probability on the entire trimmed core for the pinned radial model. -/
theorem trimmed_limit (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ B n)
    (hl : Tendsto (fun n => S n-B n) atTop atTop)
    (hr : Tendsto (fun n => T n-B n) atTop atTop) :
    Tendsto (fun n => bandProbability (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) /
      rare (x n)) atTop (𝓝 (16*cStar/c^2)) :=
  tendsto_order.mpr ⟨fun _ ha => lower i hL hx hs hc hC hl hr ha,
    fun _ ha => upper i hL hx hs hc hC hb hv ha⟩

end Limits
end OracleCount.Penalised.Extreme.Fast.ScanTrim
