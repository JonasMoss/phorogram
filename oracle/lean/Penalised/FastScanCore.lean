module
public import Penalised.FastScanTrim
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! The actual trimmed set of starts, including minima outside the trim. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCore
open Filter Topology MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanLocal
open ScanRadial ScanBessel ScanPin ScanTail ScanTrim OracleCount.Penalised.Local

/-- In scaled coordinates the entire core runs from -S to T relative to
the minimum. Trim B from each end before scanning. -/
def hits (L x z c S T : ℝ) (v : Ends) (B : ℝ) : Set (Pair × Local.Path) :=
  {p | ∃ t ∈ Icc (B-S) (T-B), ∃ d ∈ Icc (width L) (1/L^6),
    threshold L x (bridges 0 c S T v p.1 t) <
      (p.2 (z+t/L+d) - p.2 (z+t/L))^2/d}

def prob (L x z c S T : ℝ) (v : Ends) (B : ℝ) := law2.real (hits L x z c S T v B)

theorem hits_meas (L x z c S T : ℝ) (v : Ends) (B : ℝ) :
    MeasurableSet (hits L x z c S T v B) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro p ⟨t,ht,d,hd,he⟩
  refine ⟨{p : Pair × Local.Path | threshold L x (bridges 0 c S T v p.1 t) <
      (p.2 (z+t/L+d) - p.2 (z+t/L))^2/d},fun p hp => ⟨t,ht,d,hd,hp⟩,
    isOpen_lt ?_ (by fun_prop),he⟩
  have hc : Continuous (bridges 0 c S T v) := by
    apply (offset 0).continuous.comp
    unfold slopes ScanPin.slope sample ScanBessel.incr
    fun_prop
  unfold threshold
  fun_prop

variable {L x z S T B c A : ℝ} {v : Ends}

theorem sub_band (h : ∀ t ∈ Icc (B-S) (T-B), A ≤ |t|) :
    hits L x z c S T v B ⊆ band L x z c S T v A B := by
  rintro p ⟨t,ht,d,hd,he⟩
  have ht' := h t ht
  rcases le_total t 0 with hn|hn
  · left
    rw [abs_of_nonpos hn] at ht'
    refine ⟨-t,⟨ht',by linarith [ht.1]⟩,d,hd,?_⟩
    rw [left_value _ hn,zero_sub] at he
    simp only [ScanSum.orient, Bool.false_eq_true, ↓reduceIte, neg_neg]
    exact he
  right
  rw [abs_of_nonneg hn] at ht'
  refine ⟨t,⟨ht',ht.2⟩,d,hd,?_⟩
  rw [right_value _ hn,sub_zero] at he
  exact he

theorem inside (hs : B ≤ S) (ht : B ≤ T) :
    prob L x z c S T v B = bandProbability L x z c S T v B := by
  suffices he : hits L x z c S T v B = band L x z c S T v 0 B by
    rw [prob,he]; rfl
  refine Subset.antisymm (sub_band fun _ _ => abs_nonneg _) ?_
  rintro p (⟨u,⟨hu,hu'⟩,d,hd,he⟩|⟨u,⟨hu,hu'⟩,d,hd,he⟩)
  · refine ⟨-u,⟨by linarith,by linarith⟩,d,hd,?_⟩
    rw [left_value _ (neg_nonpos.mpr hu),zero_sub,neg_neg]
    exact he
  refine ⟨u,⟨by linarith,hu'⟩,d,hd,?_⟩
  rw [right_value _ hu,sub_zero]
  exact he

section Limits
variable {L x z S T B C : ℕ → ℝ} {v : ℕ → Ends}

theorem edge (hL : Tendsto L atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hz : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ L n*z n)
    (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ B n)
    (he : ∀ᶠ n in atTop, S n ≤ B n/2 ∨ T n ≤ B n/2) :
    Tendsto (fun n => prob (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) /
      rare (x n)) atTop (𝓝 0) := by
  let k := c/24
  have hk : 0 < k := by unfold k; positivity
  have hm : 12*k < c := by unfold k; linarith
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp (hb.atTop_div_const (by norm_num : (0:ℝ)<2)))
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp hb)
  have ht := ((h₁.add h₂).const_mul 12).const_mul (factor k)
  rw [add_zero,mul_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => div_nonneg measureReal_nonneg (exp_pos _).le) ?_
  filter_upwards [ready hL hs,hC.eventually (lt_mem_nhds hm),
    hb.eventually (eventually_ge_atTop 2),hz,hv,he] with n hn hc' hb' hz' hv' he'
  have hp : 0 < rare (x n) := exp_pos _
  have ha : ∀ t ∈ Icc (B n-S n) (T n-B n), B n/2 ≤ |t| := by
    rintro t ⟨h₁',h₂'⟩
    rcases he' with h|h
    · exact (show B n/2 ≤ t by linarith).trans (le_abs_self _)
    exact (show B n/2 ≤ -t by linarith).trans (neg_le_abs _)
  refine (div_le_div_of_nonneg_right ((measureReal_mono (sub_band ha) (measure_ne_top law2 _)).trans
    (band_bound hn hz'.2 hz'.1 (by linarith : 1 ≤ B n/2) hb' hk hc'.le hv')) hp.le).trans_eq ?_
  rw [mul_right_comm, mul_div_cancel_right₀ _ hp.ne']
  rfl

theorem full_limit (i : Interior L z S T v) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ B n)
    (hl : Tendsto (fun n => S n-B n) atTop atTop)
    (hr : Tendsto (fun n => T n-B n) atTop atTop) :
    Tendsto (fun n => prob (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) /
      rare (x n)) atTop (𝓝 (16*cStar/c^2)) := by
  refine (trimmed_limit i hL hx hs hc hC hb hv hl hr).congr' ?_
  filter_upwards [hl.eventually (eventually_ge_atTop 0),
    hr.eventually (eventually_ge_atTop 0)] with n hn hn'
  rw [inside (sub_nonneg.mp hn) (sub_nonneg.mp hn')]


theorem ends_small (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ‖v n‖ ≤ B n := by
  filter_upwards [hb.eventually (eventually_gt_atTop 0),
    hv.eventually (gt_mem_nhds zero_lt_one)] with n hn ht
  exact ((div_lt_one hn).mp ht).le

theorem interior_of_half (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, S n ≤ L n*z n)
    (hm : ∀ᶠ n in atTop, B n/2 ≤ S n ∧ B n/2 ≤ T n) : Interior L z S T v := by
  have ht := hb.atTop_div_const (by norm_num : (0:ℝ)<2)
  have aux (F : ℕ → ℝ) (w : ℕ → Triple) (hw : ∀ n, ‖w n‖ ≤ ‖v n‖)
      (hf : ∀ᶠ n in atTop, B n/2 ≤ F n) :
      Tendsto (fun n => (F n)⁻¹ • w n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hv.const_mul 2
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hf,hb.eventually (eventually_gt_atTop 0)] with n hn hp
    have hp' : 0 < F n := by linarith
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp'.le),inv_mul_eq_div,← mul_div_assoc,
      div_le_div_iff₀ hp' hp]
    nlinarith [hw n,norm_nonneg (v n)]
  have hs := hm.mono fun _ h => h.1
  have hr := hm.mono fun _ h => h.2
  exact ⟨tendsto_atTop_mono' _ hs ht,tendsto_atTop_mono' _ hr ht,hz,
    aux _ _ (fun n => norm_fst_le (v n)) hs,aux _ _ (fun n => norm_snd_le (v n)) hr⟩

/-- No restriction on the location of the minimum relative to the trim. -/
theorem all_positions (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hz : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ L n*z n)
    (hv : Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0))
    {b : ℝ} (hb' : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, prob (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) / rare (x n) < b := by
  by_contra h
  obtain ⟨ns,hns,hn⟩ := subseq_forall_of_frequently (p := fun n =>
    ¬prob (L n) (x n) (z n) (C n) (S n) (T n) (v n) (B n) / rare (x n) < b)
    tendsto_id (not_eventually.mp h)
  by_cases he : ∃ᶠ n in atTop, S (ns n) ≤ B (ns n)/2 ∨ T (ns n) ≤ B (ns n)/2
  · obtain ⟨ms,hms,hm⟩ := subseq_forall_of_frequently (p := fun n =>
      S n ≤ B n/2 ∨ T n ≤ B n/2) hns he
    have ht := edge (v := v ∘ ns ∘ ms) (T := T ∘ ns ∘ ms) (z := z ∘ ns ∘ ms)
      (S := S ∘ ns ∘ ms) (x := x ∘ ns ∘ ms) (hL.comp hms) (hs.comp hms)
      hc (hC.comp hms) (hb.comp hms) (hms.eventually hz)
      (hms.eventually (ends_small hb hv)) (Eventually.of_forall hm)
    have hp : 0 < b := lt_trans (by unfold cStar; positivity) hb'
    obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds hp)).exists
    exact hn (ms n) hn'
  have hi := interior_of_half (S := S ∘ ns) (T := T ∘ ns) (v := v ∘ ns)
    (L := L ∘ ns) (z := z ∘ ns) (hb.comp hns) (hv.comp hns)
    (hns.eventually (hz.mono fun _ h => h.2)) (by
      filter_upwards [not_frequently.mp he] with n hn'
      exact ⟨(lt_of_not_ge fun h => hn' (.inl h)).le,
        (lt_of_not_ge fun h => hn' (.inr h)).le⟩)
  obtain ⟨n,hg⟩ := (ScanTrim.upper hi (hL.comp hns) (hx.comp hns) (hs.comp hns) hc
    (hC.comp hns) (hb.comp hns) (hns.eventually (ends_small hb hv)) hb').exists
  apply hn n
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono ?_ (measure_ne_top law2 _))
    (exp_pos _).le) hg
  exact sub_band fun _ _ => abs_nonneg _

theorem price {p : ℕ → ℝ} {s a r : ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (ha : 0 < a) (hr : 0 < r) (h : a^2*r^3 = 6)
    (hC : Tendsto C atTop (𝓝 (2*a*r))) (hb : Tendsto B atTop atTop)
    (hz : ∀ᶠ n in atTop, S n ≤ L n*z n)
    (hv : Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0))
    (hl : Tendsto (fun n => S n-B n) atTop atTop)
    (ht : Tendsto (fun n => T n-B n) atTop atTop) :
    Tendsto (fun n => L n * prob (L n) (2*log (L n)+p n) (z n) (C n) (S n) (T n)
      (v n) (B n)) atTop (𝓝 (rare s * (r/(3*√(2*π))))) := by
  obtain ⟨hx,hs⟩ := price_shift hL hp
  have i := interior_of_half (T := T) hb hv hz (by
    filter_upwards [hl.eventually (eventually_ge_atTop 0),
      ht.eventually (eventually_ge_atTop 0),hb.eventually (eventually_ge_atTop 0)]
      with n h₁ h₂ h₃
    constructor <;> linarith)
  have h₁ := full_limit i hL hx hs (by positivity : 0 < 2*a*r) hC hb (ends_small hb hv) hl ht
  rw [← mark_coefficient ha hr h,both_sides (by positivity)]
  exact price_scale hL hp h₁

end Limits
end OracleCount.Penalised.Extreme.Fast.ScanCore
