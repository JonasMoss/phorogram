module
public import Penalised.FastScanSteps
import Mathlib.Tactic

/-! Squared increments in a compact start interval with a moving duration cap.
Times are measured in units of the minimum duration. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCapped
open Filter Topology MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanSteps
open OracleCount.Penalised.Local
open scoped NNReal

/-- Start coordinate t on the macroscopic clock, duration d on the microscopic clock. -/
def event (L x a D t y : ℝ) : Set Path :=
  {W | ∃ d, 1 ≤ d ∧ d ≤ D ∧ threshold L x y <
    (W (a+horizon t L+d) - W (a+horizon t L))^2 / d}

theorem mono (L x a D t : ℝ) : Antitone (event L x a D t) := by
  rintro y z hy W ⟨d,hd,hd',he⟩
  exact ⟨d,hd,hd',lt_of_le_of_lt (add_le_add_right hy _) he⟩

theorem window_open (L x a D s t : ℝ) (g : ℝ → ℝ) :
    IsOpen (window (event L x a D) s t g) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro W ⟨r,hr,d,hd,hd',he⟩
  exact ⟨{X : Path | threshold L x (g r) <
    (X (a+horizon r L+d) - X (a+horizon r L))^2 / d},
    fun X hx => ⟨r,hr,d,hd,hd',hx⟩, isOpen_lt continuous_const (by fun_prop),he⟩

theorem scan_meas (u a H q : ℝ) : MeasurableSet (scan (hit u) a H q) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro W ⟨s,d,hs,hd,hd',he⟩
  exact ⟨hit u s d, fun X hx => ⟨s,d,hs,hd,hd',hx⟩,
    isOpen_lt continuous_const (by fun_prop),he⟩

variable {a H u s t L x D y d : ℝ}

theorem stationary (ha : 0 ≤ a) :
    wiener.real (scan (hit u) a H 1) = wiener.real (scan (hit u) 0 H 1) := by
  have hm := scaledPath_aemeasurable wiener_brownian ha zero_lt_one
  unfold Measure.real
  conv_rhs => rw [← scaledPath_map wiener_brownian ha zero_lt_one,
    Measure.map_apply_of_aemeasurable hm (scan_meas ..)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [scaledPath_ae wiener_brownian ha zero_lt_one] with W hw
  have aux (s d : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) :
      scaledPath (fun t : ℝ≥0 => fun W : Path => W t) a 1 W ∈ hit u s d ↔
      W ∈ hit u (a+s) d := by
    have ht : 0 ≤ s+d := by linarith
    simp only [hit, mem_ofPred_eq, hw _ ht, hw _ hs, one_mul, Real.sqrt_one,
      div_one, sub_sub_sub_cancel_right, Real.coe_toNNReal _ (add_nonneg ha ht),
      Real.coe_toNNReal _ (add_nonneg ha hs), add_assoc]
  constructor
  · rintro ⟨s,d,h1,h2,h3,h4⟩
    refine ⟨s-a,d,by linarith,h2,by linarith,(aux _ _ (by linarith) h2).mpr ?_⟩
    rwa [add_sub_cancel]
  rintro ⟨s,d,h1,h2,h3,h4⟩
  exact ⟨a+s,d,by linarith,h2,by linarith,(aux _ _ h1 h2).mp h4⟩

theorem hit_iff (W : Path) (s : ℝ) {v : ℝ} (hv : 0 ≤ v) (hd : 1 ≤ d) :
    W ∈ hit (√v) s d ↔ v < (W (s+d) - W s)^2 / d := by
  change √v * √d < |W (s+d) - W s| ↔ _
  have hp : 0 < d := by linarith
  rw [lt_div_iff₀ hp,← sq_lt_sq₀ (by positivity : 0 ≤ √v * √d) (abs_nonneg _),
    mul_pow,sq_sqrt hv,sq_sqrt hp.le,sq_abs]

theorem lower (hL : 0 < L) (hv : 0 ≤ threshold L x y) (s t a D : ℝ) :
    let F := hit (√(threshold L x y))
    let A := a+horizon s L
    let B := horizon (t-s) L
    wiener.real (scan F A B 1) - wiener.real (scan F A B D) ≤
      wiener.real (flat (event L x a D) s t y) := by
  intro F A B
  rw [sub_le_iff_le_add]
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro W ⟨r,d,hr,hd,hr',he⟩
  by_cases hc : d ≤ D
  · left
    have hp : 0 < L * width L := by unfold width; positivity
    have e : A + B = a + horizon t L := by
      unfold A B horizon
      rw [sub_div]
      ring
    rw [e] at hr'
    have h₁ : s ≤ (r-a)*(L*width L) :=
      (div_le_iff₀ hp).mp (by change a+s/(L*width L) ≤ r at hr; linarith)
    have h₂ : (r-a)*(L*width L) ≤ t := by
      apply (le_div_iff₀ hp).mp
      unfold horizon at hr'
      linarith
    refine ⟨_,⟨h₁,h₂⟩,d,hd,hc,?_⟩
    rw [horizon,mul_div_cancel_right₀ _ hp.ne',add_sub_cancel]
    exact (hit_iff W r hv hd).mp he
  exact Or.inr ⟨r,d,hr,(lt_of_not_ge hc).le,hr',he⟩

theorem upper (hL : 0 < L) (hv : 0 ≤ threshold L x y) (s t a : ℝ) {δ : ℝ}
    (hc : D*(L*width L) ≤ δ) :
    wiener.real (flat (event L x a D) s t y) ≤
      wiener.real (scan (hit (√(threshold L x y))) (a+horizon s L)
        (horizon (t-s+δ) L) 1) := by
  have hp : 0 < L * width L := by unfold width; positivity
  refine measureReal_mono ?_
  rintro W ⟨r,⟨hr,hr'⟩,d,hd,hc',he⟩
  refine ⟨a+horizon r L,d,add_le_add_right (div_le_div_of_nonneg_right hr hp.le) _,
    hd,?_,(hit_iff W _ hv hd).mpr he⟩
  unfold horizon
  rw [add_div,sub_div]
  linarith [div_le_div_of_nonneg_right hr' hp.le,(le_div_iff₀ hp).mpr hc]


section Limits

variable {L x a D : ℕ → ℝ} {J : ℝ}

theorem large (hL : Tendsto L atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (y : ℝ) :
    ∀ᶠ n in atTop, 0 < L n ∧ 4 ≤ threshold (L n) (x n) y := by
  filter_upwards [hL.eventually (eventually_gt_atTop 8),
    (threshold_ratio hL hs y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with n hn ht
  have hp : 0 < L n := by linarith
  exact ⟨hp,by linarith [(lt_div_iff₀ hp).mp ht]⟩

theorem discard (hL : Tendsto L atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) (hD : Tendsto D atTop atTop) (hj : 0 < J) (y : ℝ) :
    Tendsto (fun n => wiener.real (scan (hit (√(threshold (L n) (x n) y)))
      (a n) (horizon J (L n)) (D n)) / rare (x n)) atTop (𝓝 0) := by
  have h := ((kernel_limit hL hs y).const_mul (4*scanConst*J)).div_atTop hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg measureReal_nonneg (exp_pos _).le
  filter_upwards [large hL hs y,ha,hD.eventually (eventually_ge_atTop 1)]
    with n ⟨hp,hv⟩ hn hd
  have hu : 2 ≤ √(threshold (L n) (x n) y) :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  refine (div_le_div_of_nonneg_right (wiener_scan hu _ _ _ hn
    (show 0 < horizon J (L n) by unfold horizon width; positivity) hd)
    (show 0 ≤ rare (x n) from (exp_pos _).le)).trans_eq ?_
  rw [sq_sqrt (by linarith : 0 ≤ threshold (L n) (x n) y)]
  unfold horizon kernel
  ring

theorem interval_law (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) (hD : Tendsto D atTop atTop)
    (hc : Tendsto (fun n => D n*(L n*width (L n))) atTop (𝓝 0)) (J : ℝ) :
    IntervalLaw wiener (fun n => event (L n) (x n) (a n) (D n)) (fun n => rare (x n)) J := by
  refine ⟨fun _ => exp_pos _,fun _ _ => mono ..,
    fun n s t y => (window_open _ _ _ _ _ _ _).measurableSet,?_⟩
  intro s t y hs' ht _
  have hstart : ∀ᶠ n in atTop, 0 ≤ a n + horizon s (L n) := by
    filter_upwards [ha, hL.eventually (eventually_gt_atTop 0)] with n hn hp
    unfold horizon width
    positivity
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro z hz
    have h := (ScanCompact.growing_window hL hx hs (sub_pos.mpr ht) (y := y)).sub
      (discard hL hs hstart hD (sub_pos.mpr ht) y)
    rw [sub_zero] at h
    filter_upwards [large hL hs y,hstart,h.eventually (lt_mem_nhds hz)] with n hn hp h'
    have hle := lower hn.1 (show 0 ≤ threshold (L n) (x n) y by linarith [hn.2])
      s t (a n) (D n)
    dsimp only at hle
    rw [stationary hp] at hle
    have hle' := div_le_div_of_nonneg_right hle (show 0 ≤ rare (x n) from (exp_pos _).le)
    rw [sub_div] at hle'
    exact lt_of_lt_of_le h' hle'
  intro z hz
  have hh : Tendsto (fun δ => cStar * (t-s+δ) * rare y) (𝓝[>] (0:ℝ))
      (𝓝 (cStar * (t-s) * rare y)) := by
    simpa using (show Continuous (fun δ => cStar * (t-s+δ) * rare y) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨δ,hδ,hz'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (hh.eventually (gt_mem_nhds hz))).exists
  change 0 < δ at hδ
  have h := ScanCompact.growing_window hL hx hs (add_pos (sub_pos.mpr ht) hδ) (y := y)
  filter_upwards [large hL hs y,hstart,hc.eventually (gt_mem_nhds hδ),
    h.eventually (gt_mem_nhds hz')] with n hn hp hd h'
  have hle := upper hn.1 (show 0 ≤ threshold (L n) (x n) y by linarith [hn.2])
    s t (a n) hd.le
  rw [stationary hp] at hle
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle
    (show 0 ≤ rare (x n) from (exp_pos _).le)) h'


def cap (L : ℝ) := 1 / (L^6 * width L)

theorem cap_top (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => cap (L n)) atTop atTop := by
  have hex := (Real.tendsto_exp_div_pow_atTop 6).comp
    (hL.atTop_div_const (by norm_num : (0:ℝ)<2))
  refine tendsto_atTop_mono' _ ?_ (hex.atTop_div_const (by norm_num : (0:ℝ)<64))
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
  have hp := zero_lt_one.trans_le hn
  change exp (L n/2)/(L n/2)^6/64 ≤ 1/(L n^6*exp (-L n/2-log (L n)/3))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = exp (L n/2)*exp (-L n/2-log (L n)/3) := by field_simp; ring
    _ ≤ 1 := by rw [← exp_add,exp_le_one_iff];linarith [log_nonneg hn]

theorem cap_small (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => cap (L n)*(L n*width (L n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1/(L n)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hL)
  refine ht.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  have hw : 0 < width (L n) := exp_pos _
  unfold cap
  field_simp

theorem capped_limit (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) (hj : 0 < J)
    {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} (hg : ContinuousOn g (Icc 0 J))
    (hG : TendstoUniformlyOn G g atTop (Icc 0 J)) :
    Tendsto (fun n => wiener.real (window
      (event (L n) (x n) (a n) (cap (L n))) 0 J (G n)) / rare (x n))
      atTop (𝓝 (cStar * ∫ t in (0:ℝ)..J, rare (g t))) :=
  window_limit (interval_law hL hx hs ha (cap_top hL) (cap_small hL) J) hj hg hG

end Limits
end OracleCount.Penalised.Extreme.Fast.ScanCapped
