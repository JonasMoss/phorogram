module
public import HistogramAIC.LikelihoodSchedule
import Mathlib.Tactic

/-! The costs of splitting the trial and scanning the blocks.
See oracle/notes/likelihood-count.md, "A common grid across counts in Lean". -/
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair

variable {n j : ℕ} {d W ρ : ℝ}

def overhead (n j : ℕ) (d ρ : ℝ) :=
  let K := 2*trialCap n d
  let E := perBlock n K (blockCap n j) j (window d) ρ
  5*j*cost n K + ↑(j+1:ℕ)*(2*E)

theorem Geometry.bin_costs (g : Geometry n j d) (hl : 508 ≤ log n)
    (hr : 0 ≤ ρ) (hu : ρ ≤ d) :
    let K := 2*trialCap n d
    cost n K ≤ 100000*n*d^3 ∧ tilted n K ρ ≤ 100000*n*d^3 := by
  intro K
  have hd := g.pos
  have hn : 0 < n := by linarith [g.sample]
  have hp := scanLevel_pos hn
  have hj : scanLevel n ≤ 100*n*d^3 := by
    unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [g.cube,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 507)]
  have hk : (K:ℝ) ≤ 10*n*d := by
    unfold K
    push_cast
    linarith [g.cap_bounds.2]
  have hs := sq_sqrt hp.le
  have ht := sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)
  have he : err K (scanLevel n) ≤ 12*n*d := by
    unfold err
    linarith [g.dense,g.many,sq_nonneg (√(scanLevel n)-√(K:ℝ))]
  have hs0 : 0 ≤ spanBound n K (scanLevel n) := by unfold spanBound err; positivity
  have hs1 : spanBound n K (scanLevel n) ≤ 44*d := by
    unfold spanBound
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he' : err K (scanLevel n)*d ≤ 220*n*d^3 := by
    have hsq : 2*√(scanLevel n)*√(K:ℝ)*d ≤ scanLevel n + K*d^2 := by
      linarith [sq_nonneg (√(scanLevel n)-√(K:ℝ)*d),congrArg (fun x : ℝ => x*d^2) ht]
    unfold err
    linarith [g.cube,g.small,mul_le_mul_of_nonneg_left g.small hp.le,
      mul_le_mul_of_nonneg_right hk (sq_nonneg d)]
  have h3 : (n:ℝ)*spanBound n K (scanLevel n)^3 ≤ n*(44*d)^3 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ err K (scanLevel n) by unfold err; positivity)
  have h5 : slope n ρ*spanBound n K (scanLevel n) ≤ n*d^2/96*(44*d) := by
    unfold slope
    gcongr
  unfold tilted cost rewardBound
  constructor <;> linarith [show 0 ≤ (n:ℝ)*d^3 by positivity]

def relative (n : ℕ) (W : ℝ) :=
  10*W*(H n / (n:ℝ)^(2/25:ℝ) + H n^2/root n) + 5*W/H n

theorem relative_zero (W : ℝ) : Tendsto (fun n => relative n W) atTop (𝓝 0) := by
  have hp : (0:ℝ) < 2/25 := by norm_num
  have ht : Tendsto (fun n : ℕ => H n / (n:ℝ)^(2/25:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_rpow_atTop hp)).add
      (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
    simpa only [Function.comp_def,Pi.add_apply,← add_div,H,zero_add] using
      h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [relative,zero_add,mul_zero] using
    ((ht.add small_logs).const_mul (10*W)).add (scales.1.const_div_atTop (5*W))

private theorem root_exp (hn : 0 < n) : (n:ℝ)*exp (-center n) = root n := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [root,rpow_def_of_pos hp,center]
  conv_lhs => lhs; rw [← exp_log hp]
  rw [← exp_add]
  congr 1
  ring

private theorem Geometry.block_count (g : Geometry n j d) :
    (↑(j+1:ℕ):ℝ)*blockCap n j ≤ 5*n := by
  have hp : 0 < width j := by unfold width; positivity
  have he : (↑(j+1:ℕ):ℝ)*width j = 1 := by
    unfold width
    push_cast
    field_simp
  have hn : 1 ≤ (n:ℝ)*width j := by
    linarith [g.many,mul_le_mul_of_nonneg_left g.wide (Nat.cast_nonneg n)]
  have hu : (blockCap n j:ℝ) ≤ 5*n*width j := by
    unfold blockCap
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*n*width j)]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq (by
    linear_combination 5*(n:ℝ)*he)

/-- The total number of allowed exceptional pairs, in units of 1/d. -/
theorem Geometry.pair_fraction (g : Geometry n (joins n) (cell n W)) (hW : 1 ≤ W)
    (hf : 1 ≤ factor n) :
    let j := joins n
    (↑(j+1:ℕ):ℝ)*cell n W*((allowance n (blockCap n j):ℝ)+2) ≤ relative n W := by
  intro j
  have hn : 0 < n := by linarith [g.sample]
  have h0 : 0 < W := by linarith
  have hr : 0 < root n := by unfold root; positivity
  have hp : 0 < factor n := by linarith
  have hs : 0 < scale n := div_pos hr hp
  have hh := scale_ge hn
  have hH : 0 < H n := by linarith
  have hF : factor n ≤ H n := by
    have h1 := le_self_pow₀ hf (by norm_num : (3:ℕ) ≠ 0)
    rw [Grid.factor_cube] at h1
    unfold H at *
    linarith
  have hd := g.pos
  have he : cell n W * root n = W*factor n := by
    unfold cell scale
    field_simp
  have hJ : (j:ℝ)*cell n W ≤ W / (n:ℝ)^(2/25:ℝ) := by
    have hu : (j:ℝ) ≤ scale n / (n:ℝ)^(2/25:ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_right hu hd.le).trans_eq (by unfold cell; field_simp)
  have hA : (↑(j+1:ℕ):ℝ)*cell n W*(10*H n) ≤
      10*W*(H n / (n:ℝ)^(2/25:ℝ) + H n^2/root n) := by
    have h1 : cell n W ≤ W*H n/root n := by
      rw [le_div_iff₀ hr,he]
      gcongr
    push_cast
    rw [add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add hJ h1) (by positivity : 0 ≤ 10*H n)).trans_eq (by ring)
  have hB : (↑(j+1:ℕ):ℝ)*cell n W*((blockCap n j:ℝ)*exp (-center n)/(H n)^2) ≤
      5*W/H n := by
    calc
      _ = (↑(j+1:ℕ)*blockCap n j:ℝ)*exp (-center n)*cell n W/(H n)^2 := by ring
      _ ≤ 5*n*exp (-center n)*cell n W/(H n)^2 := by
        have hu : (↑(j+1:ℕ):ℝ)*blockCap n j ≤ 5*n := g.block_count
        gcongr
      _ = 5*W*factor n/(H n)^2 := by rw [mul_assoc 5,root_exp hn]; linear_combination 5/(H n)^2*he
      _ ≤ 5*W*H n/(H n)^2 := by gcongr
      _ = _ := by field_simp
  refine le_trans (mul_le_mul_of_nonneg_left (show (allowance n (blockCap n j):ℝ)+2 ≤
    10*H n + blockCap n j*exp (-center n)/(H n)^2 by linarith [allowance_le hn (blockCap n j)])
    (mul_nonneg (Nat.cast_nonneg _) hd.le)) ?_
  rw [mul_add]
  exact add_le_add hA hB

def relativeCost (n : ℕ) (W : ℝ) :=
  131072/√(√(log n)) + 900000*relative n W

theorem relativeCost_zero (W : ℝ) : Tendsto (fun n => relativeCost n W) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hl)).const_div_atTop (131072:ℝ)
  simpa only [Function.comp_def,relativeCost,mul_zero,zero_add] using
    hs.add ((relative_zero W).const_mul 900000)

theorem Geometry.overhead_le (g : Geometry n (joins n) (cell n W)) (hW : 1 ≤ W)
    (hf : 1 ≤ factor n) (hl : 508 ≤ log n) (hr : 0 ≤ ρ) (hu : ρ ≤ cell n W) :
    overhead n (joins n) (cell n W) ρ ≤ relativeCost n W * (n*(cell n W)^2) := by
  let j := joins n
  let J : ℝ := ↑(j+1:ℕ)
  let d := cell n W
  let K := 2*trialCap n d
  let m : ℝ := allowance n (blockCap n j)
  have hd : 0 < d := g.pos
  have hj : 0 < J := by unfold J; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hh : 0 < log n := by linarith
  have hw : 0 ≤ window d := by unfold window; positivity
  have hb : 2*budget n (window d) ≤ 131072/√(√(log n)) * (n*d^2) := by
    unfold budget
    have h : window d ≤ 256*d := g.window_bounds.2.1
    calc
      _ ≤ 2*(n*(256*d)^2/√(√(log n))) := by gcongr
      _ = _ := by ring
  have eq : overhead n j d ρ = 2*budget n (window d) +
      (5*j*cost n K + 4*J*(m+2)*tilted n K ρ) := by
    change 5*j*cost n K + J*(2*(budget n (window d)/J + 2*tilted n K ρ*(m+2))) = _
    field_simp
    ring
  have hjm : (j:ℝ) ≤ J*(m+2) := by
    have h1 : J = (j:ℝ)+1 := by simp [J]
    linarith [mul_nonneg hj.le hm]
  have ha : J*d*(m+2) ≤ relative n W := g.pair_fraction hW hf
  obtain ⟨hc,ht⟩ := g.bin_costs hl hr hu
  change cost n K ≤ 100000*n*d^3 at hc
  change tilted n K ρ ≤ 100000*n*d^3 at ht
  rw [eq,relativeCost,add_mul]
  apply add_le_add hb
  calc
    _ ≤ 5*(J*(m+2))*(100000*n*d^3) + 4*J*(m+2)*(100000*n*d^3) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 5*(j:ℝ))).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      · exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 900000*(J*d*(m+2))*(n*d^2) := by ring
    _ ≤ _ := by gcongr

theorem overhead_small (hW : 1 ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ cell n W →
      overhead n (joins n) (cell n W) ρ ≤ ε*(n*(cell n W)^2) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [geometry hW,scales.2.1.eventually_ge_atTop 1,hl.eventually_ge_atTop 508,
    (relativeCost_zero W).eventually (gt_mem_nhds hε)] with n g hf hl he
  intro ρ hr hu
  exact (g.overhead_le hW hf hl hr hu).trans
    (mul_le_mul_of_nonneg_right (le_of_lt he) (by positivity))

theorem price_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, price n ≤ center n/2 + ε*center n := by
  have h := (isLittleO_log_id_atTop.bound (show (0:ℝ) < ε/28 by positivity))
  filter_upwards [scales.1.eventually h,scales.1.eventually_ge_atTop (112/ε),
    scales.1.eventually_ge_atTop 8,eventually_gt_atTop 0] with n hn h1 h2 hn'
  change ‖log (H n)‖ ≤ ε/28 * ‖H n‖ at hn
  rw [norm_of_nonneg (by linarith : 0 ≤ H n)] at hn
  have hb := (le_abs_self (log (H n))).trans hn
  rw [div_le_iff₀ hε] at h1
  have hc : H n/2 ≤ center n := by unfold center H at *; linarith
  linarith [(price_bounds hn').2,mul_le_mul_of_nonneg_left hc hε.le]

theorem slope_eq {M : ℝ} (hn : 1 < n) (hM : 0 < M) :
    slope n (1/(2*M*scale n)) = scale n * center n / (384*M^2) := by
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have h := cell_cube hn 1
  unfold cell at h
  rw [one_pow,one_mul] at h
  unfold slope
  rw [← h]
  field_simp
  ring

/-- A trial with at most R times the count scale can be checked at the
reference price, without the scan surcharge or the split costs. -/
theorem reference_bracket {c M R γ : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    (hW : 1 ≤ W) (hw : 4 ≤ W*c) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγR : 4*γ*R ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Sample n, Ready X W →
      let j := joins n
      let d := cell n W
      let K := trialCap n d
      let N := blockCap n j
      let ρ := 1/(2*M*scale n)
      let p := bottom n ρ γ
      let P := topPrice n K p
      let B := winnerCap n K N j d p
      ∀ {k : ℕ} {v : ℝ}, Seg X (cap X K) (gain X) 0 1 k v →
        (k:ℝ) ≤ R*scale n →
        -(scale n*center n)/(6144*M^2) ≤ v - center n/2*k →
        ∀ T : ℝ, c*scale n ≤ T → T ≤ M*scale n →
          (menu X (2*K) (Segment.start (m:=j)) stop).Bracket (priceGrid n p P) T B (spacing n) := by
  have hM := hc.trans_le hcM
  have hW0 : 0 < W := by linarith
  filter_upwards [overhead_small hW (by positivity : 0 < 1/(3072*M^2*W^2)),
    price_small (by positivity : 0 < 1/(6144*M^2*R)),eventually_gt_atTop 1] with n ho hp hn
  intro X ready j d K N ρ p P B k v path hk hv
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have hb : 0 < slope n ρ := by unfold slope; positivity
  have hx : 0 < center n := by unfold center; positivity
  have hr' : ρ ≤ d := by
    unfold ρ d cell
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ W*(2*M) by nlinarith) hs.le]
  have hcost : overhead n j d ρ ≤ slope n ρ/8 := by
    apply (ho ρ hr.le hr').trans_eq
    unfold ρ slope cell
    field_simp
    ring
  have hbase : -(slope n ρ)/16 ≤ v - center n/2*k := by
    have he : -(slope n ρ)/16 = -(scale n*center n)/(6144*M^2) := by
      rw [slope_eq hn hM]
      ring
    rwa [he]
  have hprice : (price n - center n/2)*k ≤ slope n ρ/16 := by
    have hu := sub_le_iff_le_add.mpr (by rw [add_comm]; exact hp :
      price n ≤ 1/(6144*M^2*R)*center n + center n/2)
    apply (mul_le_mul hu hk (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [slope_eq hn hM]
    field_simp
    ring
  have htilt : γ*(slope n ρ*ρ)*k ≤ slope n ρ/8 := by
    apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ γ*(slope n ρ*ρ))).trans
    have ht : γ*ρ*(R*scale n) ≤ 1/8 := by
      unfold ρ
      field_simp
      linarith
    linarith [mul_le_mul_of_nonneg_left ht hb.le]
  apply ready.common_bracket hc hcM hw hγ hγ' path
  change overhead n j d ρ - slope n ρ/2 < v - bottom n ρ γ*k
  unfold bottom
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair
