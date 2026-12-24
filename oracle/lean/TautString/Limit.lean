module

public import TautString.Compare
public import TautString.Symm

/-! # The limit function

`upProb u` is the limit of the probability in the Gaussian model that the right side wins, first
for finer meshes and then for longer windows. It is P(argmax(W(t) - t²) > u) for two-sided Brownian
motion W, see `Chernoff.lean`; here no Brownian motion is needed. That the limits exist follows from
the comparison with the samples from one density (`sample_compare`), which do not depend on the mesh.

* `window_limit`: the limit of the events for the sample, for a fixed window.
* `right_limit`, `left_limit`: the same for large windows, with one function `upProb`.
* `upProb_anti`, `upProb_neg`, `upProb_decay`: properties of the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk MeshExcess

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K K' l n : ℕ} {u : ℝ}

/-! ### One density -/

/-- A decreasing density. -/
def fallDensity (x : ℝ) : ℝ := 3/2 - x

theorem fall_h1 : H1Density fallDensity := by
  have hd (x : ℝ) : HasDerivAt fallDensity (-1) x := (hasDerivAt_id' x).const_sub _
  have hd' : deriv fallDensity = fun _ => -1 := funext fun x => (hd x).deriv
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · have hl : LipschitzWith 1 fallDensity := LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, fallDensity, fallDensity,
        sub_sub_sub_cancel_left, abs_sub_comm]
    exact hl.lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [hd']; exact intervalIntegrable_const
  · unfold fallDensity; linarith [hx.2]
  · unfold fallDensity
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _)]
    simp; norm_num

theorem ext_near (f : ℝ → ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ext f =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using ext_eq (Ioo_subset_Icc_self hy)

theorem fall_falls : ∃ g : ℝ → ℝ, ∃ lam : ℝ, Falls (ext fallDensity) g (1/2) 1 lam := by
  have hx : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hd : HasDerivAt fallDensity (-1) (1/2) := (hasDerivAt_id' _).const_sub _
  refine ⟨_, (4:ℝ)^(1/3:ℝ), fall_h1.dens, hx, hd.congr_of_eventuallyEq (ext_near _ hx), one_pos, ?_,
    by positivity, ?_⟩
  · rw [ext_eq (Ioo_subset_Icc_self hx)]; norm_num [fallDensity]
  · have h4 : ((4:ℝ)^(1/3:ℝ))^3 = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [ext_eq (Ioo_subset_Icc_self hx), h4]
    norm_num [fallDensity]

/-! ### The limit for one window -/

/-- The limit for a fixed window [-K, K]. -/
def winProb (K : ℕ) (u : ℝ) : ℝ := limUnder atTop fun l => cross K l u

/-- The limit for the full line. -/
def upProb (u : ℝ) : ℝ := limUnder atTop fun K => winProb K u

theorem cross_mem (K l : ℕ) (u : ℝ) : cross K l u ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem win_tendsto (hK : 0 < K) (u : ℝ) :
    Tendsto (fun l => cross K l u) atTop (𝓝 (winProb K u)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨g, lam, h⟩ := fall_falls
  obtain ⟨N, hN⟩ := eventually_atTop.mp (sample_compare h hK u (show 0 < ε/3 by positivity))
  refine ⟨N, fun a ha b hb => ?_⟩
  obtain ⟨n, h1, h2⟩ := ((hN a ha).and (hN b hb)).exists
  have h1 := abs_le.mp h1.1
  have h2 := abs_le.mp h2.1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The limit for the sample and a fixed window.** -/
theorem window_limit (h : Falls f g x θ lam) (hK : 0 < K) (u : ℝ) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real {X | RightUp (upCdf X) x (width lam K n)
      (line f x θ lam u n)}) atTop (𝓝 (winProb K u)) ∧
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real {X | LeftUp (upCdf X) x (width lam K n)
      (line f x θ lam u n)}) atTop (𝓝 (1 - winProb K u)) := by
  have key {ε : ℝ} (hε : 0 < ε) := ((sample_compare h hK u (show 0 < ε/3 by positivity)).and
    (Metric.tendsto_nhds.mp (win_tendsto hK u) (ε/3) (by positivity))).exists
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε hε => ?_ <;>
  · obtain ⟨l, h1, h2⟩ := key hε
    filter_upwards [h1] with n h3
    have h4 := abs_le.mp h3.1
    have h5 := abs_le.mp h3.2
    rw [Real.dist_eq, abs_lt] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.1, h2.2, h4.1, h4.2, h5.1, h5.2]

theorem win_mem (hK : 0 < K) (u : ℝ) : winProb K u ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (win_tendsto hK u) (Eventually.of_forall fun l => cross_mem K l u)

theorem win_anti (hK : 0 < K) : Antitone (winProb K) := fun u v h =>
  le_of_tendsto_of_tendsto' (win_tendsto hK v) (win_tendsto hK u) fun l => cross_anti K l h

theorem win_window (hK : 0 < K) (hKK : K ≤ K') (hKu : 4*|u| ≤ K) :
    |winProb K' u - winProb K u| ≤ 2*(tailC/(K:ℝ)^5) := by
  refine le_of_tendsto ((win_tendsto (hK.trans_le hKK) u).sub (win_tendsto hK u)).abs ?_
  filter_upwards [eventually_gt_atTop 0] with l hl using cross_window hK hKK hKu hl

theorem win_neg (hK : 0 < K) (u : ℝ) : winProb K (-u) + winProb K u = 1 := by
  have h1 := (((win_tendsto hK (-u)).add (win_tendsto hK u)).sub_const 1).abs
  have h2 : |winProb K (-u) + winProb K u - 1| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨η, hη, h3⟩ := gap hK u (show 0 < ε/2 by positivity)
    refine le_of_tendsto h1 ?_
    filter_upwards [h3] with l h4
    linarith [cross_symm K l u hη, h4.1, h4.2]
  linarith [abs_nonpos_iff.mp h2]

/-! ### The limit for long windows -/

theorem tail_tendsto : Tendsto (fun K : ℕ => 2*(tailC/(K:ℝ)^5)) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => (K:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  simpa using (h.const_div_atTop tailC).const_mul 2

theorem up_tendsto (u : ℝ) : Tendsto (fun K => winProb K u) atTop (𝓝 (upProb u)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨N, h1, h2, h3⟩ := ((tail_tendsto.eventually_lt_const hε).and
    ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*|u|)))).exists
  exact ⟨N, fun n hn => (win_window h2 hn h3).trans_lt h1⟩

theorem up_window (hK : 0 < K) (hKu : 4*|u| ≤ K) :
    |upProb u - winProb K u| ≤ 2*(tailC/(K:ℝ)^5) := by
  refine le_of_tendsto ((up_tendsto u).sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop K] with K' h using win_window hK h hKu

theorem upProb_mem (u : ℝ) : upProb u ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (up_tendsto u) (by
    filter_upwards [eventually_gt_atTop 0] with K hK using win_mem hK u)

/-- The limit function is nonincreasing. -/
theorem upProb_anti : Antitone upProb := fun u v h =>
  le_of_tendsto_of_tendsto (up_tendsto v) (up_tendsto u) (by
    filter_upwards [eventually_gt_atTop 0] with K hK using win_anti hK h)

/-- The limit law is symmetric. -/
theorem upProb_neg (u : ℝ) : upProb (-u) = 1 - upProb u := by
  have h := (up_tendsto (-u)).add (up_tendsto u)
  have h1 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with K hK using (win_neg hK u).symm))
  linarith

theorem upProb_decay {s : ℕ} (hs : 0 < s) (hsu : (s:ℝ) ≤ u) :
    upProb u ≤ 3*(tailC/(s:ℝ)^5) := by
  refine le_of_tendsto (up_tendsto u) ?_
  filter_upwards [eventually_ge_atTop s] with K hK
  refine le_of_tendsto (win_tendsto (hs.trans_le hK) u) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl using cross_decay hs hsu hK hl

/-- **The limit at a point**, first n → ∞ and then K → ∞. -/
theorem right_limit (h : Falls f g x θ lam) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
      |(iidLaw (densLaw f) n).real {X | RightUp (upCdf X) x (width lam K n)
        (line f x θ lam u n)} - upProb u| ≤ ε ∧
      |(iidLaw (densLaw f) n).real {X | LeftUp (upCdf X) x (width lam K n)
        (line f x θ lam u n)} - (1 - upProb u)| ≤ ε := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (up_tendsto u) (ε/2) (by positivity)).and (eventually_gt_atTop 0))
  refine ⟨K₀, (hK₀ K₀ le_rfl).2, fun K hK => ?_⟩
  obtain ⟨h1, h2⟩ := hK₀ K hK
  obtain ⟨h3, h4⟩ := window_limit h h2 u
  filter_upwards [Metric.tendsto_nhds.mp h3 (ε/2) (by positivity),
    Metric.tendsto_nhds.mp h4 (ε/2) (by positivity)] with n h5 h6
  rw [Real.dist_eq, abs_lt] at h1 h5 h6
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h5.1, h5.2, h6.1, h6.2]

end OracleCount.TautString
