module
public import CutLaw.Mean
public import FactorFour.Main
public import FactorFour.LikeMain
import Mathlib.Tactic

/-! The limit law of the best histogram with a fixed number of bins, for a unique and well
determined best choice of cuts. See oracle/note/fixed-bin/README.md, "The regular limit in Lean". -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised HistogramAIC.Linear
variable {k n : ℕ} {w : ℝ} {P : Problem k} {f : ℝ → ℝ} {s : Fin (k+1) → ℝ}

/-- Half the second derivative of the criterion D at the cuts s in the direction u. -/
def curve (D : (Fin (k+1) → ℝ) → ℝ) (s u : Fin (k+1) → ℝ) : ℝ :=
  iteratedDeriv 2 (fun r : ℝ => D (s + r • u)) 0 / 2

/-- One Brownian motion for each cut, run at speed f (s j) and multiplied by coef j, minus the
quadratic form of the criterion. The end cuts do not move, so they contribute nothing. -/
def path (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (coef : Fin (k+1) → ℝ) (D : (Fin (k+1) → ℝ) → ℝ)
    (p : Paths k) (u : Fin (k+1) → ℝ) : ℝ :=
  ∑ j, coef j * B (p j) (f (s j) * u j) - curve D s u

/-- The second order expansion, with the quadratic form given by second derivatives. -/
theorem curve_expansion {D : (Fin (k+1) → ℝ) → ℝ} (hr : Regular D w s) (hb : BestFor D w s) :
    ∃ Q : (Fin (k+1) → ℝ) → ℝ, Continuous Q ∧ (∀ (r : ℝ) h, Q (r • h) = r^2 * Q h) ∧
      (∀ h, Moves h → h ≠ 0 → 0 < Q h) ∧ (∀ h, Moves h → Q h = curve D s h) ∧
      ∀ e > 0, ∃ ρ > 0, ∀ h, Moves h → ‖h‖ < ρ → |D (s+h) - D s - Q h| ≤ e*‖h‖^2 := by
  let Ψ := fun h => D (s + pin h)
  have hc : ContDiffAt ℝ 2 Ψ 0 := hr.smooth
  have hz : pin (0 : Fin (k+1) → ℝ) = 0 := pin_eq ⟨rfl,rfl⟩
  have h0 : Ψ 0 = D s := by simp [Ψ,hz]
  obtain ⟨ρ,hρ,hn⟩ := near_mem hb
  have hmin : IsLocalMin Ψ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (k+1) → ℝ) hρ] with h hh
    have hh' : ‖h‖ < ρ := by simpa using hh
    rw [h0]
    by_cases heq : s + pin h = s
    · exact (congrArg D heq).ge
    · exact (hb.unique _ (hn _ (pin_moves h) ((pin_norm h).trans_lt hh')) heq).le
  have hcv (v : Fin (k+1) → ℝ) (hv : Moves v) : quad Ψ v = curve D s v := by
    have he : (fun r : ℝ => D (s + r • v)) = fun r => Ψ (r • v) := by
      funext r; simp only [Ψ,pin_eq (hv.smul r)]
    rw [curve,he,second_line hc]; ring
  refine ⟨quad Ψ,quad_cont,quad_smul,fun v hv hv0 => ?_,hcv,fun e hpos => ?_⟩
  · rw [hcv v hv]; exact half_pos (hb.curved v hv.1 hv.2 hv0)
  · obtain ⟨ρ',hρ',h⟩ := quad_approx hc hmin.fderiv_eq_zero hpos
    refine ⟨ρ',hρ',fun v hv hlt => ?_⟩
    have := h v hlt
    rwa [h0,show Ψ v = D (s + v) by simp only [Ψ,pin_eq hv]] at this

/-- The limit law for any way of fitting whose loss and training gain have the expansion
`Scores`. -/
theorem general_law (hf : Density P.f) (hw : 0 < w) (hr : Regular P.D w P.s)
    (hb : BestFor P.D w P.s) (hj : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0)
    {risk gain : Curve k} (hS : Scores P w risk gain) :
    haveI := hf.prob
    ∃ U : Paths k → Fin (k+1) → ℝ, Measurable U ∧
      (∀ᵐ p ∂paths k, IsPeak (path P.f P.s P.coef P.D p) (U p)) ∧
      ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0) → (∀ n, Measurable (T n)) →
      (∀ n X, T n X ∈ Cuts k w) →
      (∀ n, AEMeasurable (fun X => risk n X (T n X)) (sampleLaw P.f n)) →
      (∀ n, AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n)) →
      (∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
        Integrable (fun X => gain n X (T n X)) (sampleLaw P.f n) ∧
        ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n) →
      TendstoInDistribution (report P risk gain T) atTop
        (fun p => (U p,slope P.f P.s (U p),curve P.D P.s (U p),path P.f P.s P.coef P.D p (U p)))
        (fun n => sampleLaw P.f n) (paths k) ∧
      Tendsto (fun n => widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n) atTop
        (𝓝 (∫ p, curve P.D P.s (U p) ∂paths k)) := by
  have := hf.prob
  have hs := hb.mem
  obtain ⟨c,hc⟩ := coercive hw hr hb
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨Q,hQc,hQs,hQp,hQe,hQa⟩ := curve_expansion hr hb
  have hQ : Approx P Q := ⟨hQs,hQa⟩
  obtain ⟨d,hd,E,hE,ht⟩ := exists_tame hf hc hη
  have hP : Setting P w η c d E := ⟨hf,hw,hs,hr.cont,hη,hc,hd,hE,ht⟩
  obtain ⟨U,hUm,hU⟩ := exists_place hf hη hc hj hQ hQc hd ht
  have hpath (p : Paths k) (u) (hu : Moves u) : limitValue P Q p u = path P.f P.s P.coef P.D p u := by
    unfold limitValue path
    rw [hQe u hu]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [ext_eq (mem01 hw.le hs j)]
  have hlast : ∀ᵐ p ∂paths k, Q (U p) = curve P.D P.s (U p) := hU.mono fun p h => hQe _ h.moves
  refine ⟨U,hUm,?_,fun o T ho hTm hT hrm hgm hi => ?_⟩
  · filter_upwards [hU] with p h
    refine ⟨h.moves,fun v hv hne => ?_⟩
    rw [← hpath p v hv,← hpath p _ h.moves]
    exact h.best v hv hne
  let C := constant P Q
  have h1 := (limits_at hP hQ hS o T ho hT hi).1
  have hmean : (∫ p, curve P.D P.s (U p) ∂paths k) = C/3 := by
    rw [← mean_curve hP hQ hQc (fun u hu => ?_) hUm hU]
    · exact integral_congr_ae (hlast.mono fun _ h => h.symm)
    · by_cases h0 : u = 0
      · rw [h0]; simpa using (hQs 0 0).ge
      · exact (hQp u hu h0).le
  have hbd := h1.eventually_le_const (show C/3 < C/3+1 by linarith)
  have h2 := report_law hP hQ hQc hS hTm hT ho ((hi.and hbd).mono fun n h => ⟨h.1.1,h.2⟩) hrm hgm
    (hi.mono fun n h => h.2.2) hUm hU
  refine ⟨h2.congr (fun n => ae_eq_rfl) ?_,by rw [hmean]; exact h1⟩
  filter_upwards [hU] with p h
  rw [hQe _ h.moves,hpath _ _ h.moves]

/-- Functions of an empty sample are measurable. -/
theorem meas_from {g : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ n, 0 < n → AEMeasurable (g n) (sampleLaw f n)) (n : ℕ) :
    AEMeasurable (g n) (sampleLaw f n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.measurable.aemeasurable
  · exact h n hn

/-- **The limit law for least squares.** Let f be a positive continuously differentiable density
and let s be the unique and well determined best cuts of k ≥ 2 bins of width at least w > 0. Let U
be the highest point of the limit process: at cut j a Brownian motion with speed f (s j), times
twice the jump of the best histogram there, all independent, minus half the second derivative of
the loss. It is unique almost surely. Fit k bins to n observations by least squares, up to an error
o n with n^(2/3) o n → 0. Then jointly n^(1/3) times the error of the cuts tends in law to U,
n^(1/3) times the error of the heights to the linear function `slope` of U, n^(2/3) times the
excess loss to the quadratic form at U, and n^(2/3) times the gain in the training score to the
greatest value of the process. The mean of the excess loss converges to the mean of its limit, and
the mean gap between test and training score to four times that. -/
theorem square_law (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestCuts f k w s) :
    haveI := hf.prob
    let coef := fun j => 2 * jump (height f s) j
    let D := fun t : Fin (k+1) → ℝ => loss f (average f t)
    ∃ U : Paths k → Fin (k+1) → ℝ, Measurable U ∧
      (∀ᵐ p ∂paths k, IsPeak (path f s coef D p) (U p)) ∧
      ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      TendstoInDistribution (fun (n : ℕ) X =>
          ((n:ℝ)^(1/3:ℝ) • (T n X - s),
            (n:ℝ)^(1/3:ℝ) • (tops X (T n X) - height f s),
            (n:ℝ)^(2/3:ℝ) * (loss f (fitted X (T n X)) - loss f (average f s)),
            (n:ℝ)^(2/3:ℝ) * (score X (average f s) - score X (fitted X (T n X))))) atTop
        (fun p => (U p,slope f s (U p),curve D s (U p),path f s coef D p (U p)))
        (fun n => sampleLaw f n) (paths k) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLoss f (T n) - loss f (average f s))) atTop
        (𝓝 (∫ p, curve D s (U p) ∂paths k)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanGap f (T n)) atTop
        (𝓝 (4 * ∫ p, curve D s (U p) ∂paths k)) := by
  have := hf.prob
  intro coef D
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨U,hUm,hU,h⟩ := general_law (P := squares f s) hf hw (loss_regular hf hw hb) hb
    (fun j h0 h1 => coef_ne hf hw hb hη h0 h1) (squares_scores hf hw hb)
  obtain ⟨m,_,hm⟩ := factor_four hf hw hk hb
  refine ⟨U,hUm,hU,fun o T ho hT => ?_⟩
  obtain ⟨m1,m2⟩ := hm o T ho hT
  simp only [scale_sq] at ho m1 m2 ⊢
  obtain ⟨h1,h2⟩ := h o T ho (fun n => (hT n).meas) (fun n => (hT n).mem)
    (fun n => (risk_int hf hw (hT n).meas (hT n).mem).aemeasurable)
    (meas_from (g := fun n X => gain f s X (T n X)) fun n hn =>
      (gain_int hf hw hb.mem hn (hT n).meas (hT n).mem).aemeasurable) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨risk_int hf hw (hT n).meas (hT n).mem,gain_int hf hw hb.mem hn (hT n).meas (hT n).mem,
      ae_of_all _ fun X u hu => ?_⟩
    have : score X (fitted X (T n X)) ≤ score X (fitted X u) + o n := (hT n).near X u hu
    unfold gain
    linarith)
  have h3 : Tendsto (fun n : ℕ => widthScale n^2 * (meanLoss f (T n) - loss f (average f s))) atTop
      (𝓝 (∫ p, curve D s (U p) ∂paths k)) := by
    refine h2.congr fun n => ?_
    rw [← risk_eq hf hw (hT n).meas (hT n).mem]; rfl
  refine ⟨h1,h3,?_⟩
  rw [tendsto_nhds_unique h3 m1]
  exact m2

/-- **The limit law for likelihood.** The same as `square_law` for the Kullback-Leibler loss. The
cuts maximize the plain likelihood up to an error o n with n^(2/3) o n → 0. The jumps are those of
the log heights. In the loss and in the training score the fitted histogram is mixed with the
uniform density with weight 1/n, since otherwise the loss can be infinite. The heights are the
unmixed ones. -/
theorem likelihood_law (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestLogCuts f k w s) :
    haveI := hf.prob
    let coef := fun j => jump (fun i => Real.log (height f s i)) j
    let D := fun t : Fin (k+1) → ℝ => kl f (average f t)
    ∃ U : Paths k → Fin (k+1) → ℝ, Measurable U ∧
      (∀ᵐ p ∂paths k, IsPeak (path f s coef D p) (U p)) ∧
      ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, LogFits w (o n) (T n)) →
      TendstoInDistribution (fun (n : ℕ) X =>
          ((n:ℝ)^(1/3:ℝ) • (T n X - s),
            (n:ℝ)^(1/3:ℝ) • (tops X (T n X) - height f s),
            (n:ℝ)^(2/3:ℝ) * (kl f (mix n (fitted X (T n X))) - kl f (average f s)),
            (n:ℝ)^(2/3:ℝ) * (logScore X (average f s) - logScore X (mix n (fitted X (T n X))))))
        atTop (fun p => (U p,slope f s (U p),curve D s (U p),path f s coef D p (U p)))
        (fun n => sampleLaw f n) (paths k) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLogLoss f (T n) - kl f (average f s))) atTop
        (𝓝 (∫ p, curve D s (U p) ∂paths k)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanLogGap f (T n)) atTop
        (𝓝 (4 * ∫ p, curve D s (U p) ∂paths k)) := by
  have := hf.prob
  intro coef D
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨U,hUm,hU,h⟩ := general_law (P := likelihood f s) hf hw (log_regular hf hw hb) hb
    (fun j h0 h1 => log_coef_ne hf hw hb hη h0 h1) (likelihood_scores hf hw hb)
  obtain ⟨m,_,hm⟩ := factor_four_log hf hw hk hb
  refine ⟨U,hUm,hU,fun o T ho hT => ?_⟩
  obtain ⟨m1,m2⟩ := hm o T ho hT
  simp only [scale_sq] at ho m1 m2 ⊢
  have ho' : Tendsto (fun n : ℕ => widthScale n^2 * (o n + 2/n)) atTop (𝓝 0) := by
    have h1 := ho.add (scale_top.const_div_atTop 2)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm := scale_pos hn
    rw [mul_add,← scale_cube n]
    congr 1
    field_simp
  obtain ⟨h1,h2⟩ := h _ T ho' (fun n => (hT n).meas) (fun n => (hT n).mem)
    (meas_from (g := fun n X => logRisk f s X (T n X)) fun n hn =>
      (logRisk_int hf hw hn (hT n).meas (hT n).mem).aemeasurable)
    (meas_from (g := fun n X => logGain f s X (T n X)) fun n hn =>
      (logGain_int hf hw hb.mem hn (hT n).meas (hT n).mem).aemeasurable) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : 0 < n := by omega
    refine ⟨logRisk_int hf hw hn0 (hT n).meas (hT n).mem,
      logGain_int hf hw hb.mem hn0 (hT n).meas (hT n).mem,?_⟩
    filter_upwards [sample_in hf n] with X hX u hu
    exact mix_near hw hn (hT n) hX hu)
  have h3 : Tendsto (fun n : ℕ => widthScale n^2 * (meanLogLoss f (T n) - kl f (average f s)))
      atTop (𝓝 (∫ p, curve D s (U p) ∂paths k)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact congrArg _ (log_risk hf hw hn (hT n).meas (hT n).mem)
  refine ⟨h1,h3,?_⟩
  rw [tendsto_nhds_unique h3 m1]
  exact m2

end OracleCount.FactorFour.CutLaw
