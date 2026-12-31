module
public import CutLaw.Weak
import Mathlib.Tactic

/-! The heights, the loss and the training score follow from the cuts. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised HistogramAIC.Linear
variable {k n : ℕ} {w η c d : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ} {E : Paths k → ℝ}
    {f : ℝ → ℝ} {s t : Fin (k+1) → ℝ}

/-- The heights of the fitted histogram: the fraction of the sample in each bin divided by its
width. -/
def tops (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) : ℝ :=
  sampleMass X (t i.castSucc) (t i.succ) / width t i

theorem fitted_tops (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) : fitted X t = step t (tops X t) := rfl

/-- The change of the bin averages of f, to first order, when the cuts s move by u. -/
def slope (f : ℝ → ℝ) (s u : Fin (k+1) → ℝ) (i : Fin k) : ℝ :=
  ((f (s i.succ) - height f s i) * u i.succ -
    (f (s i.castSucc) - height f s i) * u i.castSucc) / width s i

theorem slope_cont : Continuous (slope f s) := by
  unfold slope; fun_prop

theorem slope_smul (r : ℝ) (u : Fin (k+1) → ℝ) : slope f s (r • u) = r • slope f s u := by
  funext i; simp only [slope,Pi.smul_apply,smul_eq_mul]; ring

theorem height_slope (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) {e : ℝ} (he : 0 < e) :
    ∃ ρ > 0, ∀ h : Fin (k+1) → ℝ, ‖h‖ < ρ → s + h ∈ Cuts k w →
      ∀ i, |height f (s+h) i - height f s i - slope f s h i| ≤ e * ‖h‖ := by
  have hi (i : Fin k) : ∀ᶠ h in 𝓝 (0 : Fin (k+1) → ℝ), s + h ∈ Cuts k w →
      |height f (s+h) i - height f s i - slope f s h i| ≤ e * ‖h‖ := by
    let N : (Fin (k+1) → ℝ) → ℝ := fun h => F f (s i.succ + h i.succ) - F f (s i.castSucc + h i.castSucc)
    let W : (Fin (k+1) → ℝ) → ℝ := fun h => (s i.succ + h i.succ) - (s i.castSucc + h i.castSucc)
    have hp (j : Fin (k+1)) : HasFDerivAt (fun h : Fin (k+1) → ℝ => s j + h j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) 0 :=
      (hasFDerivAt_apply j _).const_add _
    have hF (j : Fin (k+1)) : HasFDerivAt (fun h : Fin (k+1) → ℝ => F f (s j + h j))
        (f (s j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) 0 := by
      have h1 := F_deriv hf (s j)
      rw [ext_eq (mem01 hw.le hs j)] at h1
      have h2 : HasDerivAt (F f) (f (s j)) (s j + (0 : Fin (k+1) → ℝ) j) := by simpa using h1
      exact h2.comp_hasFDerivAt 0 (hp j)
    have hN : HasFDerivAt N _ 0 := (hF i.succ).sub (hF i.castSucc)
    have hW : HasFDerivAt W _ 0 := (hp i.succ).sub (hp i.castSucc)
    have hw0 : W 0 = width s i := by simp [W,width]
    have hwi := width_pos hw hs i
    have hdiv := hN.fun_mul ((hasDerivAt_inv (hw0 ▸ hwi.ne')).comp_hasFDerivAt 0 hW)
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiv).def he
    filter_upwards [ho] with h hh hm
    have e0 : height f s i = N 0 * (W 0)⁻¹ := by
      rw [height,mass_eq hf hw.le hs,hw0,div_eq_mul_inv]; simp [N]
    have e1 : height f (s+h) i = N h * (W h)⁻¹ := by
      rw [height,mass_eq hf hw.le hm,div_eq_mul_inv]; rfl
    have hNs : N 0 = height f s i * width s i := by
      rw [e0,hw0]; field_simp
    rw [zero_add,Real.norm_eq_abs] at hh
    rw [e1]
    nth_rewrite 1 [e0]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    simp only [Function.comp_apply]
    congr 1
    rw [hNs,hw0]
    simp [slope]
    field_simp
    ring
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hi)
  exact ⟨ρ,hρ,fun v hv hm i => h (by simpa using hv) i hm⟩

/-- The empirical heights differ from the averages of f by the empirical process. -/
theorem tops_near (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) {δ : ℝ}
    (hG : ∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ) (i : Fin k) :
    |tops X t i - height f t i| ≤ 2*δ/w := by
  have a := abs_le.mp (hG _ (mem01 hw.le ht i.succ))
  have b := abs_le.mp (hG _ (mem01 hw.le ht i.castSucc))
  have hd : |dev f X t i| ≤ 2*δ := by
    unfold dev; rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have e : tops X t i - height f t i = dev f X t i / width t i := by
    change freq X t i / width t i - _ = _
    rw [freq_eq hf hw.le ht,height]; ring
  rw [e,abs_div,abs_of_pos (width_pos hw ht i)]
  exact div_le_div₀ ((abs_nonneg _).trans hd) hd hw (ht.2.2 i)

/-- Scaled errors of the cuts and of the heights, scaled excess loss, scaled gain in the training
score. -/
def report (P : Problem k) (risk gain : Curve k) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ) (n : ℕ)
    (X : Fin n → ℝ) : (Fin (k+1) → ℝ) × (Fin k → ℝ) × ℝ × ℝ :=
  (widthScale n • (T n X - P.s),widthScale n • (tops X (T n X) - height P.f P.s),
    widthScale n^2 * risk n X (T n X),widthScale n^2 * gain n X (T n X))

theorem report_meas (hw : 0 < w) {risk gain : Curve k}
    {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : ∀ n X, T n X ∈ Cuts k w) {n : ℕ}
    (hr : AEMeasurable (fun X => risk n X (T n X)) (sampleLaw P.f n))
    (hg : AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n)) :
    AEMeasurable (report P risk gain T n) (sampleLaw P.f n) := by
  have h : Measurable fun X => widthScale n • (T n X - P.s) :=
    ((hTm n).sub_const P.s).const_smul (widthScale n)
  have hc (j) : Measurable fun X => T n X j := (measurable_pi_apply j).comp (hTm n)
  have h1 : Measurable fun X => tops X (T n X) := Measurable.of_eval fun i =>
    (freq_meas hw.le (hTm n) (hT n) i).div ((hc _).sub (hc _))
  have h2 : Measurable fun X => widthScale n • (tops X (T n X) - height P.f P.s) :=
    (h1.sub_const _).const_smul (widthScale n)
  exact h.aemeasurable.prodMk (h2.aemeasurable.prodMk ((hr.const_mul _).prodMk (hg.const_mul _)))

theorem value_meas (hQc : Continuous Q) {U : Paths k → Fin (k+1) → ℝ} (hU : Measurable U) :
    Measurable fun p => limitValue P Q p (U p) := by
  have hB : Measurable (fun x : ℝ × Pair => B x.2 x.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x p => B p x) B_cont B_meas
  unfold limitValue
  refine (Finset.measurable_fun_sum _ fun j _ => ?_).sub (hQc.measurable.comp hU)
  exact (hB.comp (((((measurable_pi_apply j).comp hU).const_mul _)).prodMk
    (measurable_pi_apply j))).const_mul _

/-- Joint limit law of cuts, heights, loss and training score. -/
theorem report_law (hP : Setting P w η c d E) (hQ : Approx P Q) (hQc : Continuous Q)
    {risk gain : Curve k} (hS : Scores P w risk gain)
    {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : ∀ n X, T n X ∈ Cuts k w) {o : ℕ → ℝ}
    (ho : Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0)) {A : ℝ}
    (hr : ∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
      widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n ≤ A)
    (hrm : ∀ n, AEMeasurable (fun X => risk n X (T n X)) (sampleLaw P.f n))
    (hgm : ∀ n, AEMeasurable (fun X => gain n X (T n X)) (sampleLaw P.f n))
    (hb : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n)
    {U : Paths k → Fin (k+1) → ℝ} (hUm : Measurable U)
    (hU : ∀ᵐ p ∂paths k, IsPeak (limitValue P Q p) (U p)) :
    haveI := hP.dens.prob
    TendstoInDistribution (report P risk gain T) atTop
      (fun p => (U p,slope P.f P.s (U p),Q (U p),limitValue P Q p (U p)))
      (fun n => sampleLaw P.f n) (paths k) := by
  have := hP.dens.prob
  have hlaw := place_law hP hQ hQc hS hTm hT ho hr hgm hb hU
    (hUm.prodMk (value_meas hQc hUm)).aemeasurable
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP
  let Φ : (Fin (k+1) → ℝ) × ℝ → (Fin (k+1) → ℝ) × (Fin k → ℝ) × ℝ × ℝ :=
    fun x => (x.1,slope P.f P.s x.1,Q x.1,x.2)
  have hΦ : Continuous Φ := by
    have := slope_cont (f := P.f) (s := P.s)
    unfold Φ; fun_prop
  refine slutsky (hlaw.continuous_comp hΦ)
    (fun n => report_meas hw hTm hT (hrm n) (hgm n)) fun ε hε τ hτ => ?_
  obtain ⟨A',hA',hev⟩ := excess_bounded hf hc hS hT hr (half_pos hτ)
  have hc0 := hc.1
  let L := √(A'/c)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  let e := min (ε/(2*(L+1))) (ε/(3*(A'+A'/c)))
  have he : 0 < e := by unfold e; positivity
  have e1 : e*L ≤ ε/2 := by
    have : e ≤ ε/(2*(L+1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have e2 : e*A' + e*(A'/c) ≤ ε/3 := by
    have : e ≤ ε/(3*(A'+A'/c)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨ρ,hρ,hsl⟩ := height_slope hf hw hs he
  obtain ⟨r,hr',hqr⟩ := hQ.2 e he
  obtain ⟨K,hK,hrn⟩ := risk_near hS he
  let κ := min ((w*ε/4)^2) (ε/3)
  have hκ : 0 < κ := by unfold κ; positivity
  filter_upwards [hev,hrn,small_process hf (K := K+1) (by positivity) hκ (half_pos hτ),
    eventually_gt_atTop 0,scale_top.eventually_gt_atTop (L/ρ),
    scale_top.eventually_gt_atTop (L/r)] with n ⟨B1,h1,h2⟩ h3 ⟨B2,h4,h5⟩ hn h6 h7
  refine ⟨B1 ∪ B2,(measureReal_union_le _ _).trans (by linarith),fun X hX => ?_⟩
  simp only [mem_union,not_or] at hX
  obtain ⟨hX1,hX2⟩ := hX
  have hm := scale_pos hn
  have ha := h2 X hX1
  obtain ⟨hin,δ,hG,hsm⟩ := h5 X hX2
  set m := widthScale n
  let v := T n X - P.s
  have hv : Moves v := moves_sub hs (hT n X)
  have hsv : P.s + v = T n X := add_sub_cancel _ _
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hG 0 (by simp))
  have hsl0 : 0 ≤ slack n δ := (sq_nonneg _).trans (slack_ge hn _)
  have hsl1 : 0 ≤ m^2*slack n δ := by positivity
  have hsl2 : m^2*slack n δ ≤ κ := by nlinarith [mul_nonneg hK hsl1]
  have hsl3 : K*(m^2*slack n δ) ≤ ε/3 := by
    have : κ ≤ ε/3 := min_le_right _ _
    nlinarith
  have hvL2 : (m*‖v‖)^2 ≤ A'/c := by
    rw [le_div_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left (hc.2 _ (hT n X)) (sq_nonneg m)
    change m^2*(c*‖v‖^2) ≤ _ at this
    linarith
  have hvL : m*‖v‖ ≤ L := Real.le_sqrt_of_sq_le hvL2
  have hvb {q : ℝ} (hq : 0 < q) (h : L/q < m) : ‖v‖ < q := by
    rw [div_lt_iff₀ hq] at h
    exact lt_of_mul_lt_mul_left (hvL.trans_lt h) hm.le
  have hmδ : m*δ ≤ w*ε/4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (slack_ge hn δ) (sq_nonneg m)
    have h' : κ ≤ (w*ε/4)^2 := min_le_left _ _
    rw [mul_pow]; linarith
  have hh : ‖m • (tops X (T n X) - height P.f P.s) - slope P.f P.s (m • v)‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_
    rw [slope_smul,← smul_sub,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos hm]
    have a1 := tops_near hf hw (hT n X) X hG i
    have a2 := hsl v (hvb hρ h6) (by rw [hsv]; exact hT n X) i
    rw [hsv] at a2
    have a3 : |(tops X (T n X) - height P.f P.s - slope P.f P.s v) i| ≤ 2*δ/w + e*‖v‖ := by
      have : (tops X (T n X) - height P.f P.s - slope P.f P.s v) i =
        (tops X (T n X) i - height P.f (T n X) i) +
          (height P.f (T n X) i - height P.f P.s i - slope P.f P.s v i) := by
        simp only [Pi.sub_apply]; ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
    refine (mul_le_mul_of_nonneg_left a3 hm.le).trans ?_
    have a4 : m*(2*δ/w) ≤ ε/2 := by
      rw [show m*(2*δ/w) = 2*(m*δ)/w by ring,div_le_iff₀ hw]; linarith
    have a5 : m*(e*‖v‖) ≤ ε/2 := by
      have := mul_le_mul_of_nonneg_left hvL he.le
      linarith
    linarith
  have hq : |m^2 * risk n X (T n X) - Q (m • v)| ≤ ε := by
    rw [hQ.1,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < m^2)]
    have a1 := h3 X δ hin hG _ (hT n X)
    have a2 := hqr v hv (hvb hr' h7)
    rw [hsv] at a2
    have a3 := abs_sub_le (risk n X (T n X)) (excess P (T n X)) (Q v)
    refine (mul_le_mul_of_nonneg_left (a3.trans (add_le_add a1 a2)) (sq_nonneg m)).trans ?_
    have a4 := mul_le_mul_of_nonneg_left ha he.le
    have a5 := mul_le_mul_of_nonneg_left hvL2 he.le
    rw [mul_pow] at a5
    linarith
  change dist (m • v,m • (tops X (T n X) - height P.f P.s),m^2 * risk n X (T n X),_)
    (m • v,slope P.f P.s (m • v),Q (m • v),_) ≤ ε
  rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
  dsimp only
  rw [dist_self]
  refine max_le hε.le (max_le ?_ (max_le ?_ ?_))
  · rw [dist_eq_norm]; exact hh
  · rw [Real.dist_eq]; exact hq
  · change dist (m^2 * gain n X (T n X)) (m^2 * gain n X (T n X)) ≤ ε
    rw [dist_self]; exact hε.le

end OracleCount.FactorFour.CutLaw
