import StringEnds.Loss

/-! # The taut string fails if the density falls too steeply, or if the tube is too wide

`end_loss` is the lower bound for the loss, `risk_infinite` its consequence for the risk. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.StringEnds
open OracleCount.TautString OracleCount.GeneralPilot

variable {f : ℝ → ℝ} {β b A ρ η : ℝ}

/-- The exponent of the loss. -/
def power (β : ℝ) : ℝ := (1+2*β)/(1+β)

/-- Few observations in the last piece make the loss large. -/
theorem end_event (hf : PowerEnd f β b A ρ) (hη : 0 < η) : ∃ c > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ a,
    densLaw f (Ici a) ≤ ENNReal.ofReal (η*ε) ∧ ∀ (n : ℕ) (X : Fin n → ℝ), 0 < n →
      (∀ i, X i ∈ Ioo (0:ℝ) 1) → 1 - loCdf X a < ε → ∀ B v, IsString X ε B v →
        c*ε^power β ≤ TautString.lossOf f (tautHist X B v) ∧
        c*ε^power β ≤ TautString.lossOf f (stepFn B v) := by
  obtain ⟨c, hc, hconst⟩ := const_loss hf
  obtain ⟨h0, hi, hi2, h1, hβ, hb, ⟨hρ, hρ1⟩, hbd⟩ := hf
  have hA : 0 < A := by
    have h1 := hbd ρ ⟨hρ, le_rfl⟩
    have : 0 < ρ^β := by positivity
    by_contra hn
    nlinarith [mul_pos hb this]
  let d := min 1 (η/A)
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdA : A*d ≤ η := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (η/A)) hA.le
    rwa [mul_div_cancel₀ _ hA.ne'] at this
  let κ := min (d/2) (1/(2*A))
  have hκ : 0 < κ := by positivity
  have hκd : κ ≤ d/2 := min_le_left _ _
  have hκA : 2*A*κ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (d/2) (1/(2*A))) (show 0 ≤ 2*A by positivity)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hdβ : d^β ≤ 1 := Real.rpow_le_one hd.le hd1 hβ.le
  have hdβ0 : 0 < d^β := by positivity
  let c' := min (c*(κ^β)^2*κ) ((A*d^β)^2*(d/2))
  refine ⟨c', by positivity, ρ^(1+β), by positivity, fun ε ⟨hε, hερ⟩ => ?_⟩
  -- the length of the last piece
  let δ := ε^(1/(1+β))
  have hδ : 0 < δ := by positivity
  have hδρ : δ ≤ ρ := by
    have := Real.rpow_le_rpow hε.le hερ.le (show 0 ≤ 1/(1+β) by positivity)
    rwa [← Real.rpow_mul hρ.le, mul_one_div_cancel (by positivity), Real.rpow_one] at this
  have e1 : δ^β*δ = ε := by
    rw [← Real.rpow_add_one hδ.ne', ← Real.rpow_mul hε.le, one_div, add_comm 1 β,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have e2 : (δ^β)^2*δ = ε^power β := by
    have h2 : (δ^β)^2*δ = δ^(1+2*β) := by
      rw [sq, ← Real.rpow_add hδ, ← Real.rpow_add_one hδ.ne']; ring_nf
    rw [h2, ← Real.rpow_mul hε.le, power]; ring_nf
  have hdδ : 0 < d*δ := by positivity
  have hdρ : d*δ ≤ ρ := (mul_le_of_le_one_left hδ.le hd1).trans hδρ
  have htop : ∀ x ∈ Ico (1-d*δ) 1, f x ≤ A*(d^β*δ^β) := by
    intro x hx
    have h2 := (hbd (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).2
    rw [sub_sub_cancel] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    rw [← Real.mul_rpow hd.le hδ.le]
    exact Real.rpow_le_rpow (by linarith [hx.2]) (by linarith [hx.1]) hβ.le
  refine ⟨1-d*δ, ?_, fun n X hn hX hE B v hs => ?_⟩
  · rw [densLaw, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := Measure.ae_ne volume 1
    have h5 : Ici (1-d*δ) ∩ Ioc (0:ℝ) 1 ⊆ Icc (1-d*δ) 1 := fun x hx => ⟨hx.1, hx.2.2⟩
    calc _ ≤ ∫⁻ _ in Ici (1-d*δ) ∩ Ioc 0 1, ENNReal.ofReal (A*(d^β*δ^β)) :=
          setLIntegral_mono_ae' (measurableSet_Ici.inter measurableSet_Ioc) (by
            filter_upwards [h2] with x hx hx'
            exact ENNReal.ofReal_le_ofReal (htop x ⟨hx'.1, hx'.2.2.lt_of_ne hx⟩))
      _ ≤ ENNReal.ofReal (A*(d^β*δ^β)) * ENNReal.ofReal (d*δ) := by
          rw [setLIntegral_const]
          refine mul_le_mul_right ?_ _
          refine (measure_mono h5).trans ?_
          rw [Real.volume_Icc, sub_sub_cancel]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : A*(d^β*δ^β)*(d*δ) = (A*d)*d^β*ε := by rw [← e1]; ring
          rw [h3]
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          exact (mul_le_of_le_one_right (by positivity) hdβ).trans hdA
  have hk : 0 < κ*δ := by positivity
  have hkd : κ*δ ≤ d*δ/2 := by nlinarith
  have key {T : ℝ → ℝ} (hT : T = stepFn B v ∨ T = tautHist X B v) :
      c'*ε^power β ≤ TautString.lossOf f T := by
    have hint : IntervalIntegrable (fun x => (T x - f x)^2) volume 0 1 := by
      rcases hT with rfl | rfl <;> exact step_err hi hi2 B _
    have hp : 0 ≤ ε^power β := by positivity
    rcases end_steep hs hX hn hε (by linarith) hk (by linarith) hE hT with ⟨y, hy⟩ | hy
    · refine le_trans ?_ (hconst (κ*δ) ⟨hk, by linarith⟩ T y hint hy)
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (le_of_eq ?_)
      rw [Real.mul_rpow hκ.le hδ.le, ← e2]; ring
    · have h2 := loss_ge (f := f) (T := T) (p := 1-d*δ) (q := 1-κ*δ) (g := A*(d^β*δ^β)) hint
        (by linarith) (by linarith) (by linarith) (by positivity) fun x hx => by
          have h3 := hy x hx
          have h4 := htop x ⟨hx.1, by linarith [hx.2]⟩
          have h5 : 2*(A*(d^β*δ^β)) ≤ ε/(κ*δ) := by
            rw [le_div_iff₀ hk]
            have h6 : 2*(A*(d^β*δ^β))*(κ*δ) = (2*A*κ)*d^β*ε := by rw [← e1]; ring
            rw [h6]
            refine mul_le_of_le_one_left hε.le ?_
            exact (mul_le_mul hκA hdβ hdβ0.le zero_le_one).trans (one_mul _).le
          exact le_abs.2 (.inl (by linarith))
      refine le_trans ?_ h2
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans ?_
      have h7 : (A*d^β)^2*(d/2)*ε^power β = (A*(d^β*δ^β))^2*(d*δ/2) := by rw [← e2]; ring
      rw [h7]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  exact ⟨key (.inr rfl), key (.inl rfl)⟩

theorem event_prob [IsProbabilityMeasure (densLaw f)] {n : ℕ} (hn : 0 < n) {ε a : ℝ} (hε : 0 < ε)
    (hη : 0 ≤ η) (ha : densLaw f (Ici a) ≤ ENNReal.ofReal (η*ε)) :
    sampleLaw f n {X | ε ≤ 1 - loCdf X a} ≤ ENNReal.ofReal η := by
  refine (few_right hn hε a).trans ((ENNReal.div_le_div_right ha _).trans ?_)
  rw [ENNReal.ofReal_mul hη, ENNReal.mul_div_cancel_right (by simpa using hε) ENNReal.ofReal_ne_top]

/-- **The loss at a steep end.** Let f(1-u) be between two multiples of u^β near u = 0. For each η > 0
there is c > 0 such that for all small ε and all n the taut string of radius ε has a loss below
c ε^((1+2β)/(1+β)) with probability at most η. The same holds for its slope. -/
theorem end_loss (hf : PowerEnd f β b A ρ) (hη : 0 < η) : ∃ c > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    ∀ n : ℕ, 0 < n → sampleLaw f n {X | ∃ B v, IsString X ε B v ∧
      (TautString.lossOf f (tautHist X B v) < c*ε^power β ∨
        TautString.lossOf f (stepFn B v) < c*ε^power β)} ≤ ENNReal.ofReal η := by
  have := densLaw_prob hf.nonneg hf.int hf.mass
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := end_event hf hη
  refine ⟨c, hc, ε₀, hε₀, fun ε hε n hn => ?_⟩
  obtain ⟨a, ha, h1⟩ := h ε hε
  refine le_trans (measure_mono_ae ?_) (event_prob hn hε.1 hη.le ha)
  filter_upwards [sample_good n] with X hX ⟨B, v, hs, h2⟩
  change ε ≤ 1 - loCdf X a
  by_contra hn'
  have h3 := h1 n X hn hX.2 (not_le.1 hn') B v hs
  rcases h2 with h2 | h2
  · linarith [h3.1]
  · linarith [h3.2]

/-- **The risk at a steep end** is at least of the order ε^((1+2β)/(1+β)). -/
theorem end_risk (hf : PowerEnd f β b A ρ) : ∃ c > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ n : ℕ, 0 < n →
    ∀ (B : (Fin n → ℝ) → Bins) (v : (Fin n → ℝ) → ℝ × ℝ → ℝ),
      (∀ᵐ X ∂sampleLaw f n, IsString X ε (B X) (v X)) →
      ENNReal.ofReal (c*ε^power β) ≤
        ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (tautHist X (B X) (v X))) ∂sampleLaw f n ∧
      ENNReal.ofReal (c*ε^power β) ≤
        ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (stepFn (B X) (v X))) ∂sampleLaw f n := by
  have := densLaw_prob hf.nonneg hf.int hf.mass
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := end_event hf (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨c/2, by positivity, ε₀, hε₀, fun ε hε n hn B v hB => ?_⟩
  obtain ⟨a, ha, h1⟩ := h ε hε
  have hp : 0 ≤ ε^power β := Real.rpow_nonneg hε.1.le _
  let E : Set (Fin n → ℝ) := {X | ε ≤ 1 - loCdf X a}
  have hm : MeasurableSet E := by
    have h2 : Measurable fun X : Fin n → ℝ => loCdf X a := (Finset.measurable_fun_sum _ fun i _ => Measurable.ite
      (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const).div_const _
    exact measurableSet_le measurable_const (measurable_const.sub h2)
  have h2 : ENNReal.ofReal (1/2) ≤ sampleLaw f n Eᶜ := by
    rw [prob_compl_eq_one_sub hm]
    refine le_trans ?_ (tsub_le_tsub_left (event_prob hn hε.1 (by norm_num) ha) 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have key (T : (Fin n → ℝ) → ℝ → ℝ) (hT : ∀ᵐ X ∂sampleLaw f n, X ∈ Eᶜ →
      c*ε^power β ≤ TautString.lossOf f (T X)) :
      ENNReal.ofReal (c/2*ε^power β) ≤ ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (T X)) ∂sampleLaw f n :=
    calc _ = ENNReal.ofReal (c*ε^power β) * ENNReal.ofReal (1/2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (c*ε^power β) * sampleLaw f n Eᶜ := mul_le_mul_right h2 _
      _ = ∫⁻ _ in Eᶜ, ENNReal.ofReal (c*ε^power β) ∂sampleLaw f n := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ X in Eᶜ, ENNReal.ofReal (TautString.lossOf f (T X)) ∂sampleLaw f n :=
          setLIntegral_mono_ae' hm.compl (hT.mono fun X h hX => ENNReal.ofReal_le_ofReal (h hX))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  constructor
  · refine key (fun X => tautHist X (B X) (v X)) ?_
    filter_upwards [sample_good n, hB] with X hX hs hE
    exact (h1 n X hn hX.2 (not_le.1 hE) _ _ hs).1
  · refine key (fun X => stepFn (B X) (v X)) ?_
    filter_upwards [sample_good n, hB] with X hX hs hE
    exact (h1 n X hn hX.2 (not_le.1 hE) _ _ hs).2

/-- **The scaled risk is infinite in the limit** if n^(2/3) ε^((1+2β)/(1+β)) tends to infinity. -/
theorem risk_infinite (hf : PowerEnd f β b A ρ) {ε : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 < ε n)
    (h1 : Tendsto ε atTop (𝓝 0)) (h2 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ε n^power β) atTop atTop)
    {B : (n : ℕ) → (Fin n → ℝ) → Bins} {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (ε n) (B n X) (v n X)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (tautHist X (B n X) (v n X))) ∂sampleLaw f n)
      atTop (𝓝 ⊤) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (stepFn (B n X) (v n X))) ∂sampleLaw f n)
      atTop (𝓝 ⊤) := by
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := end_risk hf
  have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (c*((n:ℝ)^(2/3:ℝ) * ε n^power β))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_nhds_top.2 (h2.const_mul_atTop hc)
  have key : ∀ᶠ n in atTop, ∀ I : ℝ≥0∞, ENNReal.ofReal (c*ε n^power β) ≤ I →
      ENNReal.ofReal (c*((n:ℝ)^(2/3:ℝ) * ε n^power β)) ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * I := by
    refine .of_forall fun n I hI => ?_
    rw [show c*((n:ℝ)^(2/3:ℝ) * ε n^power β) = (n:ℝ)^(2/3:ℝ) * (c*ε n^power β) by ring,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hI _
  constructor <;> refine tendsto_nhds_top_mono h3 ?_ <;>
    filter_upwards [h0, h1.eventually_lt_const hε₀, hs, key, eventually_gt_atTop 0] with n a1 a2 a3 a4 a5
  · exact a4 _ (h _ ⟨a1, a2⟩ n a5 _ _ a3).1
  · exact a4 _ (h _ ⟨a1, a2⟩ n a5 _ _ a3).2

end OracleCount.StringEnds
