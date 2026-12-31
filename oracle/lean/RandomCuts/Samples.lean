import RandomCuts.Point
import Penalised.FastWienerClock

/-! # Greedy splitting of a sample from k equal bins

Every bin gets M fresh uniform candidate cuts. The mean loss from k equal bins, with k of the order
n^{1/3}, is an average of mean costs in local models. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open SharpRisk BrownianRange GeneralPilot

variable {f g : ℝ → ℝ} {x L α β : ℝ} {n k M : ℕ}

/-- The loss of the histogram that greedy splitting reaches from k equal bins, with the true density
f and the sample X. The tree V J holds the candidates below the starting bin J. The loss of a bin is
the integral of (f - N/(n·length))² over the bin, where N is the number of observations in it. -/
def startLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (V : Fin k → Tree (Fin M → ℝ)) : ℝ :=
  ∑ J : Fin k, lastCost (binLossOf f X) (V J) ((J:ℝ)/k) (((J:ℝ)+1)/k)

/-- The mean loss: n independent observations from f, and M independent uniform candidates for every
bin, independent of the sample. -/
def startRisk (M : ℕ) (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ∫ p, startLoss f p.1 p.2 ∂(sampleLaw f n).prod (Measure.pi fun _ : Fin k => cutLaw M)

theorem block_right {J : ℕ} (hJ : J < k) : (J:ℝ)/k + 1/k ≤ 1 := by
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  rw [← add_div, div_le_one hk]; exact_mod_cast hJ

/-- The mean loss as an average over the starting bins. -/
theorem startRisk_eq (hD : Dens f g) (hn : 0 < n) (hk : 0 < k) :
    Integrable (fun p : (Fin n → ℝ) × (Fin k → Tree (Fin M → ℝ)) => startLoss f p.1 p.2)
      ((sampleLaw f n).prod (Measure.pi fun _ => cutLaw M)) ∧
    n * startRisk M f n k / k = ∫ x, windowRisk M f n ((⌊(k:ℝ)*x⌋₊:ℝ)/k) (1/k) ∂unitVol := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw : (0:ℝ) < 1/k := by positivity
  set P := iidLaw (densLaw f) n with hP
  have e (J : ℕ) {V : Tree (Fin M → ℝ)} (hV : Inside V) (X : Fin n → ℝ) :
      lastCost (winCost f X ((J:ℝ)/k) (1/k)) V 0 1 = n * lastCost (binLossOf f X) V ((J:ℝ)/k) (((J:ℝ)+1)/k) := by
    have := lastCost_map (l := (J:ℝ)/k) (w := 1/k) (K := binLossOf f X) hn' hV (K' := winCost f X ((J:ℝ)/k) (1/k)) fun s t _ _ _ => rfl
    rw [this, add_div]
  have joint (J : ℕ) : Measurable fun q : (Fin n → ℝ) × Tree (Fin M → ℝ) =>
      lastCost (winCost f q.1 ((J:ℝ)/k) (1/k)) q.2 0 1 :=
    lastCost_joint (winCost_meas hD.cont n _ _ measurable_fst) measurable_snd 0 1
  have good : ∀ᵐ q : (Fin n → ℝ) × Tree (Fin M → ℝ) ∂P.prod (cutLaw M), Inside q.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have i1 {J : ℕ} (hJ : J < k) : Integrable (fun q : (Fin n → ℝ) × Tree (Fin M → ℝ) =>
      lastCost (winCost f q.1 ((J:ℝ)/k) (1/k)) q.2 0 1) (P.prod (cutLaw M)) := by
    have h0 := root_mean hD n hw (show (0:ℝ) ≤ (J:ℝ)/k by positivity) (block_right hJ)
    refine (h0.1.comp_fst (cutLaw M)).mono' (joint J).aestronglyMeasurable (good.mono fun q hq => ?_)
    obtain ⟨a, b⟩ := lastCost_mem (win_parts hD q.1 (l := (J:ℝ)/k) hw).nonneg hq le_rfl one_pos le_rfl 0
    rw [Real.norm_of_nonneg a]; exact b
  have i2 {J : ℕ} (hJ : J < k) : Integrable (fun q : (Fin n → ℝ) × Tree (Fin M → ℝ) =>
      lastCost (binLossOf f q.1) q.2 ((J:ℝ)/k) (((J:ℝ)+1)/k)) (P.prod (cutLaw M)) := by
    refine ((i1 hJ).const_mul (n:ℝ)⁻¹).congr (good.mono fun q hq => ?_)
    dsimp only
    rw [e J hq, inv_mul_cancel_left₀ hn'.ne']
  have m2 {J : ℕ} (hJ : J < k) : n * ∫ q : (Fin n → ℝ) × Tree (Fin M → ℝ),
      lastCost (binLossOf f q.1) q.2 ((J:ℝ)/k) (((J:ℝ)+1)/k) ∂P.prod (cutLaw M) =
      windowRisk M f n ((J:ℝ)/k) (1/k) := by
    rw [← integral_const_mul, windowRisk, ← integral_prod_symm _ (i1 hJ)]
    exact integral_congr_ae (good.mono fun q hq => (e J hq q.1).symm)
  have pr (J : Fin k) : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin k → Tree (Fin M → ℝ)) => (p.1, p.2 J))
      (P.prod (Measure.pi fun _ => cutLaw M)) (P.prod (cutLaw M)) :=
    (MeasurePreserving.id P).prod (measurePreserving_eval (fun _ : Fin k => cutLaw M) J)
  have i3 (J : Fin k) : Integrable (fun p : (Fin n → ℝ) × (Fin k → Tree (Fin M → ℝ)) =>
      lastCost (binLossOf f p.1) (p.2 J) ((J:ℝ)/k) (((J:ℝ)+1)/k)) (P.prod (Measure.pi fun _ => cutLaw M)) :=
    (pr J).integrable_comp_of_integrable (i2 J.2)
  refine ⟨integrable_finsetSum _ fun J _ => i3 J, ?_⟩
  have h1 : n * startRisk M f n k = ∑ J : Fin k, windowRisk M f n ((J:ℝ)/k) (1/k) := by
    unfold startRisk startLoss
    rw [integral_finsetSum _ fun J _ => i3 J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← m2 J.2]
    congr 1
    have h2 := integral_map (pr J).measurable.aemeasurable (μ := P.prod (Measure.pi fun _ => cutLaw M))
      (f := fun q : (Fin n → ℝ) × Tree (Fin M → ℝ) => lastCost (binLossOf f q.1) q.2 ((J:ℝ)/k) (((J:ℝ)+1)/k))
      (by rw [(pr J).map_eq]; exact (i2 J.2).aestronglyMeasurable)
    rw [(pr J).map_eq] at h2
    exact h2.symm
  rw [h1, step_integral (fun J => windowRisk M f n ((J:ℝ)/k) (1/k)) hk,
    Finset.sum_range fun J : ℕ => windowRisk M f n ((J:ℝ)/k) (1/k)]

/-- The windows of the starting bins. -/
theorem blocks_zoom {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) (hL : 0 < L) (hlim : Tendsto k atTop atTop)
    (hc : Tendsto (fun n : ℕ => (n:ℝ)/(k n:ℝ)^3) atTop (𝓝 L)) (hx : x ∈ Ico (0:ℝ) 1) :
    Zoom (fun n => (⌊(k n:ℝ)*x⌋₊:ℝ)/k n) (fun n => 1/(k n:ℝ)) x L where
  pos n := by have : (0:ℝ) < k n := by exact_mod_cast hk n
              positivity
  left n := by positivity
  right n := block_right (floor_lt hx (hk n))
  mem n := ⟨floor_left hx.1 (hk n), by rw [← add_div]; exact floor_right x (hk n)⟩
  lim := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlim)
  cube := hc.congr fun n => by rw [div_pow, one_pow, mul_one_div]
  many := by
    have h1 : Tendsto (fun n => (k n:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hlim)
    refine (hc.pos_mul_atTop hL h1).congr fun n => ?_
    have : (0:ℝ) < k n := by exact_mod_cast hk n
    field_simp

/-- **The mean loss from k equal bins**, when n/k³ tends to L. -/
theorem startRisk_limit (hD : Dens f g) {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) (hL : 0 < L)
    (hlim : Tendsto k atTop atTop) (hc : Tendsto (fun n : ℕ => (n:ℝ)/(k n:ℝ)^3) atTop (𝓝 L)) :
    Tendsto (fun n => n * startRisk M f n (k n) / k n) atTop (𝓝 (∫ x in (0:ℝ)..1, modelCost M (L*g x^2) (f x))) := by
  have hf : Integrable f unitVol := ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  let W (n J : ℕ) : ℝ := windowRisk M f n ((J:ℝ)/k n) (1/k n)
  have eR (n J : ℕ) : rootBound f g n ((J:ℝ)/k n) (1/k n) = oneBin f g (k n) n J := by
    have : (0:ℝ) < k n := by exact_mod_cast hk n
    rw [rootBound, oneBin, ← add_div]; field_simp
  have mem (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) := windowRisk_mem (M := M) hD n (l := (⌊(k n:ℝ)*x⌋₊:ℝ)/k n)
    (w := 1/(k n:ℝ)) (by have : (0:ℝ) < k n := by exact_mod_cast hk n
                         positivity) (by positivity) (block_right (floor_lt hx (hk n)))
  have ico : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := (ae_hasDeriv hD).mono fun x hx => hx.1
  have hG : ∫ x, (L * g x ^ 2 + f x) ∂unitVol = L * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1 ⊢
    rw [integral_add (hg.const_mul _) hf, integral_const_mul]
    exact congrArg _ h1
  have h := pratt (μ := unitVol) (φ := fun n x => W n ⌊(k n:ℝ)*x⌋₊) (G := fun n x => oneBin f g (k n) n ⌊(k n:ℝ)*x⌋₊)
    (φ' := fun x => modelCost M (L*g x^2) (f x)) (G' := fun x => L * g x ^ 2 + f x)
    (fun n => (step_measurable (W n) (k n)).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf) (fun n => ico.mono fun x hx => (mem n hx).1)
    (fun n => ico.mono fun x hx => (mem n hx).2.trans_eq (eR n _)) ?_ ?_ ?_
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (startRisk_eq hD hn (hk n)).2.symm
  · filter_upwards [ae_hasDeriv hD] with x hx
    exact point_limit hD (blocks_zoom hk hL hlim hc hx.1) hx.2.1 hx.2.2
  · filter_upwards [ae_hasDeriv hD] with x hx
    refine (rootBound_tendsto hD (blocks_zoom hk hL hlim hc hx.1) hx.2.2).congr fun n => eR n _
  · rw [hG]
    have h1 := (hc.mul_const (∫ x in (0:ℝ)..1, g x^2)).add_const 1
    exact h1.congr fun n => (oneBin_integral hD (hk n) n).symm

/-! ### The local model and the constant -/

theorem final_integrable {l : ℝ} (hl : 0 < l) :
    Integrable (fun p : Path × Tree (Fin M → ℝ) => final p.1 p.2 0 l) (wiener.prod (cutLaw M)) := by
  have good : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂wiener.prod (cutLaw M), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have fm : Measurable fun p : Path × Tree (Fin M → ℝ) => final p.1 p.2 0 l :=
    final_meas measurable_fst measurable_snd measurable_const measurable_const
  refine ⟨fm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (good.mono fun p hp => final_nonneg hp hl),
    lintegral_prod_symm _ fm.ennreal_ofReal.aemeasurable]
  exact total_lt hl

/-- The local model on [0,1] is the model of slope and height one on a longer interval. -/
theorem modelCost_eq {l : ℝ} (hl : 0 < l) (hβ : 0 < β) (h : α = β*l^3) : modelCost M α β = β * meanCost M l := by
  rw [meanCost, integral_prod_symm _ (final_integrable hl), ← integral_const_mul, modelCost]
  refine integral_congr_ae (inside_ae.mono fun V hV => ?_)
  have hm : Measurable fun W : Path => lastCost (mix α β W) V 0 1 :=
    lastCost_measurable (fun s t => mix_meas α β measurable_id _ _ measurable_const measurable_const) V 0 1
  have law := Penalised.Extreme.Fast.WienerClock.law (a := 0) (d := l) le_rfl hl
  change ∫ W : Path, lastCost (mix α β W) V 0 1 ∂wiener = β * ∫ W : Path, final W V 0 l ∂wiener
  rw [← integral_const_mul]
  conv_lhs => rw [← law.map_eq]
  rw [integral_map law.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [lastCost_map (K := cost U) (l := 0) (w := l) hβ hV fun s t hs hst _ => ?_, zero_add, lastCost_model]
  have ht : 0 ≤ t := hs.trans hst.le
  have hp := sub_pos.mpr hst
  simp only [mix, cost, Penalised.Extreme.Fast.WienerClock.look, ContinuousMap.coe_mk, max_eq_left hs, max_eq_left ht, zero_add, h]
  rw [← sub_div, div_pow, Real.sq_sqrt hl.le, show l*t - l*s = l*(t-s) by ring]
  field_simp
  ring

end OracleCount.RandomCuts
