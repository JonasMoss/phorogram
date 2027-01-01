module

public import EdgePlaces.Conj
import Mathlib.Tactic

/-! # Long budgets for a general curve: lower bound

Let ψ be a cost per natural length that comes down to C like c r^(-p) (`EndLaw`). No density ρ makes
∫ θ f ψ(ν ρ/θ) - C ∫ θ f smaller than about c ν^(-p) I_p^(1+p) (`ends_lower`).

The proof uses the price of `best_edges` at each point. Where r is small, ψ is above C by a fixed
amount m, and this is more than the price asks for, except where f is small. The exceptional set
{f ≤ a} has a that tends to zero, and the integral of θ f^(1/(1+p)) over it vanishes. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot GridGeneral ScoreWeight
variable {f ρ : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} {a b c C k m p s ν κ R N : ℝ}

/-- A curve that comes down to C like c r^(-p). -/
structure EndLaw (ψ : ℝ → ℝ≥0∞) (C c p : ℝ) : Prop where
  base : 0 ≤ C
  pos : 0 < c
  power : 0 < p
  /-- r^p (ψ(r) - C) → c. -/
  lim : Tendsto (fun r : ℝ => r^p * ((ψ r).toReal - C)) atTop (𝓝 c)
  /-- ψ stays away from C on every bounded range of r. -/
  above : ∀ R : ℝ, ∃ m > 0, ∀ r, 0 ≤ r → r ≤ R → ENNReal.ofReal (C + m) ≤ ψ r
  /-- With few edges the cost is at most of the order of the bias. -/
  below : ∃ A : ℝ, ∀ r, 0 < r → ψ r ≤ ENNReal.ofReal (C + A * (r^(-p) + r^(-2:ℝ)))

theorem EndLaw.ne_top (E : EndLaw ψ C c p) {r : ℝ} (hr : 0 < r) : ψ r ≠ ⊤ := by
  obtain ⟨A, h⟩ := E.below
  exact ((h r hr).trans_lt ENNReal.ofReal_lt_top).ne

/-- ψ is above C + κ r^(-p) for large r. -/
theorem EndLaw.low (E : EndLaw ψ C c p) (h : κ < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r, R < r → ENNReal.ofReal (C + κ * r^(-p)) ≤ ψ r := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (E.lim.eventually_const_lt h)
  refine ⟨max R 0, le_max_right _ _, fun r hr => ENNReal.ofReal_le_of_le_toReal ?_⟩
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have h1 := hR r ((le_max_left _ _).trans hr.le)
  have h2 := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hr0.le (-p))
  rw [mul_right_comm, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul] at h2
  linarith

/-- W = a b^(1/(1+p)) where b is not too small, else 0. -/
def cutW (κ m p k W b : ℝ) : ℝ := if κ * ((1+p) * k^(-p)) ≤ m * b^(p/(1+p)) then W else 0

/-- **One point.** The loss at s edges per length plus their price. -/
theorem ends_point (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hp : 0 < p) (hm : 0 < m)
    (h1 : ∀ r, 0 ≤ r → r ≤ R → ENNReal.ofReal (C + m) ≤ ψ r)
    (h2 : ∀ r, R < r → ENNReal.ofReal (C + κ * r^(-p)) ≤ ψ r) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hk : 0 < k) (hs : 0 ≤ s) :
    ENNReal.ofReal (κ * ((1+p) * k^(-p)) * cutW κ m p k (a*b^(1/(1+p))) b + C*(a*b)) ≤
      ENNReal.ofReal (a*b) * ψ (s/a) + ENNReal.ofReal (κ * (p*k^(-(1+p))) * s) := by
  have hz : cutW κ m p k 0 b = 0 := by simp [cutW]
  rcases ha.eq_or_lt with rfl | ha
  · simp [hz]
  have hb := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  have hP : 0 ≤ κ * (p*k^(-(1+p))) * s := by positivity
  have hQ : 0 ≤ κ * ((1+p) * k^(-p)) := by positivity
  have hW : cutW κ m p k (a*b^(1/(1+p))) b ≤ a*b^(1/(1+p)) := by
    unfold cutW; split_ifs
    · exact le_rfl
    · positivity
  rcases le_or_gt (s/a) R with h3 | h3
  · refine le_trans ?_ (le_add_right (mul_le_mul_right (h1 _ (by positivity) h3) _))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : κ * ((1+p) * k^(-p)) * cutW κ m p k (a*b^(1/(1+p))) b ≤ m*(a*b) := by
      unfold cutW; split_ifs with h5
      · have h6 : b^(p/(1+p)) * b^(1/(1+p)) = b := by
          rw [← Real.rpow_add hb, ← add_div, add_comm p 1, div_self (by positivity), Real.rpow_one]
        calc _ ≤ m * b^(p/(1+p)) * (a*b^(1/(1+p))) :=
              mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = m*(a*(b^(p/(1+p)) * b^(1/(1+p)))) := by ring
          _ = _ := by rw [h6]
      · rw [mul_zero]; positivity
    linarith
  · have hs' : 0 < s := (div_pos_iff_of_pos_right ha).1 (hR.trans_lt h3)
    refine le_trans ?_ (add_le_add (mul_le_mul_right (h2 _ h3) _) le_rfl)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hP]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := real_split hp ha hb hk hs'
    have h5 := mul_le_mul_of_nonneg_left (tangent hp (y := s/(k*(a*b^(1/(1+p))))) (by positivity)).1
      (show 0 ≤ k^(-p)*(a*b^(1/(1+p))) by positivity)
    rw [← h4] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hκ
    have h7 := mul_le_mul_of_nonneg_left hW hQ
    linarith

/-- The integral of the cut weight tends to I_p as the price goes down. -/
theorem cutW_near (h : H1Density f) (hp : 0 < p) (hκ : 0 ≤ κ) (hm : 0 < m) {y : ℝ≥0∞}
    (hy : y < edgeInt f p) :
    ∀ᶠ k : ℝ in atTop, y < ∫⁻ x, ENNReal.ofReal (cutW κ m p k (edgeW f p x) (f x)) ∂unitVol := by
  have hmono {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') {W b : ℝ} (hW : 0 ≤ W) :
      cutW κ m p k W b ≤ cutW κ m p k' W b := by
    have h1 : κ * ((1+p) * k'^(-p)) ≤ κ * ((1+p) * k^(-p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hk hkk (neg_nonpos.2 hp.le)) (by positivity)) hκ
    unfold cutW
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h1.trans h2) h3
    · exact hW
    · exact le_rfl
  have hmeas (k : ℝ) : AEMeasurable (fun x => ENNReal.ofReal (cutW κ m p k (edgeW f p x) (f x)))
      unitVol := by
    have h1 : AEMeasurable (fun x => m * (f x)^(p/(1+p))) unitVol :=
      ((h1_aemeas h).snd.pow_const _).const_mul m
    refine AEMeasurable.ennreal_ofReal ?_
    have h2 : Measurable fun q : ℝ × ℝ => if κ * ((1+p) * k^(-p)) ≤ q.1 then q.2 else 0 :=
      Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const
    exact h2.comp_aemeasurable (h1.prodMk (edgeW_meas h p))
  have hlim : edgeInt f p =
      ⨆ i : ℕ, ∫⁻ x, ENNReal.ofReal (cutW κ m p ((i:ℝ)+1) (edgeW f p x) (f x)) ∂unitVol := by
    rw [← lintegral_iSup' (fun i => hmeas _)]
    · refine lintegral_congr_ae ?_
      filter_upwards [h1_ae h, edgeW_eq h p, edgeW_nonneg h p] with x h1 h2 h4
      refine le_antisymm ?_ (iSup_le fun i => ENNReal.ofReal_le_ofReal ?_)
      · rcases h1.1.eq_or_lt with h3 | h3
        · rw [h2, theta_zero h3.symm, zero_mul, ENNReal.ofReal_zero]; exact zero_le
        · have h5 : Tendsto (fun i : ℕ => κ * ((1+p) * ((i:ℝ)+1)^(-p))) atTop (𝓝 0) := by
            have := (((tendsto_rpow_neg_atTop hp).comp (tendsto_atTop_add_const_right _ (1:ℝ)
              tendsto_natCast_atTop_atTop)).const_mul (1+p)).const_mul κ
            simpa using this
          obtain ⟨i, hi⟩ := (h5.eventually_le_const
            (show 0 < m * (f x)^(p/(1+p)) by positivity)).exists
          refine le_iSup_of_le i ?_
          rw [cutW, ite_eq_left hi]
      · unfold cutW; split_ifs
        · exact le_rfl
        · exact h4
    · filter_upwards [edgeW_nonneg h p] with x h1 i j hij
      exact ENNReal.ofReal_le_ofReal (hmono (by positivity) (by gcongr) h1)
  rw [hlim] at hy
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 hy
  filter_upwards [eventually_ge_atTop ((i:ℝ)+1)] with k hk
  exact hi.trans_le (lintegral_mono_ae ((edgeW_nonneg h p).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (hmono (by positivity) hk hx)))

theorem free_int (h : H1Density f) : Integrable (fun x => theta f x * f x) unitVol := by
  refine (freeW_int h).congr ?_
  filter_upwards [h1_ae h] with x ⟨h1, h2⟩
  unfold freeW
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
  · rcases (abs_nonneg (deriv f x)).eq_or_lt with h4 | h4
    · simp [theta, ← h4]
    · rw [mul_comm]; exact (unitOf_mul h4 h3).symm

theorem free_nonneg (h : H1Density f) : ∀ᵐ x ∂unitVol, 0 ≤ theta f x * f x := by
  filter_upwards [theta_nonneg h, h1_ae h] with x h1 h2 using mul_nonneg h1 h2.1

/-- **Lower bound for every density of edges at once.** Here κ < c and N < I_p, also if I_p = ∞. -/
theorem ends_lower (E : EndLaw ψ C c p) (h : H1Density f) (hκ : 0 ≤ κ) (hκc : κ < c) (hN : 0 < N)
    (hN' : ENNReal.ofReal N < edgeInt f p) :
    ∀ᶠ ν : ℝ in atTop, ENNReal.ofReal
      (C * ∫ x, theta f x * f x ∂unitVol + κ * N^(1+p) * ν^(-p)) ≤ leastLoss f ψ ν := by
  have hp := E.power
  obtain ⟨R, hR, h2⟩ := E.low hκc
  obtain ⟨m, hm, h1⟩ := E.above R
  have hk : Tendsto (fun ν : ℝ => ν / N) atTop atTop := tendsto_id.atTop_div_const hN
  filter_upwards [hk.eventually (cutW_near h hp hκ hm hN'), eventually_gt_atTop 0] with ν h3 hν
  refine le_iInf fun ⟨ρ, hρ⟩ => ?_
  have hk0 := div_pos hν hN
  set Q := κ * ((1+p) * (ν/N)^(-p)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set F := fun x => cutW κ m p (ν/N) (edgeW f p x) (f x) with hF
  have hF0 : ∀ᵐ x ∂unitVol, 0 ≤ F x := (edgeW_nonneg h p).mono fun x hx => by
    simp only [hF, cutW]; split_ifs
    · exact hx
    · exact le_rfl
  have hpr : ∫⁻ x, ENNReal.ofReal (κ * (p*(ν/N)^(-(1+p))) * (ν * ρ x)) ∂unitVol =
      ENNReal.ofReal (κ * (p*(ν/N)^(-(1+p))) * ν) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hρ.int.const_mul ν).const_mul _)
      (hρ.nonneg.mono fun x hx => mul_nonneg (by positivity) (mul_nonneg hν.le hx)),
      integral_const_mul, integral_const_mul, hρ.mass, mul_one]
  have h4 : ENNReal.ofReal (Q * N) + ENNReal.ofReal (C * ∫ x, theta f x * f x ∂unitVol) ≤
      curveLoss f ψ (fun x => ν * ρ x / theta f x) +
        ENNReal.ofReal (κ * (p*(ν/N)^(-(1+p))) * ν) := by
    have e2 : ENNReal.ofReal (C * ∫ x, theta f x * f x ∂unitVol) =
        ∫⁻ x, ENNReal.ofReal (C * (theta f x * f x)) ∂unitVol := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((free_int h).const_mul C)
        ((free_nonneg h).mono fun x hx => mul_nonneg E.base hx)]
    have e1 : ENNReal.ofReal (Q * N) ≤ ∫⁻ x, ENNReal.ofReal (Q * F x) ∂unitVol := by
      simp_rw [ENNReal.ofReal_mul hQ0]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right h3.le _
    rw [e2, ← hpr, curveLoss, ← lintegral_add_right' _
      (((hρ.int.aestronglyMeasurable.aemeasurable.const_mul ν).const_mul _).ennreal_ofReal)]
    refine (add_le_add e1 le_rfl).trans ?_
    rw [← lintegral_add_right' _
      ((free_int h).const_mul C).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [edgeW_eq h p, theta_nonneg h, h1_ae h, hρ.nonneg, free_nonneg h, hF0]
      with x h5 h6 h7 h8 h9 h10
    rw [← ENNReal.ofReal_add (mul_nonneg hQ0 h10) (mul_nonneg E.base h9)]
    have := ends_point E.base hκ hp hm h1 h2 hR h6 h7.1 theta_zero hk0 (mul_nonneg hν.le h8)
    rwa [← h5] at this
  have hJ : 0 ≤ C * ∫ x, theta f x * f x ∂unitVol :=
    mul_nonneg E.base (integral_nonneg_of_ae (free_nonneg h))
  have e3 : Q * N + C * ∫ x, theta f x * f x ∂unitVol =
      (C * ∫ x, theta f x * f x ∂unitVol + κ * N^(1+p) * ν^(-p)) + κ * (p*(ν/N)^(-(1+p))) * ν := by
    rw [hQ]; linear_combination κ * balance (p := p) hν hN
  rw [← ENNReal.ofReal_add (by positivity) hJ, e3,
    ENNReal.ofReal_add (by positivity) (by positivity)] at h4
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4

end OracleCount.EdgePlaces
