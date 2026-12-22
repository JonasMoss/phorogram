import PilotRisk

namespace Phorograms.Pilot
open MeasureTheory ProbabilityTheory Histogram Filter Topology
noncomputable section

def pilotCells (L : ℕ) := ⌊(L : ℝ)^((1:ℝ)/5)⌋₊
def floorSize (L : ℕ) := (L : ℝ)^((-1:ℝ)/10)

lemma schedule_bounds {L : ℕ} (hL : 32 ≤ L) :
    2 ≤ pilotCells L ∧ 0 < floorSize L ∧ floorSize L ≤ 1 ∧
    1/(pilotCells L : ℝ)^2 ≤ 4*floorSize L^4 ∧
    (pilotCells L : ℝ)^3/L ≤ floorSize L^4 ∧
    (pilotCells L : ℝ)/L ≤ floorSize L^4 := by
  have hl : (32:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  let x := (L:ℝ)^((1:ℝ)/5)
  have hx : 0 < x := by unfold x; positivity
  have eq : x^5 = (L:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra! he
    have h := pow_lt_pow_left₀ he hx.le (by decide : (5:ℕ) ≠ 0)
    rw [eq] at h
    norm_num at h
    linarith
  let k := pilotCells L
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hx2)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hlo : (k:ℝ) ≤ x := Nat.floor_le hx.le
  have hhi : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have ed : floorSize L ^ 4 = 1/x^2 := by
    unfold floorSize x
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
      one_div, ← Real.rpow_neg hp.le]
    norm_num
  have hδ : 0 < floorSize L := by unfold floorSize; positivity
  refine ⟨hk,hδ,Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num),?_⟩
  rw [ed]
  have hk0 : (0:ℝ) < k := by linarith
  have h3 : (k:ℝ)^3/L ≤ 1/x^2 := by
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ hk0.le hlo 3) hp.le).trans
    rw [← eq]
    apply le_of_eq
    field_simp
  refine ⟨?_, h3, le_trans (div_le_div_of_nonneg_right ?_ hp.le) h3⟩
  · change 1/(k:ℝ)^2 ≤ _
    field_simp
    nlinarith
  · change (k:ℝ) ≤ (k:ℝ)^3
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)^2 - 1 by nlinarith) hk0.le]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L N : ℕ} {X : Fin L → Ω → ℝ} {Y : Fin N → Ξ → ℝ}
  {f g d : ℝ → ℝ} {r : ℝ}

theorem scheduled_errors (hL : 32 ≤ L) (H : Density f g) (H2 : Second g d)
    (S : Sample μ X f) :
    μ[ise X f (pilotCells L)] ≤ (4*(∫ x in (0:ℝ)..1, g x^2)+1)*floorSize L^4 ∧
    μ[slopeISE X g (pilotCells L)] ≤ (16+64*(∫ x in (0:ℝ)..1, d x^2))*floorSize L^4 := by
  obtain ⟨hk,_,_,h1,h2,h3⟩ := schedule_bounds hL
  have hp : 0 < L := by omega
  have hg := mul_le_mul_of_nonneg_left h1
    (intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun x _ => sq_nonneg (g x)))
  have hd := mul_le_mul_of_nonneg_left h1
    (intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun x _ => sq_nonneg (d x)))
  constructor
  · apply (mise hp H S (pilotCells L) (by omega)).2.trans
    simp only [div_eq_mul_inv] at hg h3 ⊢
    linarith only [hg,h3]
  · apply (slope_risk hp S H H2 hk).2.trans
    simp only [div_eq_mul_inv] at hd h2 ⊢
    linarith only [hd,h2]

theorem scheduled_risk (hL : 32 ≤ L) (hN : 0 < N)
    (H : Density f g) (H2 : Second g d) (S : Sample μ X f) (T : Sample ν Y f)
    (hr : 0 < r) (hn : r^3 = N)
    (G : Ω → Grid) (A : ∀ ω, Refinement (G ω) r (1/pilotCells L) (floorSize L))
    (tiles : ∀ ω, Aligned X ω (pilotCells L) (A ω))
    (u : Ω → ℕ → ℝ) {M base : ℝ}
    (hu : ∀ ω j, j < (G ω).m → floorSize L ≤ u ω j ∧ u ω j ≤ M)
    (hc : ∀ ω, Refinement.designCost (G ω) f g (u ω) ≤ base)
    (hi : Integrable (fun ω => r^2 * ν[(G ω).error Y f]) μ) :
    (∫ ω, r^2 * ν[(G ω).error Y f] ∂μ) ≤
      Refinement.upper (floorSize L) base (∫ x in (0:ℝ)..1, g x ^ 2)
        (1/(r*(1/pilotCells L))) M
        ((4*(∫ x in (0:ℝ)..1, g x^2)+1)*floorSize L^4)
        ((16+64*(∫ x in (0:ℝ)..1, d x^2))*floorSize L^4) := by
  obtain ⟨hk,hd,h1,_⟩ := schedule_bounds hL
  have hk' : 0 < pilotCells L := by omega
  have hp : 0 < L := by omega
  obtain ⟨bu,bv⟩ := scheduled_errors hL H H2 S
  apply average_bound hd hi (mise hp H S _ hk').1 (slope_risk hp S H H2 hk).1 bu bv
  apply Filter.Eventually.of_forall
  intro ω
  exact (A ω).conditional_bound hr (by positivity) hd h1 H hN T hn (u ω) (hu ω) (hc ω)
    (tiled_loss (tiles ω).heights H.hf H.hf2).le (tiled_loss (tiles ω).slopes H.hd H.hd2).le

lemma floor_vanishes {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) :
    Tendsto (fun n => floorSize (l n)) atTop (𝓝 0) := by
  unfold floorSize
  simp_rw [neg_div]
  exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1:ℝ)/10)).comp
    (tendsto_natCast_atTop_atTop.comp hl)

lemma rounding_vanishes {l : ℕ → ℕ} {R : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 < R n ∧ (l n : ℝ) ≤ R n ^ 3) :
    Tendsto (fun n => 1 / (R n * (1/(pilotCells (l n) : ℝ)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (l n : ℝ) ^ (-((2:ℝ)/15))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2:ℝ)/15)).comp
      (tendsto_natCast_atTop_atTop.comp hl)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hr] with n hn
    have := hn.1
    positivity
  filter_upwards [hr, hl.eventually (eventually_ge_atTop 1)] with n hn h
  have hp : 0 < (l n : ℝ) := by exact_mod_cast h
  have hc : (l n : ℝ)^((1:ℝ)/3) ≤ R n := by
    have he : ((l n : ℝ)^((1:ℝ)/3))^3 = (l n:ℝ) := by
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    by_contra! hlt
    have hx := pow_lt_pow_left₀ hlt hn.1.le (by decide : (3:ℕ) ≠ 0)
    exact (not_lt.mpr hn.2) (hx.trans_eq he)
  rw [show -((2:ℝ)/15) = 1/5 - 1/3 by norm_num, Real.rpow_sub hp, one_div, one_div,
    mul_inv_rev, inv_inv, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hc

end
end Phorograms.Pilot
