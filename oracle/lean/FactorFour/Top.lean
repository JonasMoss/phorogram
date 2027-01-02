module
public import FactorFour.Law
public import FactorFour.Sample
import Mathlib.Tactic

/-! The best value over the window for a general noise field, and its mean in the coupled
experiment. Brownian scaling puts the price b of the excess loss into a factor b^(-1/3). -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear HaarRisk Information
variable {k n : ℕ} {w η a m b : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ}

theorem scale_top : Tendsto widthScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop

/-- The spot that the displacement h assigns to cut j. -/
def spot (hw : 0 < w) (hη : Room k w P.s η) (h : Loc k η) (j : Fin (k+1)) : Spot P.s η :=
  ⟨(j,h.val j),(norm_le_pi_norm _ j).trans h.2.2,
    mem01 hw.le (hη.mem _ h.2.1 h.2.2) j⟩

/-- Weighted noise minus b times the scaled excess loss. -/
def net (P : Problem k) (hw : 0 < w) (hη : Room k w P.s η) (m b : ℝ) (v : Spot P.s η → ℝ)
    (h : Loc k η) : ℝ :=
  ∑ j, P.coef j * v (spot hw hη h j) - b * (m^2 * excess P (P.s + disp h))

def top (P : Problem k) (hw : 0 < w) (hη : Room k w P.s η) (m b : ℝ) (v : Spot P.s η → ℝ) : ℝ :=
  ⨆ h : Loc k η, net P hw hη m b v h

theorem net_meas (hw : 0 < w) (hη : Room k w P.s η) (m b : ℝ) (h : Loc k η) :
    Measurable fun v => net P hw hη m b v h := by
  unfold net
  exact (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_pi_apply (spot hw hη h j)).const_mul _).sub_const _

theorem top_meas (hw : 0 < w) (hη : Room k w P.s η) (m b : ℝ) : Measurable (top P hw hη m b) :=
  Measurable.iSup fun h => net_meas hw hη m b h

/-- The size of the limit at price b. -/
def shrink (b : ℝ) : ℝ := b ^ (-1/3:ℝ)

theorem shrink_pos (hb : 0 < b) : 0 < shrink b := Real.rpow_pos_of_pos hb _

theorem net_path (hw : 0 < w) (hη : Room k w P.s η) (hb : 0 < b) (m : ℝ) (p : Paths k)
    (h : Loc k η) : net P hw hη m b (pathField P.f P.s η m (shrink b) p) h =
      shrink b * payoff P (m/shrink b^2) p (disp h) := by
  have hs := shrink_pos hb
  have he : b = 1/shrink b^3 := by
    unfold shrink
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num [Real.rpow_neg_one]
  generalize hσ : shrink b = σ at *
  unfold net payoff
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold pathField spot disp
    ring
  · rw [he]; field_simp

theorem top_path (hw : 0 < w) (hη : Room k w P.s η) (hb : 0 < b) (m : ℝ) (p : Paths k) :
    top P hw hη m b (pathField P.f P.s η m (shrink b) p) =
      shrink b * window P η (m/shrink b^2) p := by
  unfold top window
  simp_rw [net_path hw hη hb]
  exact (Real.mul_iSup_of_nonneg (shrink_pos hb).le _).symm

/-- The mean of the Gaussian problem at scale m and price b. -/
def value (P : Problem k) (η m b : ℝ) : ℝ :=
  shrink b * ∫ p, window P η (m/shrink b^2) p ∂paths k

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

theorem noise_law (hf : Density P.f) (hw : 0 < w) (hs : P.s ∈ Cuts k w) (hη : Room k w P.s η)
    (h : CountComparison μ P.f n r X Y D Z) (hm : 1 ≤ widthScale n) {σ : ℝ} (hσ : 0 < σ) :
    MeasurePreserving (fun ω => sampleField P.s η (widthScale n) (Y ω)) μ
      ((paths k).map (pathField P.f P.s η (widthScale n) σ)) := by
  let m := widthScale n
  have hg := density_clock hf.h1 m hm
  refine ⟨(sampleField_meas m).comp h.noise.measurable, ?_⟩
  rw [← Function.comp_def (f := sampleField P.s η m) (g := Y), ← Measure.map_map
    (sampleField_meas m) h.noise.measurable, h.noise.map_eq,
    Measure.map_map (sampleField_meas m) (Measurable.of_eval hg.measurable)]
  apply field_law hf hw hs hη hg (lt_of_lt_of_le zero_lt_one hm) hσ
  intro t ht
  rw [whiteClock,whiteEnd_eq ht]
  simp only [densityAmp,Real.sq_sqrt (hf.h1.dens.nonneg _)]
  rfl

theorem gaussian_value (hf : Density P.f) (hw : 0 < w) (hs : P.s ∈ Cuts k w) (hη : Room k w P.s η)
    {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (hE : Integrable E (paths k))
    (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p)
    (h : CountComparison μ P.f n r X Y D Z) (hm : 1 ≤ widthScale n) (hb : 0 < b) :
    let m := widthScale n
    let V := fun ω => sampleField P.s η m (Y ω)
    Integrable (fun ω => top P hw hη m b (V ω)) μ ∧
    (∫ ω, top P hw hη m b (V ω) ∂μ) = value P η m b ∧
    ∀ᵐ ω ∂μ, ∀ h, net P hw hη m b (V ω) h ≤ top P hw hη m b (V ω) := by
  let m := widthScale n
  let σ := shrink b
  have hσ : 0 < σ := shrink_pos hb
  have hp := noise_law hf hw hs hη h hm hσ
  have hq : MeasurePreserving (pathField P.f P.s η m σ) (paths k)
    ((paths k).map (pathField P.f P.s η m σ)) := ⟨pathField_meas _ _,rfl⟩
  have hg := (top_meas (P := P) hw hη m b).aestronglyMeasurable
    (μ := (paths k).map (pathField P.f P.s η m σ))
  refine ⟨(hp.integrable_comp hg).mpr ((hq.integrable_comp hg).mp ?_), ?_, ?_⟩
  · exact ((window_int hd hE ht hη.pos (m/σ^2)).const_mul σ).congr
      (ae_of_all _ fun p => (top_path hw hη hb m p).symm)
  · rw [mp_int hp hg,← mp_int hq hg]
    unfold σ
    simp_rw [top_path hw hη hb]
    rw [integral_const_mul]
    rfl
  · refine hp.quasiMeasurePreserving.ae (show ∀ᵐ v ∂(paths k).map (pathField P.f P.s η m σ),
      ∀ h, net P hw hη m b v h ≤ top P hw hη m b v from ?_)
    refine (ae_map_iff (pathField_meas m σ).aemeasurable ?_).mpr ?_
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun h => measurableSet_le (net_meas hw hη m b h) (top_meas hw hη m b)
    · filter_upwards [ht] with p hp h
      rw [net_path hw hη hb,top_path hw hη hb]
      exact mul_le_mul_of_nonneg_left (le_ciSup (hp.bdd hd _) h) hσ.le

theorem value_limit (hf : Density P.f) (hD : ContinuousOn P.D (Cuts k w)) (hη : Room k w P.s η)
    (hQ : Approx P Q) {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (hE : Integrable E (paths k))
    (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p) (hb : 0 < b) :
    Tendsto (fun n : ℕ => value P η (widthScale n) b) atTop (𝓝 (shrink b * constant P Q)) := by
  refine (window_mean hf hD hη hQ hd hE ht ?_).const_mul _
  exact scale_top.atTop_div_const (pow_pos (shrink_pos hb) 2)

end OracleCount.FactorFour
