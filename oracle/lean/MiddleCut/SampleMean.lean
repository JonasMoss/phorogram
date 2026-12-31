import MiddleCut.BlockMean
import HaarRisk.KmtCoupling

/-! # The mean charge of a block of the sample -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.HaarRisk OracleCount.GeneralPilot OracleCount.Information
open OracleCount.Penalised.Local (wiener)

variable {C c : ℝ} {f : ℝ → ℝ} {n : ℕ} {l r σ : ℝ}

/-- The share of the mass of (l,r) that lies left of the fraction p. -/
def share (F : ℝ → ℝ) (l r p : ℝ) : ℝ := (F (l+(r-l)*p) - F l)/(F r - F l)

/-- The error of the counts in a block, in standard units. -/
def path (f : ℝ → ℝ) (X : Fin n → ℝ) (l r p : ℝ) : ℝ :=
  √(n:ℝ)*massErr f X l (l+(r-l)*p)/√(prim f r - prim f l)

theorem mass_meas (l r : ℝ) : Measurable fun X : Fin n → ℝ => sampleMass X l r := by
  unfold sampleMass
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) measurable_const)) measurable_const measurable_const

theorem path_meas (f : ℝ → ℝ) (l r p : ℝ) : Measurable fun X : Fin n → ℝ => path f X l r p :=
  (((mass_meas _ _).sub_const _).const_mul _).div_const _

theorem sample_mean (hk : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c) (hf : H1Density f) (hn : 0 < n)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hd : 0 < prim (ext f) r - prim (ext f) l) (hσ : σ = 1 ∨ σ = -1) (N : ℕ) :
    |∫ X, dueOf N (fun p => σ*path (ext f) X l r p) ∂sampleLaw f n - ∫ W, due N W ∂wiener| ≤
      12*(2*N+3)*(2*√(kmtRate C c n/(widthScale n*(prim (ext f) r - prim (ext f) l))) + √(prim (ext f) r - prim (ext f) l)) +
        12*∑ i ∈ Finset.range (N+1), √|share (prim (ext f)) l r (spot i) - spot i| := by
  obtain ⟨Ω,_,μ,_,U,B,D,hU,hB,hD,hpos,hdiff,ht⟩ := hk n hn
  set F := prim (ext f)
  set d := F r - F l with hdd
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hi,hb⟩ := kmt_rate hn hC hc hD hpos ht
  have mono : Monotone F := hf.dens.mono
  have F01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : F x ∈ Icc (0:ℝ) 1 :=
    ⟨(prim_zero (f := ext f)).symm.trans_le (mono h0), (mono h1).trans_eq hf.dens.prim_one⟩
  have hlm := F01 hl (hlr.le.trans hr)
  have hrm := F01 (hl.trans hlr.le) hr
  have w := sub_pos.mpr hlr
  have upt {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : l ≤ l+(r-l)*p ∧ l+(r-l)*p ≤ r :=
    ⟨by have := mul_nonneg w.le hp.1; linarith, by have := mul_le_of_le_one_right w.le hp.2; linarith⟩
  have hκ : ∀ p ∈ Icc (0:ℝ) 1, share F l r p ∈ Icc (0:ℝ) 1 := fun p hp => by
    have h1 := mono (upt hp).1
    have h2 := mono (upt hp).2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have κ1 : share F l r 1 = 1 := by unfold share; rw [mul_one, add_sub_cancel]; exact div_self hd.ne'
  have law := (quantSample_law hf n).comp hU
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr n0
  have sd : 0 < √d := Real.sqrt_pos.mpr hd
  have hsn := Real.sq_sqrt n0.le
  have hD1 : Integrable D μ := by
    refine ((integrable_const (1:ℝ)).add hi).mono' hD.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hpos ω)]; change D ω ≤ 1 + D ω^2; nlinarith [sq_nonneg (D ω - 1)]
  have key := block_mean (y := fun ω p => path (ext f) (quantSample f (U ω)) l r p) (E := fun ω => 2/(√(n:ℝ)*√d)*D ω)
    (a := F l) (d := d) hB hlm.1 hd (by linarith [hrm.2]) hσ hκ κ1 N
    (fun p _ => (path_meas _ _ _ _).comp law.measurable) (hD1.const_mul _) (by
      filter_upwards [hdiff, hU.quasiMeasurePreserving.ae (uniformTime_mem n)] with ω h1 h2
      intro p hp
      have u1 := (upt hp).1
      have u2 := (upt hp).2
      set u := l+(r-l)*p
      have mu : u ∈ Icc (0:ℝ) 1 := ⟨hl.trans u1, u2.trans hr⟩
      have ml : l ∈ Icc (0:ℝ) 1 := ⟨hl, hlr.le.trans hr⟩
      have e1 : F l + d*share F l r p = F u := by unfold share; change F l + d*((F u - F l)/d) = _; field_simp; ring
      have a1 := h1 _ (F01 mu.1 mu.2)
      have a2 := h1 _ hlm
      rw [e1]
      have e2 : path (ext f) (quantSample f (U ω)) l r p - (√d)⁻¹*(B (F u) ω - B (F l) ω) =
          1/(√(n:ℝ)*√d)*((n*(leftCDF (U ω) (F u) - F u) - √(n:ℝ)*B (F u) ω) - (n*(leftCDF (U ω) (F l) - F l) - √(n:ℝ)*B (F l) ω)) := by
        unfold path massErr
        rw [sampleMass_eq _ u1, quantSample_left hf h2 mu, quantSample_left hf h2 ml]
        change √(n:ℝ)*(leftCDF (U ω) (F u) - leftCDF (U ω) (F l) - (F u - F l))/√d - _ = _
        field_simp
        linear_combination (leftCDF (U ω) (F u) - leftCDF (U ω) (F l) - (F u - F l))*hsn
      rw [e2, abs_mul, abs_of_pos (by positivity)]
      have := (abs_sub _ _).trans (add_le_add a1 a2)
      calc _ ≤ 1/(√(n:ℝ)*√d)*(D ω + D ω) := by gcongr
        _ = _ := by ring)
  have e0 : ∫ X, dueOf N (fun p => σ*path (ext f) X l r p) ∂sampleLaw f n =
      ∫ ω, dueOf N (fun p => σ*path (ext f) (quantSample f (U ω)) l r p) ∂μ := by
    rw [← law.map_eq, integral_map law.measurable.aemeasurable]
    · rfl
    · exact (dueOf_meas N fun p _ => (path_meas _ _ _ _).const_mul _).aestronglyMeasurable
  have mean : ∫ ω, 2/(√(n:ℝ)*√d)*D ω ∂μ ≤ 2*√(kmtRate C c n/(widthScale n*d)) := by
    have h1 : (∫ ω, D ω ∂μ)^2 ≤ ∫ ω, D ω^2 ∂μ := by
      have := variance_nonneg D μ
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hi)] at this
      exact sub_nonneg.mp this
    simp only [mul_pow, integral_const_mul] at hb
    have hcube := scale_cube n
    set m := widthScale n
    set I := ∫ ω, D ω ∂μ
    have i0 : 0 ≤ I := integral_nonneg hpos
    rw [integral_const_mul]
    refine (div_mul_eq_mul_div _ _ _).trans_le ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
    have h2 : (m*m/n)^2*I^2 ≤ kmtRate C c n := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hb
    rw [div_pow, mul_pow, hsn, Real.sq_sqrt hd.le, le_div_iff₀ (by positivity)]
    refine Eq.trans_le ?_ h2
    rw [← hcube]; field_simp; rfl
  rw [e0]
  refine key.trans ?_
  have : 0 ≤ 12*(2*(N:ℝ)+3) := by positivity
  gcongr

end MiddleCut
