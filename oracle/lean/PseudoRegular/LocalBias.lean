module

public import PseudoRegular.FineLimit
public import SharpRisk.BlockBias
public import SharpRisk.Squares
import Mathlib.Tactic

/-! Bias on arbitrary shrinking cells via differentiation and Pratt's lemma. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

variable {f : ℝ → ℝ} {B : Bins} {P : ℕ → Bins}

def width (e : ℝ × ℝ) := e.2 - e.1
def popBias (f : ℝ → ℝ) (e : ℝ × ℝ) := bias (ext f) e.1 e.2
def normalized (f : ℝ → ℝ) (e : ℝ × ℝ) := popBias f e / width e ^ 3

theorem width_pos (hb : FreePartition B) {e} (he : e ∈ B) : 0 < width e :=
  sub_pos.mpr (hb.proper _ he).2.1

theorem energy_bound (h : H1Density f) (hb : FreePartition B) {e} (he : e ∈ B) :
    0 ≤ normalized f e ∧ normalized f e ≤ avg (energy f) e := by
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  have hp := width_pos hb he
  have hd := bias_le_energy h.dens hw.le
  have eq : (∫ x in e.1..e.2, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) =
      cellInt (energy f) e := by
    unfold cellInt energy
    rw [intervalIntegral.integral_of_le hw.le,intervalIntegral.integral_of_le hw.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [indicator_of_mem (Ioc_subset_Ioc hl hr hx)]
  rw [eq] at hd
  refine ⟨div_nonneg (bias_nonneg hw.le) (pow_nonneg hp.le _),?_⟩
  change popBias f e / width e ^ 3 ≤ cellInt (energy f) e / width e
  rw [div_le_div_iff₀ (by positivity) hp]
  exact (mul_le_mul_of_nonneg_right hd hp.le).trans_eq (by unfold width; ring)

theorem deriv_ext_ae (h : H1Density f) :
    ∀ᵐ x ∂base, HasDerivAt (ext f) (deriv f x) x := by
  filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (Measure.ae_ne volume 0),
    ae_restrict_of_ae (h.dens.int 0 1).ae_hasDerivAt_integral] with x hx hx0 hd
  have hmem : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1.lt_of_ne hx0.symm,hx.2.le⟩
  have hv := (hd (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hmem)
    0 left_mem_uIcc).const_add (ext f 0)
  rw [indicator_of_mem hmem] at hv
  exact hv.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    dsimp
    linarith [h.dens.ftc 0 y])

theorem normalized_limit (h : H1Density f) (hb : ∀ n, FreePartition (P n)) (hm : Fine P) :
    ∀ᵐ x ∂base, Tendsto (fun n => normalized f (atBin (P n) x)) atTop (𝓝 (energy f x / 12)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ico,deriv_ext_ae h] with x hx hd
  let a := deriv f x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Continuous (fun c : ℝ => 4*|a| *c + 4*c^2) := by fun_prop
  have ht : ∀ᶠ c in 𝓝 (0:ℝ), 4*|a| *c + 4*c^2 < ε :=
    (hc.tendsto _).eventually_lt_const (by simpa using hε)
  have he : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc0,hcε⟩ := (he.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound hc0)
  filter_upwards [hm δ hδ] with n hn
  let e := atBin (P n) x
  obtain ⟨he,hl,hr⟩ := atBin_spec (hb n) hx
  have hlen : e.2-e.1 < δ := hn e he
  change e.1 ≤ x at hl
  change x < e.2 at hr
  have hw := sub_pos.mpr (hl.trans_lt hr)
  have hs := bias_near h.dens.cont (hl.trans_lt hr) (a := a) (b := ext f x - a*x)
    (e := c*(e.2-e.1)) (by
      intro y hy
      have hy' : |y-x| ≤ e.2-e.1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      have h1 := hδ' (y := y) (by rw [Real.dist_eq]; exact hy'.trans_lt hlen)
      simp only [Real.norm_eq_abs,smul_eq_mul] at h1
      rw [show ext f y - (ext f x - a*x + a*y) = ext f y - ext f x - (y-x)*deriv f x by
        unfold a; ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hy' hc0.le))
  change dist (bias (ext f) e.1 e.2 / (e.2-e.1)^3) (a^2/12) < ε
  rw [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos hw 3),
    div_lt_iff₀ (by positivity),show (e.2-e.1)^3*(a^2/12) = a^2*(e.2-e.1)^3/12 by ring]
  exact hs.trans_lt (by convert mul_lt_mul_of_pos_right hcε (pow_pos hw 3) using 1; ring)

end OracleCount.PseudoRegular
