import WindowCuts.Spread
import WindowCuts.CartAll

/-! # The pruned data tree loses order √ε at the first cut -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l t : ℝ}

/-- The scale √(l³). -/
def cube (l : ℝ) : ℝ := √(l^3)

/-- The factor in front of the spread. -/
def fac (l : ℝ) : ℝ := 2*(cube l/4)*(cube l/800*dens (2*(cube l/4+3*(cube l/800))))

/-- The loss at the first cut, for a fixed path outside, if what is below the cut costs at most l³/64. -/
theorem won_low (h0 : 0 < ε) (h1 : 256*ε ≤ 1) (hl : 0 < l) (ht1 : t ≤ l^3/64) (W : Path) :
    fac l*((|spread ε l W| + spread ε l W)/2 - 1600/cube l*move ε 0 l (4*ε*l) W^2) ≤ won ε 0 l (4*ε*l) 0 l (l^3) t (1/2+ε) W := by
  have H := (Close.start (ε := ε) hl.le).near h0 (by linarith) (by nlinarith) hl
  have N := H.node W
  rw [sub_zero] at N
  have q0 : 0 < cube l := by unfold cube; positivity
  have qq : cube l^2 = l^3 := Real.sq_sqrt (by positivity)
  have e : won ε 0 l (4*ε*l) 0 l (l^3) t (1/2+ε) W = ∫ z, gain (scl l (4*ε*l) 0 l) (cube l/4) (move ε 0 l (4*ε*l) W)
      (sInf (off 0 l (4*ε*l) 0 l W '' win ε)) (cap (l^3) (l^3/12) t) (off 0 l (4*ε*l) 0 l W (1/2+ε)) z ∂nor := by
    unfold won cube; rw [sub_zero]
  have hj : 1/2+ε ∈ win ε := ⟨by linarith, le_rfl⟩
  have hk : (1/2:ℝ) ∈ win ε := ⟨by linarith, by linarith⟩
  have f0 : 0 ≤ fac l := by have := gaussianPDFReal_nonneg 0 1 (2*(cube l/4+3*(cube l/800))); unfold fac; positivity
  rw [e]
  set A := move ε 0 l (4*ε*l) W
  rcases le_total A (cube l/800) with hA | hA
  · have hρ : cube l/4+4*(cube l/800) ≤ cap (l^3) (l^3/12) t := by
      have r3 : 0 < l^3 := by positivity
      refine Real.le_sqrt_of_sq_le ((?_ : _ ≤ _).trans (le_max_left _ _))
      rw [min_eq_right (by linarith), show (cube l/4+4*(cube l/800))^2 = (51/200)^2*cube l^2 by ring, qq]
      linarith
    refine le_trans ?_ (N.gain_low hj (by positivity) hA hρ)
    have k1 := N.low_le hj
    have k2 := N.low_le hk
    have k3 : (|spread ε l W| + spread ε l W)/2 ≤ off 0 l (4*ε*l) 0 l W (1/2+ε) - sInf (off 0 l (4*ε*l) 0 l W '' win ε) := by
      rcases abs_cases (spread ε l W) with h | h <;> rw [h.1] <;> unfold spread <;> linarith
    calc _ ≤ fac l*(off 0 l (4*ε*l) 0 l W (1/2+ε) - sInf (off 0 l (4*ε*l) 0 l W '' win ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ f0
          have : 0 ≤ 1600/cube l*A^2 := by positivity
          linarith
      _ = 2*(cube l/4)*(off 0 l (4*ε*l) 0 l W (1/2+ε) - sInf (off 0 l (4*ε*l) 0 l W '' win ε))*
          (cube l/800*dens (2*(cube l/4+3*(cube l/800)))) := by unfold fac; ring
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos f0 ?_) (integral_nonneg fun z => N.gain_nonneg hj z)
    have k := spread_le h0 h1 hl W
    have k1 := le_abs_self (spread ε l W)
    have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
    have : 2*A ≤ 1600/cube l*A^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ q0]
      nlinarith
    linarith

/-- The chance that both halves are cut once more with little noise. -/
def luck (l : ℝ) : ℝ := nor.real {z : ℝ | z^2 ≤ l^3/384}

theorem luck_pos (hl : 0 < l) : 0 < luck l := by
  have r0 : 0 < √(l^3/384) := by positivity
  have k : 0 < nor.real (Icc 0 √(l^3/384)) := by
    rw [nor_Icc r0.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos (dens_cont.intervalIntegrable _ _) (fun x => gaussianPDFReal_pos _ _ _ one_ne_zero) r0
  refine k.trans_le (measureReal_mono fun z hz => ?_)
  have : z^2 ≤ √(l^3/384)^2 := pow_le_pow_left₀ hz.1 hz.2 2
  rwa [Real.sq_sqrt (by positivity)] at this

/-- The event that what is below the first cut costs at most l³/64. -/
def cheap (d : ℕ) (l : ℝ) : Set (Tree ℝ × Tree ℝ) := {q | two d l q ≤ l^3/64}

theorem cheap_meas (d : ℕ) (l : ℝ) : MeasurableSet (cheap d l) := measurableSet_le (two_meas d l) measurable_const

theorem cheap_luck (hl : 0 < l) (d : ℕ) : luck l ≤ ((treeLaw nor).prod (treeLaw nor)).real (cheap (d+1) l) := by
  have S : {q : Tree ℝ × Tree ℝ | (q.1 [])^2 ≤ l^3/384} ⊆ cheap (d+1) l := by
    intro q hq
    have k1 := (keep_mem d (Z := below false q.1) (by positivity : 0 ≤ l/2/2)).2
    have k2 := (keep_mem d (Z := below true q.1) (by positivity : 0 ≤ l/2/2)).2
    have k3 := (keep_mem (d+1) (Z := q.2) (by positivity : 0 ≤ l/2)).2
    have k4 : keep (d+1) q.1 (l/2) ≤ _ := min_le_right _ _
    have hq : (q.1 [])^2 ≤ l^3/384 := hq
    change keep (d+1) q.1 (l/2) + keep (d+1) q.2 (l/2) ≤ _
    have e1 : (l/2/2)^3 = l^3/64 := by ring
    have e2 : (l/2)^3 = l^3/8 := by ring
    rw [e1] at k1 k2
    rw [e2] at k3
    linarith
  refine le_trans (le_of_eq ?_) (measureReal_mono S)
  have m0 : Measurable fun Z : Tree ℝ => Z [] := measurable_pi_apply []
  have mS : MeasurableSet {z : ℝ | z^2 ≤ l^3/384} := measurableSet_le (by fun_prop) measurable_const
  have law : (treeLaw nor).map (fun Z : Tree ℝ => Z []) = nor := (measurePreserving_eval_infinitePi (fun _ => nor) ([] : List Bool)).map_eq
  have e : {q : Tree ℝ × Tree ℝ | (q.1 [])^2 ≤ l^3/384} = ((fun Z : Tree ℝ => Z []) ⁻¹' {z : ℝ | z^2 ≤ l^3/384}) ×ˢ univ := by ext q; simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one, luck, ← map_measureReal_apply m0 mS, law]

end OracleCount.RandomCuts.WindowCuts
