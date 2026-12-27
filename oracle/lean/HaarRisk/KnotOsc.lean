module

public import HaarRisk.KnotMass
public import HaarRisk.KnotTiltScore
public import RegularSecond.Maxima.Gradient

/-! A bound on oscillation of the difference of two maximised scores.
See oracle/notes/knot-stein.md, "Uniformity over the trees". -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot
open MeasureTheory Real Finset RegularSecond.Maxima

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem energy_bound (S : Finset ι) (z : ι → ℝ) : 0 ≤ energy z S :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_dist (S : Finset ι) (x z : ι → ℝ) :
    energy (x-z) S ≤ nrm (x-z)^2 := by
  rw [nrm_sq]
  simp only [energy, dotProduct, sq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _

private theorem cross (S : Finset ι) (x z v : ι → ℝ) {L t : ℝ} (ht : 0 < t)
    (hd : nrm (x-z)^2 ≤ t^2*L) :
    (∑ i ∈ S, 2*v i*(x i-z i)) ≤ t * energy v S + t * L := by
  apply le_of_mul_le_mul_left _ ht
  have h : t * (∑ i ∈ S, 2*v i*(x i-z i)) ≤ t^2 * energy v S + energy (x-z) S := by
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.sub_apply]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (t*v i - (x i-z i))]
  linarith [(energy_dist S x z).trans hd]

private theorem vary (S : Finset ι) (x z : ι → ℝ) {L t : ℝ} (ht : 0 < t)
    (hd : nrm (x-z)^2 ≤ t^2*L) :
    energy x S - energy z S ≤ t * energy x S + t * L := by
  refine le_trans ?_ (cross S x z x ht hd)
  rw [energy, energy, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-z i)]

namespace Menu
variable (M : Menu ι)

def bias (base : ℝ) (S : Finset ι) := base - energy M.μ S

omit [Fintype ι] in
theorem loss_energy (base : ℝ) (z : ι → ℝ) (S : Finset ι) :
    M.loss base z S = M.bias base S + energy z S := by
  rw [loss, sum_sub_distrib, bias, energy, energy]; ring

omit [Fintype ι] in
theorem fixed_bias (base : ℝ) (S : Finset ι) :
    M.fixed base S = M.bias base S + S.card := by
  rw [fixed, sum_sub_distrib, sum_const, nsmul_eq_mul, bias, energy]; ring

def diff (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b : ℝ) (z : ι → ℝ) :=
  M.H s hs base target b 0 z - M.H s hs base target b (b^3) z

theorem diff_int (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b : ℝ) :
    Integrable (M.diff s hs base target b) (law ι) :=
  (M.H_int _ _ _ _ _ _).sub (M.H_int _ _ _ _ _ _)

omit [Fintype ι] in
theorem continuous_H (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b u : ℝ) :
    Continuous (M.H s hs base target b u) := by
  refine Continuous.finset_sup'_apply hs fun S _ => ?_
  unfold score tiltedCost loss
  fun_prop

omit [Fintype ι] in
theorem continuous_diff (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b : ℝ) :
    Continuous (M.diff s hs base target b) :=
  (M.continuous_H _ _ _ _ _ _).sub (M.continuous_H _ _ _ _ _ _)

omit [Fintype ι] in
theorem upper_energy {s : Finset (Finset ι)} {S : Finset ι} {L : ℝ} {z : ι → ℝ}
    (hs : S ∈ s) (hc : (S.card : ℝ) ≤ 256*L) :
    energy z S ≤ 4100*L + 4*(exp (-L)*charge s (1/4) (-4) z) := by
  linarith [charge_control hs (1/4) (-4) L z]

variable [DecidableEq ι]
private theorem osc_aux {s : Finset (Finset ι)} (hs : s.Nonempty) {base L t : ℝ}
    (hbase : energy M.μ univ ≤ base) (hL : 0 < L)
    (hsmall : ∀ S ∈ s, M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L)
    {x z : ι → ℝ} (hx : exp (-L)*charge s (1/4) (-4) x ≤ L)
    (ht : 0 < t) (hd : nrm (x-z)^2 ≤ t^2*L)
    (target b u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    M.H s hs base target b u x - M.H s hs base target b u z ≤
      (∑ i, 2*M.μ i*(x i-z i)) + 5000*t*L := by
  obtain ⟨S,hS,he⟩ := exists_mem_eq_sup' hs
    (fun S => M.score x S - u * M.tiltedCost base target b x S)
  have hc : energy M.μ Sᶜ ≤ 2*L := by
    have e : energy M.μ S + energy M.μ Sᶜ = energy M.μ univ := sum_add_sum_compl _ _
    have h := (hsmall S hS).1
    unfold bias at h
    linarith
  have hh := cross Sᶜ x z (fun i => -M.μ i) ht hd
  have hec : energy (fun i => -M.μ i) Sᶜ = energy M.μ Sᶜ := by simp [energy]
  rw [hec] at hh
  simp only [mul_neg, neg_mul, sum_neg_distrib] at hh
  have hn : energy x S ≤ 4104*L := by
    linarith [upper_energy (z := x) hS (hsmall S hS).2]
  have hv : (1-u)*(energy x S - energy z S) ≤ 4105*t*L := by
    have hv' : energy x S - energy z S ≤ 4105*t*L := by
      linarith [vary S x z ht hd, mul_le_mul_of_nonneg_left hn ht.le]
    exact (mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hu')).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  have hsc : M.score x S - M.score z S =
      (∑ i ∈ S, 2*M.μ i*(x i-z i)) + (energy x S - energy z S) := by
    unfold score energy
    rw [sub_sub_sub_cancel_right, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hl := M.score_le_H (hs := hs) hS base target b u z
  change M.H s hs base target b u x = _ at he
  rw [← sum_add_sum_compl S]
  unfold tiltedCost at he hl
  rw [M.loss_energy] at he hl
  linarith only [he, hl, hv, hsc, hh, mul_le_mul_of_nonneg_left hc ht.le, mul_pos ht hL]

theorem oscillation {s : Finset (Finset ι)} (hs : s.Nonempty) {base L t : ℝ}
    (hbase : energy M.μ univ ≤ base) (hL : 0 < L)
    (hsmall : ∀ S ∈ s, M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L)
    {x z : ι → ℝ} (hx : exp (-L)*charge s (1/4) (-4) x ≤ L)
    (hz : exp (-L)*charge s (1/4) (-4) z ≤ L)
    (ht : 0 < t) (hd : nrm (z-x)^2 ≤ t^2*L)
    (target b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/16) :
    M.diff s hs base target b x - M.diff s hs base target b z ≤ 10000*t*L := by
  have hd' : nrm (x-z)^2 ≤ t^2*L := by
    rw [← neg_sub z x, nrm, WithLp.toLp_neg, norm_neg]
    exact hd
  have hq : b^3 ≤ 1 := pow_le_one₀ hb.le (by linarith)
  have h1 := M.osc_aux hs hbase hL hsmall hx ht hd' target b 0 le_rfl zero_le_one
  have h2 := M.osc_aux hs hbase hL hsmall hz ht hd target b (b^3) (by positivity) hq
  have he : (∑ i, 2*M.μ i*(x i-z i)) + ∑ i, 2*M.μ i*(z i-x i) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun _ _ => by ring
  unfold diff
  linarith only [h1,h2,he]
end Menu
end OracleCount.Knot
